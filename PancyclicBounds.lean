import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

namespace Pancyclic596

open SimpleGraph

def chords : List (Fin 596 × Fin 596) :=
  [(0, 2), (2, 5), (3, 10), (10, 19), (19, 38), (1, 19),
   (38, 75), (75, 148), (148, 293), (293, 582)]

def edges : Finset (Sym2 (Fin 596)) :=
  ((List.finRange 596).map (fun i => s(i, i + 1)) ++
    chords.map (fun p : Fin 596 × Fin 596 => s(p.1, p.2))).toFinset

def graph : SimpleGraph (Fin 596) := fromEdgeSet (edges : Set _)

instance : DecidableRel graph.Adj := by
  unfold graph
  infer_instance

private theorem edges_not_diag (e : Sym2 (Fin 596)) (he : e ∈ edges) :
    ¬ e.IsDiag := by
  have checked : ∀ x ∈ edges, ¬ (x : Sym2 (Fin 596)).IsDiag := by native_decide
  exact checked e he

theorem edge_count : graph.edgeFinset.card = 606 := by
  have h : graph.edgeFinset = edges := by
    ext e
    rw [mem_edgeFinset, graph, edgeSet_fromEdgeSet]
    constructor
    · exact fun he => he.1
    · exact fun he => ⟨he, edges_not_diag e he⟩
  rw [h]
  native_decide

/-- Vertices after a, through b, on an increasing segment. -/
def ascending (a b : Nat) : List (Fin 596) :=
  (List.range (b - a)).map (fun i => Fin.ofNat 596 (a + 1 + i))

def segment (a b : Nat) (shortcut : Bool) : List (Fin 596) :=
  if shortcut then [Fin.ofNat 596 b] else ascending a b

/-- The part after 2 of a path from 2 to 10 of length 2, 4, 6, or 8. -/
def from2to10 (index : Nat) : List (Fin 596) :=
  match index with
  | 0 => [3, 10]
  | 1 => [5, 4, 3, 10]
  | 2 => [5] ++ ascending 5 10
  | _ => ascending 2 10

def from0to19 (length : Nat) : List (Fin 596) :=
  if length == 2 then [0, 1, 19]
  else if length == 3 then [0, 2, 1, 19]
  else
    let extra := length - 4
    [0] ++ segment 0 2 (!extra.testBit 0) ++ from2to10 ((extra / 2) % 4) ++
      segment 10 19 (!extra.testBit 3)

def from0to38 (saved : Nat) : List (Fin 596) :=
  let shortLast := 18 ≤ saved
  let remainder := saved % 18
  from0to19 (19 - remainder) ++ segment 19 38 shortLast

def from0to582 (saved : Nat) : List (Fin 596) :=
  let block := saved / 36
  from0to38 (saved % 36) ++ segment 38 75 (block.testBit 0) ++
    segment 75 148 (block.testBit 1) ++ segment 148 293 (block.testBit 2) ++ segment 293 582 (block.testBit 3)

/-- The cycle of the prescribed length, with the closing edge implicit. -/
def witness (length : Nat) : List (Fin 596) :=
  if length == 3 then [0, 1, 2]
  else if length == 4 then [2, 3, 4, 5]
  else if length ≤ 20 then
    let extra := length - 5
    [1] ++ (if extra.testBit 0 then [0, 2] else [2]) ++
      from2to10 ((extra / 2) % 4) ++ segment 10 19 (!extra.testBit 3)
  else from0to582 (596 - length) ++ ascending 582 595

private theorem checked :
    ∀ i : Fin 594,
      let path := witness (i.val + 3)
      path.length = i.val + 3 ∧ path.Nodup ∧
        ∀ j : Fin path.length,
          graph.Adj (path.get j) (path.get (j + ⟨1 % path.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)) := by
  native_decide

/-- Every cycle graph of length 3 through 596 embeds by an injective graph map. -/
theorem is_pancyclic (k : Nat) (hk : 3 ≤ k) (hk' : k ≤ 596) :
    ∃ f : Fin k → Fin 596, Function.Injective f ∧
      ∀ u v, (cycleGraph k).Adj u v → graph.Adj (f u) (f v) := by
  let i : Fin 594 := ⟨k - 3, by omega⟩
  have hi : i.val + 3 = k := by dsimp [i]; omega
  have h := checked i
  rw [hi] at h
  dsimp only at h
  obtain ⟨hlen, hnd, hstep⟩ := h
  let f (j : Fin k) := (witness k).get (j.cast hlen.symm)
  refine ⟨f, ?_, ?_⟩
  · intro a b he
    have hcast := (List.nodup_iff_injective_get.mp hnd) he
    exact Fin.ext (congrArg (fun j : Fin (witness k).length => j.val) hcast)
  · have hlenstep (a : Fin k) : graph.Adj (f a) (f (a + ⟨1, by omega⟩)) := by
      have hs := hstep (a.cast hlen.symm)
      dsimp [f]
      convert hs using 3
      apply Fin.ext
      simp [Fin.val_add, hlen, Nat.mod_eq_of_lt (show 1 < k by omega)]
    intro u v hadj
    letI : NeZero k := ⟨by omega⟩
    rw [cycleGraph_adj'] at hadj
    let one : Fin k := ⟨1, by omega⟩
    rcases hadj with h | h
    · have he : u - v = one := Fin.ext h
      have hu : u = v + one := by
        rw [← sub_add_cancel u v, he, add_comm]
      rw [hu]
      exact graph.symm (hlenstep v)
    · have he : v - u = one := Fin.ext h
      have hv : v = u + one := by
        rw [← sub_add_cancel v u, he, add_comm]
      rw [hv]
      exact hlenstep u

end Pancyclic596
