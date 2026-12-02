# Consecutive bounds for sparse pancyclic graphs

This note proves $h(n)\le r+6$ whenever $0\le r\le17$ and $39+2r\le n\le36\cdot2^r+20$. Here $h(n)$ is the minimum number of edges in a pancyclic graph on $n$ vertices minus $n$. In particular, there are pancyclic graphs on 596 vertices with 606 edges and on 1172 vertices with 1183 edges.

For the 596-vertex graph, add these edges to the cycle on vertices 0 through 595 in cyclic order.

```text
(0, 2), (2, 5), (3, 10), (10, 19), (1, 19), (19, 38),
(38, 75), (75, 148), (148, 293), (293, 582)
```

For the 1172-vertex graph, keep all ten chords and add `(582, 1159)` on the longer cycle. Theorem 18 of George, Khodkar, and Wallis gives the bounds with ten and eleven chords through 532 and 1044, respectively. Hongthawee reports exact results through 397 and an explicit nine-chord graph. [Theorem 18](https://doi.org/10.1007/978-3-319-31951-3_4) · [Hongthawee’s computations](https://github.com/opalInwza007x/erdos1016-pancyclic)

## Proof and verification

- [Chinese note with the full construction and proof](PancyclicBounds.pdf)
- [LuaLaTeX source](PancyclicBounds.tex)
- [Lean 4.21.0 / Mathlib 4.21.0 source](PancyclicBounds.lean)

Run `lake env lean PancyclicBounds.lean` in a Lean 4.21.0 project with Mathlib v4.21.0 available. The declarations `Pancyclic596.edge_count` and `Pancyclic596.is_pancyclic` certify 606 edges and injective adjacency-preserving maps from all 594 required cycle graphs. The finite calculations in those declarations use `native_decide`. Independent cycle-space enumeration and a depth-first search over the compressed graphs checked both explicit graphs. The paper gives the proof of the full parameter range.

## 中文摘要

给出十弦的 596 阶全泛圈图和十一弦的 1172 阶全泛圈图，同时证明一族连续阶数上的上界。配套 Lean 文件核验 596 阶图的边数及全部 594 种圈长。
