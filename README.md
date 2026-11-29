# El-Zahar–Sauer Theorem (1985) in Lean 4

A concise, `sorry`-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the **El-Zahar–Sauer (1985) theorem** establishing Hedetniemi's conjecture for chromatic number at most $4$:

$$\min\bigl(\chi(G), \chi(H)\bigr) \le 4 \implies \chi(G \times H) = \min\bigl(\chi(G), \chi(H)\bigr)$$

Matches `HedetniemiConjecture.tensorProd` and `HedetniemiConjecture.hedetniemi_conjecture.variants.el_zahar_sauer` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/HedetniemiConjecture.lean) verbatim.

## Proof Overview

`HedetniemiES/Proof.lean` (~260 lines) proves `(tensorProd G H).Colorable k → G.Colorable k ∨ H.Colorable k` for $k \in \{0, 1, 2, 3\}$:

- **$k = 2$:** Pairs odd closed walks in non-bipartite $G, H$ on the torus $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, deriving $2 \mid mn$, contradiction.
- **$k = 3$:** Lifts proper $\mathrm{Fin}\,3$-colorings to signed $\pm 1$ edge steps, proves 4-cycle pivot invariance of closed-walk sums on the connected partner graph, derives the torus parity identity $(n \cdot \mathrm{csum}_G(f) + m \cdot \mathrm{csum}_H(g)) \bmod 2 = (nm) \bmod 2$, and reconstructs a proper 3-coloring of $G$ or $H$ via spanning-walk parity bits.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

## References

- Mohamed El-Zahar and Norbert Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*, Combinatorica 5 (1985), 121–126, doi:10.1007/BF02579374.
