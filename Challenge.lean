/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Basic

@[expose] public section

open SimpleGraph

namespace HedetniemiConjecture

variable {α β : Type*}

/-- The **tensor (categorical) product** `G × H` of two simple graphs: `(a, b)` and `(c, d)` are
adjacent iff `a ~ c` in `G` and `b ~ d` in `H`. -/
def tensorProd (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/--
**El-Zahar–Sauer (1985): Hedetniemi's conjecture holds when `min {χ(G), χ(H)} ≤ 4`.**

If both $G$ and $H$ are $4$-chromatic then so is $G \times H$; together with the easy cases
$\min\{\chi(G), \chi(H)\} \le 3$, this gives Hedetniemi's equality whenever
$\min\{\chi(G), \chi(H)\} \le 4$.
-/
theorem hedetniemi_conjecture.variants.el_zahar_sauer
    {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    (h : min G.chromaticNumber H.chromaticNumber ≤ 4) :
    (tensorProd G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber := by
  sorry

end HedetniemiConjecture
