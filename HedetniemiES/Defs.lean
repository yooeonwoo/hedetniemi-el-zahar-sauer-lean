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

/-- The projection `G × H →g G` onto the first factor. -/
def tensorProd.fst (G : SimpleGraph α) (H : SimpleGraph β) : tensorProd G H →g G :=
  ⟨Prod.fst, fun h => h.1⟩

/-- The projection `G × H →g H` onto the second factor. -/
def tensorProd.snd (G : SimpleGraph α) (H : SimpleGraph β) : tensorProd G H →g H :=
  ⟨Prod.snd, fun h => h.2⟩

/-- **The easy inequality: `χ(G × H) ≤ min {χ(G), χ(H)}`.** -/
theorem chromaticNumber_tensorProd_le_min (G : SimpleGraph α) (H : SimpleGraph β) :
    (tensorProd G H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber := by
  refine le_min ?_ ?_
  · exact chromaticNumber_le_of_forall_imp fun _ hc => hc.of_hom (tensorProd.fst G H)
  · exact chromaticNumber_le_of_forall_imp fun _ hc => hc.of_hom (tensorProd.snd G H)

end HedetniemiConjecture
