module

public import OAI.NumberTheory.BSD.C11.Tag

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open Filter
open scoped Topology

/-- Conditions on finite approximants ensuring the tag law in the limit.
Used with `p i` probability weights, `T` values in a fixed finite set. -/
structure RawTagLaw {I : Type*} (u : Filter I) (a : ℝ) {L : I → Type*}
    [∀ i, Fintype (L i)] (p : ∀ i, L i → ℝ) (t : ∀ i, L i → Tag) : Prop where
  mean_g (i : I) : ∑ j, p i j • (t i j).g = 0
  fourth (k l : Fin 2) :
    ∃ C, ∀ i, ∑ j, p i j * ((t i j).g k l)^4 ≤ C
  mean_T (k l : Fin 2) :
    Tendsto (fun i => ∑ j, p i j * (t i j).T k l) u (𝓝 0)
  mean_det : Tendsto (fun i => ∑ j, p i j * (t i j).T.det) u (𝓝 0)
  cross (x y : Fin 2 → ℝ) :
    Tendsto (fun i => ∑ j, p i j * ((t i j).g.quad x * (t i j).T.quad y)) u
      (𝓝 (a * (x ⬝ᵥ y)^2))

end OAI.NumberTheory.BSD.C11
