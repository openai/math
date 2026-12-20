module

public import OAI.NumberTheory.BSD.C06.Ice.Mix
public import OAI.NumberTheory.BSD.C06.Pair.Normalize

set_option autoImplicit false
noncomputable section

@[expose] public section
namespace OAI.NumberTheory.BSD.C06.Pair
open EP

/-- The ice bound (for a sum of normalized length polynomials `P`). -/
def IceBound {ι : Type} [Fintype ι]
    (S : Span .M ι) (δ : ℚ) (f : Focus ι) (P : Poly) : Prop :=
  ∀ a b : ι → ℚ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    idle δ f.rest a b / 10^12 ≤
      ((u (f.dir S.y Complex.I) * u (f.dir S.z Complex.I)) • P)
        (S.diag (f.edit a (1/2) (1/2)) (f.edit b (1/2) (1/2)))

end OAI.NumberTheory.BSD.C06.Pair
