module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.RRImpl

/-!
Riemann–Roch finiteness for b-divisors on function fields.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection

theorem rr_finite (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    (V : Submodule K F) [Module.Finite K V] :
    ∃ W : Submodule K F, Module.Finite K W ∧
      ∀ x, (∀ v : ValuationSubring F, (∀ z : K, algebraMap K F z ∈ v) →
        ∃ y ∈ V, v.valuation x ≤ v.valuation y) → x ∈ W := by
  exact rr_finite_impl K F V

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
