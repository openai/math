import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
A linear map of complex vector spaces factors through another linear map precisely when it vanishes
on its kernel.
-/

namespace OAI.LinearAlgebra.Descent

noncomputable section

theorem exists_factor_iff_ker_le {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (s : U →ₗ[ℂ] V) (g : U →ₗ[ℂ] W) :
    (∃ F : V →ₗ[ℂ] W, F.comp s = g) ↔ LinearMap.ker s ≤ LinearMap.ker g := by
  constructor
  · rintro ⟨F, rfl⟩
    exact LinearMap.ker_le_ker_comp s F
  · intro h
    let onRange := ((LinearMap.ker s).liftQ g h).comp s.quotKerEquivRange.symm.toLinearMap
    obtain ⟨F, e⟩ := LinearMap.exists_extend onRange
    refine ⟨F, ?_⟩
    ext x
    have eq := LinearMap.congr_fun e (s.rangeRestrict x)
    change F (s x) = g x
    refine eq.trans ?_
    change (LinearMap.ker s).liftQ g h (s.quotKerEquivRange.symm ⟨s x, _⟩) = g x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl

end

end OAI.LinearAlgebra.Descent
