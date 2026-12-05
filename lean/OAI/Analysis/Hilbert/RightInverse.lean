module
public import OAI.Analysis.Hilbert.Hilbertizable
import Mathlib.Analysis.Normed.Operator.Banach

/-! A bounded surjection from a Hilbertizable space splits. -/

namespace OAI

namespace Analysis.Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

public theorem Hilbertizable.exists_rightInverse [Hilbertizable E] (f : E →L[ℝ] F)
    (hf : Function.Surjective f) :
    ∃ g : F →L[ℝ] E, Function.RightInverse g f := by
  obtain ⟨p, hp⟩ := Hilbertizable.closedComplemented f.ker f.isClosed_ker
  let A := f.prod p
  have h₁ : A.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change (f x, p x) = (0, 0) at hx
    obtain ⟨hx, hx'⟩ := Prod.mk.inj hx
    change x = 0
    exact congrArg Subtype.val ((hp ⟨x, hx⟩).symm.trans hx')
  have h₂ : A.range = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨y, v⟩ -
    obtain ⟨x, rfl⟩ := hf y
    let z := v - p x
    refine ⟨x + z, Prod.ext ?_ ?_⟩
    · change f (x + z) = f x
      rw [map_add, show f z = 0 from z.2, add_zero]
    · change p (x + z) = v
      rw [map_add, hp]
      exact add_sub_cancel ..
  let e := ContinuousLinearEquiv.ofBijective A h₁ h₂
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..), fun y => ?_⟩
  exact congrArg Prod.fst (e.apply_symm_apply (y, 0))

end Analysis.Hilbert

end OAI
