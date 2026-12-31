module

public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import OAI.Analysis.AsymptoticField.MVT

/-!
# Estimates in actual magnitude

We specialize to spaces with fixed raw type (typically finite-dimensional).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [Model X (fun _ => X₀)] [ModelNorm X (fun _ => X₀)]

theorem av_finite (X : Type) {X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [Model X (fun _ => X₀)] [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀] :
    FiniteDimensional 𝓡 X := by
  obtain ⟨e, _⟩ := ModelNorm.equiv (self := (inferInstance : ModelNorm X (fun _ => X₀)))
  exact e.symm.toLinearEquiv.finiteDimensional

theorem exists_cmag_dual (x : X) :
    ∃ L : X →L[𝓡] 𝓡, L x = cmag x ∧ ∀ y, |L y| ≤ cmag y := by
  obtain ⟨L, -, -, h, e⟩ := ILinear.norming x
  exact ⟨L, h, e⟩

section MVT

variable {a b : 𝓡} {f f' : 𝓡 → X}

theorem NearlyInternalOn.exists_cmag_sub_le (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt f (f' t) (uIcc a b) t) :
    ∃ t ∈ uIcc a b, AsymptoticField.cmag (f b - f a) ≤ |b - a| * AsymptoticField.cmag (f' t) := by
  obtain ⟨L, i, -, eq, h⟩ := ILinear.norming (f b - f a)
  obtain ⟨t, ht, d⟩ := (i.ni.after hf).cauchy_mvt .id
    (fun t ht => L.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht))
    (fun t _ => hasDerivWithinAt_id t _)
  refine ⟨t, ht, ?_⟩
  rw [mul_one, ← map_sub, eq] at d
  rw [d]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact h _)

theorem NearlyInternalOn.exists_cmag_intervalIntegral_le (hf : NearlyInternalOn f (uIcc a b)) :
    ∃ t ∈ uIcc a b, AsymptoticField.cmag (AsymptoticField.intervalIntegral a b f) ≤
      |b - a| * AsymptoticField.cmag (f t) := by
  have hi : NearlyInternalOn (fun x => AsymptoticField.intervalIntegral a x f) (uIcc a b) :=
    NearlyInternalOn.ci (F := fun _ => f) (hf.comp NearlyInternalOn.id.snd fun _ hp =>
      uIcc_subset_uIcc left_mem_uIcc hp.1 hp.2) (NearlyInternalOn.const _) NearlyInternalOn.id
  simpa only [intervalIntegral_same, sub_zero] using NearlyInternalOn.exists_cmag_sub_le hi (f' := f)
    (fun _ ht => hasDerivWithinAt_intervalIntegral ordConnected_uIcc hf left_mem_uIcc ht)

/-- Integral triangle inequality. -/
theorem NearlyInternalOn.cmag_intervalIntegral_le_intervalIntegral
    (hf : NearlyInternalOn f (Icc a b)) (hab : a ≤ b) :
    AsymptoticField.cmag (AsymptoticField.intervalIntegral a b f) ≤
      AsymptoticField.intervalIntegral a b (fun t => AsymptoticField.cmag (f t)) := by
  obtain ⟨L, i, -, he, hL⟩ := ILinear.norming (AsymptoticField.intervalIntegral a b f)
  rw [← he, ← intervalIntegral_map (by rwa [uIcc_of_le hab]) i.ni]
  exact intervalIntegral_mono hab (i.ni.after hf)
    (ni_cmag.after hf) fun _ _ => (le_abs_self _).trans (hL _)

end MVT

theorem cmag_scale_unit (x : X) :
    ∃ y, cmag y ≤ 1 ∧ cmag x • y = x := by
  by_cases h : x = 0
  · exact ⟨0, by rw [cmag_zero]; exact zero_le_one, by rw [h, smul_zero]⟩
  · have hp := cmag_pos.mpr h
    exact ⟨(cmag x)⁻¹ • x,
      by rw [cmag_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'],
      smul_inv_smul₀ hp.ne' _⟩

theorem kSet_cmag_unit : KSet {x : X | cmag x ≤ 1} := by
  refine ⟨fun _ => {x | ‖x‖ ≤ 1}, ?_, ?_⟩
  · exact fun _ hu => (poly_iff_represents (X := X)).mp
      ((PolyGrowth.const (1 : ℝ)).mono (hu.mono fun _ h => le_trans h norm_one.ge))
  · ext x
    constructor
    · intro hx
      have h := (represents_reprSeq x).cmag.max Represents.one
      rw [max_eq_right hx] at h
      have hh := (h.inv one_ne_zero).smul (represents_reprSeq x)
      rw [inv_one, one_smul] at hh
      refine ⟨_, Eventually.of_forall fun i => ?_, hh⟩
      change ‖(max ‖reprSeq x i‖ 1)⁻¹ • reprSeq x i‖ ≤ 1
      have hp : 0 < max ‖reprSeq x i‖ 1 := zero_lt_one.trans_le (le_max_right ..)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
      exact le_max_left ..
    · rintro ⟨u, h, hr⟩
      exact hr.cmag.le Represents.one h

theorem kSet_cmag_ball (x : X) (r : 𝓡) : KSet {y | cmag (y - x) ≤ r} := by
  have e : {y | cmag (y - x) ≤ r} =
      (fun p => p.1 • p.2 + x) '' (Icc 0 r ×ˢ {z | cmag z ≤ 1}) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := cmag_scale_unit (y - x)
      exact ⟨(cmag (y - x), z), ⟨⟨cmag_nonneg _, hy⟩, hz⟩, sub_eq_iff_eq_add.mp he.symm |>.symm⟩
    · rintro ⟨p, ⟨⟨hp, hq⟩, hz⟩, rfl⟩
      rw [mem_ofPred, add_sub_cancel_right, cmag_smul, abs_of_nonneg hp]
      exact (mul_le_of_le_one_right hp hz).trans hq
  rw [e]
  exact (kSet_Icc.prod kSet_cmag_unit).image
    ((NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd).add (NearlyInternalOn.const _))

end StandardScale

end

end OAI.Analysis.AsymptoticField
