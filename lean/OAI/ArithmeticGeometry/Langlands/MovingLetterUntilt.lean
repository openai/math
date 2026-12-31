module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.Witt.Untilt
import OAI.ArithmeticGeometry.Langlands.SheetMotion
import OAI.ArithmeticGeometry.Langlands.WordMap
import OAI.ArithmeticGeometry.Langlands.AinfPhysicalLetter
import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Reading a moving letter in its untilt

Provides the scalar contact oracle and replacement by a Teichmüller parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "T" => AinfOrder p K
local notation "A" => AinfC p
local notation "R" => unitBall (Tilt p (Cp p))

private theorem boxEval_untilt {ξ : A} (hξ : Witt.Primitive ξ) :
    BoxEval p ξ ((unitBall _).subtype.comp (Witt.Untilt.eval hξ)) 1 where
  dvd y := by
    rw [← Witt.Untilt.eval_eq_zero hξ]
    exact Subtype.ext_iff
  bound y := (Witt.Untilt.eval hξ y).property
  surj a ha := by
    obtain ⟨x,hx⟩ := Witt.Untilt.eval_surjective hξ ⟨a,ha⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  pos := zero_lt_one
  scale {r} hr := by
    change ‖Witt.Untilt.eval hξ (boxBracket p r)‖ = _
    rw [boxBracket_eq, Witt.Untilt.norm_eval_teichmuller]
    change ‖(boxTilt p r).val‖ = _
    rw [boxTilt_val p hr, Tilt.norm_scale, one_mul]

private theorem primitive_teich_add {x : R} (hx : ‖x‖ < 1) {u : A} (hu : IsUnit u) :
    Witt.Primitive (WittVector.teichmuller p x + (p : A)*u) := by
  rw [Witt.primitive_iff_residue, map_add, WittVector.map_teichmuller,
    unitBall.residue_eq_zero.mpr hx, WittVector.teichmuller_zero,
    zero_add, map_mul, map_natCast, mul_comm]
  constructor
  · rw [WittVector.mul_coeff_zero, WittVector.coeff_p_zero, mul_zero]
  · rw [show 1 = 0+1 from rfl, WittVector.mul_charP_coeff_succ]
    exact pow_ne_zero _ (((hu.map (WittVector.map (unitBall.residue _))).map
      WittVector.constantCoeff).ne_zero)

namespace BoxMotionInfo

variable {S : Set (AinfOrder p K)} {π : 𝓞 K} {e : ℕ} {y : AinfC p}
variable (h : BoxMotionInfo S π e y)

include h

local notation "ξ" => Polynomial.eval y (sheetPoly p S π)

theorem wittPrimitive (he : 0 < e) {d : ℚ} (hd : 0 < d) (hy : boxBracket p d ∣ y) :
    Witt.Primitive ξ := by
  obtain ⟨u,hu,hξ⟩ := h.primitive
  rw [hξ, ← map_pow]
  refine primitive_teich_add ?_ hu
  rw [← WittVector.constantCoeff_apply, ← map_pow]
  rw [← box_mem_maximal]
  refine Ideal.mem_of_dvd _ (hy.trans (dvd_pow_self _ he.ne')) ?_
  rw [box_mem_maximal, WittVector.constantCoeff_apply, norm_boxBracket_coeff p hd.le,
    ← pRad_zero p, pRad_lt_pRad]
  exact_mod_cast hd

private theorem desc : BoxDescends p (motion p S π y) ξ :=
  ⟨h.letter.lift, h.dvd_left⟩

theorem mem_untilt (pw : Witt.Primitive ξ) (a : A) (r : ℚ) :
    algebraMap _ _ a ∈ boxSlice p (motion p S π y) r ↔
      ‖Witt.Untilt.eval pw a‖ ≤ pRad p r := by
  rw [h.desc.mem_slice, (boxEval_untilt pw).slice, one_mul]
  rfl

theorem match_untilt (pw : Witt.Primitive ξ) (a : A) (r : ℚ) :
    BoxMatch p (motion p S π y) (algebraMap _ _ a) r ↔
      ‖Witt.Untilt.eval pw a‖ = pRad p r := by
  rw [h.desc.match_iff, (boxEval_untilt pw).match_iff, one_mul]
  rfl

theorem dvd_motion (z : A) :
    motion p S π y ∣ motion p S π z - algebraMap _ _ (y-z) := by
  obtain ⟨u,hu⟩ := h.off
  exact ⟨1-u*algebraMap _ _ (y-z), by rw [mul_sub,← mul_assoc, ← hu]; simp only [motion,map_sub]; ring⟩

theorem motion_mem_untilt (pw : Witt.Primitive ξ) (z : A) (r : ℚ) :
    motion p S π z ∈ boxSlice p (motion p S π y) r ↔
      ‖Witt.Untilt.eval pw (y-z)‖ ≤ pRad p r := by
  rw [← h.mem_untilt pw]
  let I := boxSlice p (motion p S π y) r
  have hz := I.mem_of_dvd (h.dvd_motion z) (boxSlice_left _ _ _)
  exact ⟨fun h1 ↦ by simpa using I.sub_mem h1 hz,
    fun h1 ↦ by simpa using I.add_mem hz h1⟩

theorem motion_match_untilt (pw : Witt.Primitive ξ) (z : A) (r : ℚ) :
    BoxMatch p (motion p S π y) (motion p S π z) r ↔
      ‖Witt.Untilt.eval pw (y-z)‖ = pRad p r := by
  rw [← h.match_untilt pw]
  have he := boxPair_congr (h.dvd_motion z)
  rw [boxPair_comm, boxPair_comm (algebraMap _ _ _)] at he
  exact ⟨fun h1 ↦ ⟨h1.nonneg, he.symm.trans h1.eq⟩, fun h1 ↦ ⟨h1.nonneg, he.trans h1.eq⟩⟩

theorem teich_exists (pw : Witt.Primitive ξ)
    {d : ℚ} (hd : 0 ≤ d) (hy : boxBracket p d ∣ y) :
    ∃ z : R, ‖z‖ ≤ pRad p d ∧ boxBracket p d ∣ WittVector.teichmuller p z ∧
      motion p S π y ∣ motion p S π (WittVector.teichmuller p z) := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨z,hz⟩ := Witt.Untilt.exists_dvd_sub_teichmuller pw a
  refine ⟨boxTilt p d * z, ?_, by rw [map_mul, boxBracket_eq]; exact dvd_mul_right .., ?_⟩
  · change ‖(boxTilt p d).val * z.val‖ ≤ _
    rw [norm_mul, boxTilt_val p hd, Tilt.norm_scale]
    exact mul_le_of_le_one_right (pRad_nonneg ..) z.property
  · have hy := h.dvd_motion (WittVector.teichmuller p (boxTilt p d * z))
    rw [dvd_sub_left] at hy
    · exact hy
    · rw [h.dvd_left]
      conv_rhs => rw [map_mul, ← boxBracket_eq, ← mul_sub]
      exact dvd_mul_of_dvd_right hz _

end BoxMotionInfo

theorem BoxSheetInfo.assoc_teich [NumberField K]
    {σ : K →+* Cp p} {j : ℤ} {π : 𝓞 K} {e : ℕ} (hs : BoxSheetInfo σ j π e)
    {y : A} {d : ℚ} (hd : 0 < d) (hy : boxBracket p d ∣ y) :
    ∃ z : R, ‖z‖ ≤ pRad p d ∧ boxBracket p d ∣ WittVector.teichmuller p z ∧
      Associated (motion p (sheet p σ j) π y)
        (motion p (sheet p σ j) π (WittVector.teichmuller p z)) := by
  have h₀ : Uniform σ π e := hs.uniform rfl
  have h := hs.motionInfo hd hy
  obtain ⟨z,hz,hdz,hdvd⟩ := h.teich_exists (h.wittPrimitive h₀.pos hd hy) hd.le hy
  exact ⟨z,hz,hdz,h.letter.word.associated_of_dvd (hs.motionInfo hd hdz).letter.word hdvd⟩

end OAI.ArithmeticGeometry.Langlands
