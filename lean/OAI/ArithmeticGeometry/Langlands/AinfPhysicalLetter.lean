module

public import OAI.ArithmeticGeometry.Langlands.LetterDefs
public import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals
public import OAI.NumberTheory.Langlands.Ainf.Kernel

/-!
# The physical letter in Ainf

`box_dvd_theta`, `boxSlice_theta`, `boxMatch_theta`, with variants at all
twists via `boxEval_thetaIterate`.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p

/-- Evaluation at a letter, with values in a normed field.
Identifies the principal quotient with the integers. -/
structure BoxEval {T : Type*} [CommRing T] [Algebra A T] {L : Type*} [NormedField L]
    (x : T) (f : T →+* L) (weight : ℝ) : Prop where
  dvd (y : T) : x ∣ y ↔ f y = 0
  bound (y : T) : ‖f y‖ ≤ 1
  surj (a : L) : ‖a‖ ≤ 1 → ∃ y, f y = a
  pos : 0 < weight
  scale {r : ℚ} (hr : 0 ≤ r) :
    ‖f (boxScale p T r)‖ = pRad p (weight * r)

namespace BoxEval

variable {p} {T : Type*} [CommRing T] [Algebra (AinfC p) T] {L : Type*} [NormedField L]
variable {x : T} {f : T →+* L} {w : ℝ} (h : BoxEval p x f w)
include h

theorem mem (y z : T) : z ∈ boxPair x y ↔ ‖f z‖ ≤ ‖f y‖ := by
  constructor
  · intro hm
    obtain ⟨a,b,rfl⟩ := mem_boxPair.mp hm
    rw [map_add, map_mul, (h.dvd x).mp dvd_rfl, mul_zero, zero_add, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.bound b)
  · intro hm
    by_cases hy : f y = 0
    · rw [hy, norm_zero, norm_le_zero_iff] at hm
      exact Ideal.mem_of_dvd _ ((h.dvd z).mpr hm) (boxPair_left _ _)
    obtain ⟨b,hb⟩ := h.surj (f z / f y) (by rwa [norm_div, div_le_one (norm_pos_iff.mpr hy)])
    have hd : x ∣ z - b*y := by
      rw [h.dvd, map_sub, map_mul, hb, div_mul_cancel₀ _ hy, sub_self]
    obtain ⟨a,ha⟩ := hd
    exact mem_boxPair.mpr ⟨a,b, by rw [mul_comm a, ← ha, sub_add_cancel]⟩

theorem slice (y : T) (r : ℚ) :
    y ∈ boxSlice p x r ↔ ‖f y‖ ≤ pRad p (w*r) := by
  rw [boxSlice, h.mem]
  rcases le_total 0 r with hr|hr
  · rw [h.scale hr]
  · rw [boxScale, boxBracket_nonpos p hr, map_one, map_one, norm_one]
    refine iff_of_true (h.bound y) ((h.bound y).trans ?_)
    rw [← pRad_zero p, pRad_le_pRad]
    exact mul_nonpos_of_nonneg_of_nonpos h.pos.le (by exact_mod_cast hr)

theorem match_iff (y : T) (r : ℚ) :
    BoxMatch p x y r ↔ ‖f y‖ = pRad p (w*r) := by
  constructor
  · intro hm
    rw [← h.scale hm.nonneg, le_antisymm_iff, ← h.mem, ← h.mem, ← boxSlice,
      ← hm.eq]
    refine ⟨boxPair_right _ _, ?_⟩
    rw [hm.eq]
    exact boxPair_right _ _
  · intro he
    have hb := h.bound y
    rw [he, ← pRad_zero p, pRad_le_pRad, mul_nonneg_iff_of_pos_left h.pos,
      Rat.cast_nonneg] at hb
    refine ⟨hb, ?_⟩
    ext1 z
    rw [h.mem, h.slice, he]

theorem norm_le_of_dvd {y z : T} (hd : y ∣ z) : ‖f z‖ ≤ ‖f y‖ :=
  (h.mem _ _).mp (Ideal.mem_of_dvd _ hd (boxPair_right _ _))

theorem norm_eq {y z : T} (he : Associated y z) : ‖f y‖ = ‖f z‖ :=
  le_antisymm (h.norm_le_of_dvd he.symm.dvd) (h.norm_le_of_dvd he.dvd)

theorem not_unit : ¬ IsUnit x := by
  intro hu
  have hh := hu.map f
  rw [(h.dvd x).mp dvd_rfl] at hh
  exact not_isUnit_zero hh

variable [IsLocalRing T]

theorem unit_iff (y : T) : IsUnit y ↔ ‖f y‖ = 1 := by
  constructor
  · intro hu
    have he : ‖f 1‖ ≤ ‖f y‖ := h.norm_le_of_dvd hu.dvd
    rw [map_one, norm_one] at he
    exact le_antisymm (h.bound _) he
  · intro he
    by_contra hn
    let I := IsLocalRing.maximalIdeal T
    have hs : boxPair x y ≤ I := (boxPair_le _).mpr ⟨h.not_unit, hn⟩
    have h1 : 1 ∈ I := hs ((h.mem y 1).mpr (by rw [map_one, norm_one, he]))
    exact h1 isUnit_one

theorem lift_associated (a : L) (y : T) (he : ‖f y‖ = ‖a‖) :
    ∃ z, Associated y z ∧ f z = a := by
  by_cases hy : f y = 0
  · have ha : a = 0 := norm_eq_zero.mp (by rw [← he, hy, norm_zero])
    exact ⟨y, Associated.refl y, hy.trans ha.symm⟩
  have hd : ‖a / f y‖ = 1 := by rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hy)]
  obtain ⟨u,hu⟩ := h.surj _ hd.le
  have huu := (h.unit_iff u).mpr (by rw [hu, hd])
  exact ⟨y*u, ⟨huu.unit,rfl⟩, by rw [map_mul, hu, mul_div_cancel₀ _ hy]⟩

end BoxEval

theorem box_theta_generator :
    Ainf.Generator ((p : A) - boxBracket p 1) := by
  apply Ainf.generator_of_norm
  · rw [map_sub, sub_eq_zero, map_natCast]
    apply Subtype.ext
    rw [theta_boxBracket p zero_le_one, QpBar.scale_one, map_natCast]
    exact map_natCast (unitBall _).subtype _
  · rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_sub, norm_neg, boxBracket_eq,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    change ‖(boxTilt p 1).val‖ = _
    rw [boxTilt_val p zero_le_one, Tilt.norm_scale_one]

theorem box_dvd_theta (x : A) :
    (p : A) - boxBracket p 1 ∣ x ↔ Ainf.theta p (Cp p) x = 0 :=
  ((box_theta_generator p).theta_eq_zero _).symm

theorem theta_boxPhi (j : ℤ) (x : A) :
    Ainf.theta p (Cp p) (boxPhi p j x) = Ainf.thetaIterate p (Cp p) j x := by
  rw [boxPhi_eq]; rfl

theorem box_dvd_thetaIterate (j : ℤ) (x : A) :
    (p : A) - boxBracket p ((p : ℚ)^(-j)) ∣ x ↔ Ainf.thetaIterate p (Cp p) j x = 0 := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← theta_boxPhi, ← box_dvd_theta, ← map_dvd_iff (boxPhi p j),
    map_sub, map_natCast, boxPhi_boxBracket, ← zpow_add₀ hp, add_neg_cancel, zpow_zero]

theorem boxEval_thetaIterate (j : ℤ) :
    BoxEval p ((p : A) - boxBracket p ((p : ℚ)^(-j)))
      ((unitBall _).subtype.comp (Ainf.thetaIterate p (Cp p) j)) ((p : ℝ)^j) where
  dvd y := by
    rw [box_dvd_thetaIterate]
    exact Subtype.ext_iff
  bound y := (Ainf.thetaIterate p (Cp p) j y).property
  surj a ha := by
    obtain ⟨x,hx⟩ := Ainf.theta_surjective p (Cp p) ⟨a,ha⟩
    obtain ⟨y,rfl⟩ := (boxPhi p j).surjective x
    rw [theta_boxPhi] at hx
    exact ⟨y,congrArg Subtype.val hx⟩
  pos := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  scale {r} hr := by
    change ‖(Ainf.thetaIterate p (Cp p) j (boxBracket p r) : Cp p)‖ = _
    rw [← theta_boxPhi, boxPhi_boxBracket, theta_boxBracket, norm_algebraMap,
      norm_one, mul_one, QpBar.norm_scale, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast]
    positivity

theorem boxEval_theta :
    BoxEval p ((p : A) - boxBracket p 1)
      ((unitBall _).subtype.comp (Ainf.theta p (Cp p))) 1 := by
  simpa using boxEval_thetaIterate p 0

theorem boxSlice_theta (x : A) (r : ℚ) :
    x ∈ boxSlice p ((p : A) - boxBracket p 1) r ↔ ‖Ainf.theta p (Cp p) x‖ ≤ pRad p r := by
  rw [(boxEval_theta p).slice, one_mul]
  rfl

theorem boxMatch_theta (x : A) (r : ℚ) :
    BoxMatch p ((p : A) - boxBracket p 1) x r ↔ ‖Ainf.theta p (Cp p) x‖ = pRad p r := by
  rw [(boxEval_theta p).match_iff, one_mul]
  rfl

end OAI.ArithmeticGeometry.Langlands
