module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingVerticalStrip
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSpectra
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Decay of the residue exponential
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

lemma geometric_power {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x : A) (h : ∀ z ∈ spectrum ℂ x, ‖z‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ k : ℕ in atTop, ‖x ^ k‖ ≤ r ^ k := by
  cases subsingleton_or_nontrivial A
  · refine ⟨1/2, by norm_num, by norm_num, .of_forall fun k => ?_⟩
    rw [Subsingleton.elim (x ^ k) 0, norm_zero]
    positivity
  have h1 : spectralRadius ℂ x < 1 := by
    simpa only [ENNReal.coe_one] using
      spectrum.spectralRadius_lt_of_forall_lt x (r := 1) h
  obtain ⟨r, hxr, hr⟩ := exists_between h1
  have hr0 : 0 < r := zero_le.trans_lt hxr
  have hr' : r ≠ ⊤ := (hr.trans ENNReal.one_lt_top).ne
  refine ⟨r.toReal, ENNReal.toReal_pos hr0.ne' hr', ?_, ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal hr' ENNReal.one_ne_top).mpr hr
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x).eventually
    (gt_mem_nhds hxr), eventually_gt_atTop 0] with k hk hk0
  have h := ENNReal.toReal_mono hr' (le_of_lt hk)
  rw [one_div, ENNReal.toReal_ofReal (by positivity)] at h
  simpa [Real.rpow_inv_natCast_pow (norm_nonneg _) hk0.ne'] using
    pow_le_pow_left₀ (by positivity) h k

local notation "Mat" => Matrix n n ℂ

def residueExp (R : Matrix n n ℂ) (z : ℂ) := NormedSpace.exp ((τ * z) • R)

lemma residueExp_add (R : Mat) (z w : ℂ) : residueExp R (z+w) = residueExp R z * residueExp R w := by
  unfold residueExp
  rw [mul_add, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl R).smul_left _).smul_right _)

lemma residueExp_nat (R : Mat) (z : ℂ) (k : ℕ) : residueExp R (k * z) = residueExp R z ^ k := by
  unfold residueExp
  rw [mul_left_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  exact NormedSpace.exp_nsmul ..

lemma residueExp_dual (R : Mat) (z : ℂ) : residueExp R z * residueExp (1-R) z = q z • 1 := by
  have h : Commute R (1-R) := (Commute.one_right R).sub_right (.refl R)
  unfold residueExp q
  erw [← NormedSpace.exp_add_of_commute ((h.smul_left (τ*z)).smul_right (τ*z)), ← smul_add,
    add_sub_cancel, Complex.exp_eq_exp_ℂ]
  simp only [Algebra.smul_def, mul_one]
  erw [NormedSpace.map_exp _ (continuous_algebraMap ℂ Mat)]

lemma residueExp_spec (R : Mat) (z : ℂ) :
    spectrum ℂ (residueExp R z) = (fun t => Complex.exp (τ * z * t)) '' spectrum ℂ R := by
  erw [residueExp, OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis.spectrum_exp ((τ*z) • R),
    OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis.spectrum_smul, image_image]

lemma residueExp_unit {R : Mat} (h : Band R) : IsUnit (1 - residueExp R 1) := by
  suffices (1 : ℂ) ∉ spectrum ℂ (residueExp R 1) by
    simpa [spectrum.mem_iff] using this
  rw [residueExp_spec]
  rintro ⟨t,ht,e⟩
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
  rw [mul_one, mul_comm τ] at hk
  have e' := mul_right_cancel₀ τ_ne hk
  subst t
  obtain ⟨-,h0,h1⟩ := h k ht
  rw [Complex.intCast_re] at h0 h1
  have : 0 < k := by exact_mod_cast h0
  have : k < 1 := by exact_mod_cast h1
  omega

lemma level_delta (z : ℂ) (h : 0 ≤ z.im) : |z.im - level z| ≤ 1 := by
  unfold level
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h))]
  linarith [Nat.lt_floor_add_one z.im]

lemma residueExp_decaysOnStrip {R : Mat} (h : ∀ t ∈ spectrum ℂ R, 0 < t.re) (b : ℝ) : DecaysOnStrip b (residueExp R) := by
  have s : ∀ t ∈ spectrum ℂ (residueExp R Complex.I), ‖t‖ < 1 := by
    rw [residueExp_spec]
    rintro _ ⟨t,ht,rfl⟩
    simp [τ, Complex.norm_exp]
    exact mul_pos (by positivity) (h t ht)
  obtain ⟨r,hr,h1,p⟩ := geometric_power _ s
  have c : Continuous (residueExp R) :=
    NormedSpace.exp_continuous.comp ((continuous_const.mul continuous_id).smul continuous_const)
  obtain ⟨K,k⟩ := (isCompact_closedBall (0 : ℂ) (b+1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨r, |K|, hr,h1, abs_nonneg _, strip_iff.mpr ?_⟩
  filter_upwards [level_top.eventually p, sky_im.eventually (eventually_ge_atTop 0)]
    with z hp hz hb
  have g := residueExp_add R (z - level z * Complex.I) (level z * Complex.I)
  rw [sub_add_cancel, residueExp_nat] at g
  rw [g]
  refine (norm_mul_le ..).trans (mul_le_mul ((k _ ?_).trans (le_abs_self _)) hp
    (norm_nonneg _) (abs_nonneg _))
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa using add_le_add hb (level_delta z hz)

lemma dual_pos {R : Mat} (h : Band R) (t) (ht : t ∈ spectrum ℂ (1-R)) : 0 < t.re := by
  have e := spectrum.singleton_sub_eq R (1 : ℂ)
  rw [_root_.map_one] at e
  rw [← e] at ht
  obtain ⟨one, rfl, u,hu,rfl⟩ := ht
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr (h u hu).2.2

def ResidueStrip (R : Matrix n n ℂ) : Prop :=
  ∀ t ∈ spectrum ℂ R, 0 < t.re ∧ t.re ≤ 1

lemma residueStrip_band {R : Mat} (h : Band R) : ResidueStrip R :=
  fun t ht => ⟨(h t ht).2.1, (h t ht).2.2.le⟩

lemma residueStrip_nil {R : Mat} (h : IsNilpotent (R-1)) : ResidueStrip R := by
  intro t ht
  have e := spectrum.sub_singleton_eq R (1 : ℂ)
  rw [_root_.map_one] at e
  have hu : t - 1 ∈ spectrum ℂ (R-1) := e ▸ ⟨t,ht,1,rfl,rfl⟩
  rw [sub_eq_zero.mp ((OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis.nil_iff_spectrum _).mp h hu)]; simp

lemma band_half : Band ((2⁻¹ : ℂ) • (1 : Mat)) := by
  intro t ht
  have e : t = 2⁻¹ := by
    by_contra hn
    apply spectrum.mem_iff.mp ht
    rw [Algebra.smul_def, mul_one, ← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _
  rw [e]; norm_num
