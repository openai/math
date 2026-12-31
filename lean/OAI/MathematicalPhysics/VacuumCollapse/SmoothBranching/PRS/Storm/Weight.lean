module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted chamber norms

For the rough parametrix in a chamber use three energy norms on fields,
typically with smooth representatives. Integration in one spacetime cell:

* `dn`: weighted L² of source (density R)
* `xn`: weighted L² of field (density 1/R)
* `zn`: X of gradient plus X of field/R

Here R is a smoothed or Lipschitz regularization of distance to the active axes.
We often use twists and extend R periodically; the definitions here need none of that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set MeasureTheory

/-- Spacetime cell over a time set. -/
def strip (T : Set ℝ) : Set (V 4) :=
  {x | x 0 ∈ T ∧ sp x ∈ Ha.cube}

def cell (P : ℝ) : Set (V 4) := strip (Icc 0 P)

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def dn (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) : ℝ :=
  √(∫ x in S, R x * ‖f x‖ ^ 2)

def xn (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) : ℝ :=
  dn S (fun x => (R x)⁻¹) f

def zn [NormedSpace ℝ E] (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) : ℝ :=
  xn S R (grad f) + xn S R (fun x => (R x)⁻¹ • f x)

structure Weight (P : ℝ) (R : V 4 → ℝ) : Prop where
  cont : Continuous R
  pos : ∀ x, 0 < R x
  per : (Ground.curry R).Per univ
  time : Function.Periodic (Ground.curry R) P

lemma dn_nonneg (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) :
    0 ≤ dn S R f := Real.sqrt_nonneg _

lemma xn_nonneg (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) :
    0 ≤ xn S R f := dn_nonneg ..

lemma zn_nonneg [NormedSpace ℝ E] (S : Set (V 4)) (R : V 4 → ℝ) (f : V 4 → E) :
    0 ≤ zn S R f := add_nonneg (xn_nonneg ..) (xn_nonneg ..)

lemma compact_strip {T : Set ℝ} (hT : IsCompact T) : IsCompact (strip T) := by
  suffices strip T = txCLE 3 '' (T ×ˢ Ha.cube) by
    rw [this]
    exact (hT.prod (isCompact_closedBall ..)).image (txCLE 3).continuous
  ext x
  constructor
  · exact fun h => ⟨(x 0, sp x), h, tx_sp x⟩
  · rintro ⟨⟨t, y⟩, h, rfl⟩
    change tx t y 0 ∈ T ∧ sp (tx t y) ∈ Ha.cube
    rw [tx_zero, sp_tx]
    exact h

lemma compact_cell (P : ℝ) : IsCompact (cell P) :=
  compact_strip isCompact_Icc

variable {S : Set (V 4)} {R R' : V 4 → ℝ} {f : V 4 → E}

lemma dn_smul [NormedSpace ℝ E] (S : Set (V 4)) (R : V 4 → ℝ)
    (c : ℝ) (f : V 4 → E) :
    dn S R (c • f) = |c| * dn S R f := by
  simp only [dn, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_left_comm (R _) (c ^ 2), integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dn_le_mul {g : V 4 → F} {c : ℝ} (hS : IsCompact S)
    (hR : ContinuousOn R S) (hR' : ContinuousOn R' S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hc : 0 ≤ c)
    (h : ∀ x ∈ S, R x * ‖f x‖ ^ 2 ≤ c ^ 2 * (R' x * ‖g x‖ ^ 2)) :
    dn S R f ≤ c * dn S R' g := by
  have q := setIntegral_mono_on (μ := volume)
    ((hR.mul (hf.norm.pow 2)).integrableOn_compact hS)
    (((hR'.mul (hg.norm.pow 2)).const_mul _).integrableOn_compact hS)
    hS.measurableSet h
  rw [integral_const_mul] at q
  have v := Real.sqrt_le_sqrt q
  rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at v

private lemma dn_lp [NormedSpace ℝ E] (hS : IsCompact S) (hR : ContinuousOn R S)
    (h0 : ∀ x ∈ S, 0 ≤ R x) (hf : ContinuousOn f S) :
    dn S R f = lpNorm ((fun x => √(R x)) • f) 2 (volume.restrict S) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
      ((hR.sqrt.smul hf).aestronglyMeasurable hS.measurableSet)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [dn, Real.sqrt_eq_rpow, one_div]
  congr 1
  apply setIntegral_congr_fun hS.measurableSet
  intro x hx
  simp [norm_smul, mul_pow, Real.sq_sqrt (h0 x hx)]

lemma dn_add [NormedSpace ℝ E] {g : V 4 → E}
    (hS : IsCompact S) (hR : ContinuousOn R S)
    (h0 : ∀ x ∈ S, 0 ≤ R x)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    dn S R (f + g) ≤ dn S R f + dn S R g := by
  rw [dn_lp hS hR h0 (hf.add hg), dn_lp hS hR h0 hf, dn_lp hS hR h0 hg, smul_add]
  refine lpNorm_add_le ?_ (by norm_num)
  have c := hR.sqrt.smul hf
  rw [← integrable_norm_rpow_iff (c.aestronglyMeasurable hS.measurableSet)
    (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (c.norm.pow 2).integrableOn_compact hS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
