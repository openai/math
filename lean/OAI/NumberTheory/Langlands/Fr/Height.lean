module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Fr.FramedBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-!
Frame degree and height rules.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

variable [DegreeAPI p]

lemma ord_one : ord (1 : R) = 0 := by
  have h := ord_mul (x := (1 : R)) isUnit_one isUnit_one
  rw [mul_one] at h
  omega

variable [Fintype ι] [DecidableEq ι] {x y : Fr p ι} {d : ℝ}

lemma deg_one : deg (1 : Fr p ι) = 0 := by simp [deg, ord_one]

lemma deg_mul (x y : Fr p ι) : deg (x*y) = deg x + deg y := by
  rw [deg, Units.val_mul, Matrix.det_mul]
  exact ord_mul (Units.isUnit (GeneralLinearGroup.det x)) (Units.isUnit (GeneralLinearGroup.det y))

lemma deg_inv (x : Fr p ι) : deg x⁻¹ = -deg x :=
  eq_neg_of_add_eq_zero_left (by rw [← deg_mul, inv_mul_cancel, deg_one])

lemma SubAt.deg_le (h : SubAt d x y) (hd : 0 < d) : deg y ≤ deg x := by
  have h₀ : 0 ≤ deg (y⁻¹ * x) := (isInt_some _).mp ⟨_, hd, IntM.det h⟩
  rw [deg_mul, deg_inv] at h₀
  omega

lemma deg_rat (g : GL ι ℚ_[p]) : deg (rat g) = g.val.det.valuation := by
  unfold deg
  rw [← ord_padic g.val.det, RingHom.map_det]
  rfl

lemma SubAt.deg_mul_nonneg (h : SubAt d x y) (hd : 0 ≤ d) :
    0 ≤ d * ((deg x : ℝ) - deg y) := by
  rcases hd.eq_or_lt with h' | h'
  · simp [← h']
  · exact mul_nonneg hd (sub_nonneg.mpr (by exact_mod_cast h.deg_le h'))

lemma boxGap_span [SpanAPI p] (hd : 0 ≤ d) (h : SubAt d x y) :
    boxGap p (span d y) (span d x) = d * ((deg x : ℝ) - deg y) := by
  rw [boxGap, boxOut_span hd h, ENNReal.toReal_ofReal (h.deg_mul_nonneg hd)]

open MeasureTheory

omit [DegreeAPI p] in
lemma height_const (x : Fr p ι) :
    height (fun _ => x) = deg x * logP p := by
  simp [height, slit, measureReal_def, (logP_pos p).le, mul_comm]

lemma height_one : height (fun _ => (1 : Fr p ι)) = 0 := by
  simp [height_const, deg_one]

variable {M N : ℝ → Fr p ι} {t : ℝ}

omit [DegreeAPI p] in
lemma integrable_deg (h : StepOn M (slit p)) :
    IntegrableOn (fun u => (deg (M u) : ℝ)) (slit p) :=
  (h.map fun x => (deg x : ℝ)).integrableOn_Ioc

lemma height_mul (hM : StepOn M (slit p)) (hN : StepOn N (slit p)) :
    height (fun u => M u * N u) = height M + height N := by
  simp only [height, deg_mul, Int.cast_add]
  exact integral_add (integrable_deg hM) (integrable_deg hN)

lemma height_inv (M : ℝ → Fr p ι) :
    height (fun u => (M u)⁻¹) = - height M := by
  simp [height, deg_inv, integral_neg]

lemma SubTo.height_le (h : SubTo t M N) (ht : 0 < t)
    (hM : StepOn M (slit p)) (hN : StepOn N (slit p)) :
    height N ≤ height M := by
  refine setIntegral_mono_on (integrable_deg hN) (integrable_deg hM) measurableSet_Ioc ?_
  intro u hu
  exact_mod_cast (h u hu).deg_le (mul_pos ht (Real.exp_pos _))

lemma SubTo.rate_le (h : SubTo t M N) (ht : 0 < t)
    (hM : StepOn M (slit p)) (hN : StepOn N (slit p)) (g : GL ι ℚ_[p]) :
    rate g N ≤ rate g M :=
  sub_le_sub (h.height_le ht hM hN) le_rfl

end OAI.NumberTheory.Langlands.Fr
