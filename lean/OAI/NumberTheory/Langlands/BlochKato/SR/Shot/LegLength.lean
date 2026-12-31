module

public import OAI.NumberTheory.Langlands.BlochKato.SR.ThetaBand
public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Speed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spectral length between two points

Normalized length bound by integrated surplus along a unit-speed path.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Shot
open Set Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}
  (z : Shot R K)

lemma stable : HS.Trace z.p.D.d z.w 0 := by
  obtain ⟨_,_,h⟩ := z.bright
  exact h.1

lemma surplus_eq (y) : (z.st y).S = z.Λ^2 * z.surplus y := by
  rw [surplus,mul_div_cancel₀ _ (pow_ne_zero _ z.Λpos.ne')]

lemma sqrt_eq (y) :
    √(2 * (z.st y).S) = z.Λ * √(2 * z.surplus y) := by
  rw [z.surplus_eq,mul_left_comm,sqrt_mul (sq_nonneg _),sqrt_sq z.Λpos.le]

lemma w_eq (x y) :
    z.w (z.st x).z - z.w (z.st y).z = z.Λ • (z.W x - z.W y) := by
  simp only [W,← smul_sub,sub_sub_sub_cancel_right,smul_smul,
    mul_inv_cancel₀ z.Λpos.ne',one_smul]

lemma dist_w (x y) :
    dist (z.w (z.st x).z) (z.w (z.st y).z) = z.Λ * dist (z.W x) (z.W y) := by
  rw [dist_eq_norm_sub,z.w_eq,norm_smul,Real.norm_eq_abs,abs_of_pos z.Λpos,← dist_eq_norm_sub]

variable {a b c u : ℝ}

lemma walk (g : ℝ → z.p.D.X) (hg : ∀ x y, dist (g x) (g y) ≤ |x-y|)
    (hab : a ≤ b) (hb : ThetaBand z.B c a b)
    (f : ℝ → ℝ) (hc : Continuous f) (e : ∀ t, z.surplus (g t) = f t)
    (hu : 0 < u) :
    dist (z.W (g b)) (z.W (g a)) ≤
      (b-a)*u + c * arθ z.B f / u := by
  have nn (s) : 0 ≤ f s := e s ▸ z.surplus_nn _
  let F t := z.Λ * (t*u + (∫ s in a..t, f s)/u)
  have d (t) : HasDerivAt F (z.Λ * (u + f t/u)) t := by
    have di := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const u).add
      (di.div_const u)).const_mul z.Λ
  have cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have pay (t) : 1 * √(2 * (z.st (g t)).S) ≤ z.Λ * (u + f t/u) := by
    rw [one_mul,z.sqrt_eq,e]
    refine mul_le_mul_of_nonneg_left ?_ z.Λpos.le
    rw [← sub_le_iff_le_add', le_div_iff₀ hu]
    have hx := sq_sqrt (show 0 ≤ 2 * f t by linarith [nn t])
    linear_combination hx / 2 + (sq_nonneg (√(2 * f t) - u)) / 2 + (sq_nonneg u)/2
  have len := Station.length (p := fun t => z.st (g t)) (K := 1)
    z.stable (fun _ _ => ⟨rfl,rfl⟩) hab
    (fun x _ y _ => (hg x y).trans_eq (mul_one _).symm)
    F _ cont.continuousOn (fun t _ => (d t).hasDerivWithinAt)
    (fun t _ => pay t)
  rw [z.dist_w] at len
  apply le_of_mul_le_mul_left _ z.Λpos
  apply len.trans
  unfold F
  rw [intervalIntegral.integral_same,zero_div,add_zero,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ z.Λpos.le
  linear_combination (hb.integral hab hc nn) / u

variable [Nonempty ι]

lemma walk_h (r : ℝ) (hab : a ≤ b) (hb : ThetaBand z.B c a b) (hu : 0 < u) :
    dist (z.W (z.ax b r)) (z.W (z.ax a r)) ≤ (b-a)*u + c * z.Eh r / u := by
  refine z.walk (z.ax · r) ?_ hab hb _ (z.continuous_hS r) (fun _ => rfl) hu
  intro x y
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [z.ax_dist,sq_abs]
  nlinarith

lemma walk_v (s : ℝ) (hab : a ≤ b) (hb : ThetaBand z.B c a b) (hu : 0 < u) :
    dist (z.W (z.ax s b)) (z.W (z.ax s a)) ≤ (b-a)*u + c * z.Ev s / u := by
  refine z.walk (z.ax s) ?_ hab hb _ (z.continuous_vS s) (fun _ => rfl) hu
  intro x y
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [z.ax_dist,sq_abs]
  nlinarith

end OAI.NumberTheory.Langlands.BlochKato.SR.Shot
