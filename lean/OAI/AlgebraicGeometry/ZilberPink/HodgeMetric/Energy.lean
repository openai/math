module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SmoothMetric

/-!
# Higgs energy
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter _root_.Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

variable {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ}
variable {p : n → ℤ} {g : Gauge n}

@[expose] def pair (A : Mat n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X => (star A * X).trace.re,by simp [mul_add]⟩,by simp⟩

lemma pair_def (A X : Mat n) : pair A X = (star A * X).trace.re := rfl

lemma pair_self (A : Mat n) : pair A A = ‖A‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),pair_def]
  simp only [trace,diag_apply,mul_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

lemma pair_symm (A X : Mat n) : pair A X = pair X A := by
  rw [pair_def,pair_def,← Complex.conj_re (star A * X).trace]
  rw [← Complex.star_def,← trace_conjTranspose]
  change (star (star A * X)).trace.re = _
  rw [star_mul,star_star]

lemma pair_bound (A X : Mat n) : 2 * pair A X ≤ ‖A‖ ^ 2 + ‖X‖ ^ 2 := by
  have h : 0 ≤ pair (A-X) (A-X) := by rw [pair_self]; positivity
  rw [map_sub,pair_symm _ A,pair_symm _ X,map_sub,map_sub,pair_self,pair_self,pair_symm X A] at h
  linarith

def energy (B : Pairing n) (F : ℂ → Filtration n) (z : ℂ) : ℝ :=
  let H := (B.H (F z))⁻¹
  (H * star (beat B F z) * H * beat B F z).trace.re

lemma energy_eq (hz : Regular B F z) (h : Ortho B F p g z) :
    energy B F z = ‖theta p g z 1‖ ^ 2 := by
  let G := (g z).val
  have u : (B.H (F z))⁻¹ = G * star G := by
    have m : star G * B.H (F z) * G = 1 := h.frames.self_of_nhds.metric
    apply inv_eq_left_inv
    apply (g z).isUnit.mul_right_cancel
    rw [mul_assoc G,mul_assoc G,m,mul_one,one_mul]
  simp only [energy,u,← beat_eq hz h, ← pair_self,pair_def,star_mul,star_star]
  rw [mul_assoc G,mul_assoc G,mul_assoc G,trace_mul_comm G]
  simp [G,mul_assoc]

lemma energy_cont (hz : Regular B F z) : ContinuousAt (energy B F) z := by
  let := Schwarz.of_prerequisites
  obtain ⟨p,g,h⟩ := Schwarz.gauge hz
  exact ((theta_smooth hz h).continuousAt.norm.pow _).congr
    (((eventually_eventually_nhds.mpr hz).and h.eventually).mono fun _ e => (energy_eq e.1 e.2).symm)

@[expose] def commTerm (T : Mat n) := T * star T - star T * T

lemma pair_comm (D T : Mat n) :
    pair (D * T - T * D) T = pair D (commTerm T) := by
  rw [pair_def,pair_def,star_sub,star_mul,star_mul,commTerm,mul_sub,sub_mul,
    trace_sub,trace_sub,mul_assoc (star T),trace_mul_comm (star T),mul_assoc,mul_assoc]

lemma pair_sq (A X : Mat n) {L : ℝ} (pos : 0 < L) (h : ‖A‖ ^ 2 ≤ L) :
    (pair A X) ^ 2 ≤ L * ‖X‖ ^ 2 := by
  let t := pair A X / L
  have h1 := pair_bound (t • A) X
  rw [pair_symm,map_smul,pair_symm X,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h1
  have h2 := h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg t)) _)
  have e : t * L = pair A X := div_mul_cancel₀ _ pos.ne'
  rw [← e] at h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h2 pos.le]

@[expose] def cap (B : Pairing n) : ℝ := 1 + Fintype.card n * (B.L : ℝ)^2

lemma cap_ge_one : 1 ≤ cap B := by unfold cap; exact le_add_of_nonneg_right (by positivity)

lemma cap_le (h : Ortho B F p g z) :
    let T := theta p g z 1
    (‖T‖ ^ 2)^2 ≤ cap B * ‖commTerm T‖ ^ 2 := by
  intro T
  let D : Mat n := diagonal (fun i => -(p i : ℂ))
  have e : D * T - T * D = T := by
    have th : ShiftHomog p p (-1) T := shiftHomog_shiftPart
    ext i j
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
    by_cases d : p i - p j = -1
    · rw [show (p i : ℂ) = p j - 1 by exact_mod_cast (show p i = p j - 1 by omega)]
      ring
    · simp [th d]
  have t : pair D (commTerm T) = ‖T‖ ^ 2 := by rw [← pair_comm,e,pair_self]
  rw [← t]
  refine pair_sq _ _ (lt_of_lt_of_le zero_lt_one cap_ge_one) ?_
  unfold cap
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  simp [D,diagonal_apply]
  have := Finset.mem_Icc.mp (h.frames.self_of_nhds.step i)
  have h' : |(p i : ℝ)| ≤ B.L := by exact_mod_cast (abs_le.mpr this : |p i| ≤ B.L)
  rw [Finset.sum_eq_single i (fun x _ e => by simp [Ne.symm e]) (by simp),sq_le_sq]
  simpa using h'

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
