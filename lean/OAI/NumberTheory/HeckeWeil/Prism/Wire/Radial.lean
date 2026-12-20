module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Range

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real

variable {R : Type} [Finite R] [Nonempty R]
variable (v : Studio R)

/-- Focus coordinates. -/
abbrev Coord := ℝ × Plane

/-- Focus map to physical Site. -/
def focus (p : Coord) : Site := WithLp.toLp 2 (-v.δ - p.1, √v.δ • p.2)

/-- Radial excess. -/
def u (p) := ‖v.focus p‖ - v.δ

/-- Approximate radial excess. -/
def U (p : Coord) := p.1 + ‖p.2‖ ^ 2 / 2

/-- Density in focus coordinates (not normalized). -/
def conePDF (p) := v.δ * rexp (v.Rlog + v.δ) * betaSite 0 (v.focus p)

/-- Limiting density in focus coordinates on positive halfspace. -/
def idealPDF (p) := rexp (-U p) / (2 * π)

lemma exp_R : rexp v.Rlog ≤ 1 + 4 * v.ν := by
  have h := Real.add_one_le_exp (-v.Rlog)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  have t : 2 * v.ν ≤ 1 / 2 := by linarith [v.ν_le]
  refine le_of_mul_le_mul_left ?_ (show 0 < -v.Rlog + 1 by linarith [v.R_bulk.2])
  refine h.trans ?_
  nlinarith [v.R_bulk.2, v.ν_pos]

/-- Rational correction in radial kernel. -/
def tailFactor (z : ℝ) := (1 + z) / (1 - z) ^ 3

lemma beta_formula (r : ℝ) :
    beta 0 r = rexp (-r) * tailFactor (rexp (-r)) / (2 * π * r) := by
  have h : rexp (- (r / 2)) = rexp (r / 2) * rexp (-r) := by rw [← exp_add]; ring_nf
  rw [beta_unlimited, fullBeta, sinh_eq, cosh_eq, h,
    ← mul_one_sub, ← mul_one_add]
  have e : rexp (r / 2) ^ 2 * rexp (-r) = 1 := by rw [sq, ← exp_add, ← exp_add]; ring_nf; simp
  unfold tailFactor
  rw [← one_mul (_ / _)]
  nth_rw 1 [← e]
  field_simp; norm_num

lemma factor_bounds {z} (hz : 0 ≤ z) (tiny : z ≤ v.ν) :
    1 ≤ rexp v.Rlog * tailFactor z ∧
    rexp v.Rlog * tailFactor z ≤ 1 + 32 * v.ν := by
  have t := tiny.trans v.ν_le
  have pos : 0 < (1 - z) ^ 3 := pow_pos (by linarith) _
  have lower : 1 ≤ tailFactor z :=
    (one_le_div pos).mpr ((pow_le_one₀ (by linarith) (by linarith)).trans (by linarith))
  have upper : tailFactor z ≤ 1 + 10 * z := by
    have cube : 1 - 3 * z ≤ (1 - z) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 3 - z by linarith)]
    have k : (3 / 4 : ℝ) ^ 3 ≤ (1 - z) ^ 3 := by gcongr; linarith
    rw [tailFactor, div_le_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left k hz]
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr v.R_bulk.1) lower, ?_⟩
  have := v.ν_pos
  refine (mul_le_mul v.exp_R upper (by linarith) (by linarith)).trans ?_
  nlinarith

/-- Correction factor after focusing. -/
def adj (p) := v.δ / ‖v.focus p‖ * (rexp v.Rlog * tailFactor (rexp (-‖v.focus p‖)))

omit [Finite R] [Nonempty R] in
lemma pdf_eq (p) : v.conePDF p = rexp (-v.u p) * v.adj p / (2 * π) := by
  rw [conePDF, betaSite, beta_formula, u, adj, exp_add, neg_sub, sub_eq_add_neg, exp_add]
  ring

variable {p : Coord} (hp : 0 ≤ p.1)

include hp

lemma geometry :
    0 ≤ v.u p ∧ v.u p ≤ U p ∧ v.δ * (U p - v.u p) ≤ (v.u p) ^ 2 ∧ ‖p‖ ≤ 1 + v.u p := by
  have h := v.δ_pos
  have sq : ‖v.focus p‖ ^ 2 = (v.δ + p.1) ^ 2 + v.δ * ‖p.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [focus, norm_smul, mul_pow, sq_sqrt h.le]; ring
  have uf : p.1 ≤ v.u p := by
    rw [u, le_sub_iff_add_le, add_comm]
    nlinarith [norm_nonneg (v.focus p), mul_nonneg h.le (sq_nonneg ‖p.2‖)]
  have k : 2 * v.δ * (U p - v.u p) = (v.u p) ^ 2 - p.1 ^ 2 := by
    unfold u U; linarith
  have z := hp.trans uf
  refine ⟨z, ?_, by nlinarith, ?_⟩
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (show 0 < 2 * v.δ by positivity), k]
    nlinarith
  · rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hp]
    refine max_le (by linarith) ?_
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ h
    unfold U at k
    nlinarith [le_mul_of_one_le_left (sq_nonneg (v.u p)) v.δ_one]

lemma adj_error :
    -(v.u p) ≤ v.δ * (v.adj p - 1) ∧ v.δ * (v.adj p - 1) ≤ 32 := by
  have h := v.δ_pos
  have hu := (v.geometry hp).1
  have e : v.δ ≤ ‖v.focus p‖ := sub_nonneg.mp hu
  have rpos := h.trans_le e
  obtain ⟨lo, hi⟩ := v.factor_bounds (exp_pos _).le
    ((exp_le_exp.mpr (neg_le_neg e)).trans v.exp_small)
  constructor
  · have low : v.δ / ‖v.focus p‖ ≤ v.adj p :=
      le_mul_of_one_le_right (by positivity) lo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right low 1) h.le)
    unfold u
    field_simp
    nlinarith [sq_nonneg (‖v.focus p‖ - v.δ)]
  · have high : v.adj p ≤ 1 + 32 * v.ν :=
      (mul_le_of_le_one_left (zero_le_one.trans lo) ((div_le_one rpos).mpr e)).trans hi
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right high 1) h.le).trans ?_
    linarith [v.δν]

lemma adj_diff :
    |v.δ * (v.adj p - rexp (v.u p - U p))| ≤ 32 * (2 + v.u p) ^ 2 := by
  obtain ⟨lo, hi⟩ := v.adj_error hp
  obtain ⟨h, k, e, _⟩ := v.geometry hp
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v.u p - U p)) v.δ_pos.le
  have a := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (sub_nonpos.mpr k)) v.δ_pos.le
  rw [abs_le]; constructor <;> linarith [sq_nonneg (v.u p)]

/-- Radial error constant. -/
def radialC := 32 * rexp 2 * (Nat.factorial 7 : ℝ) / (2 * π)

omit hp in
lemma radialC_nonneg : 0 ≤ radialC := by unfold radialC; positivity

lemma radial :
    (1 + ‖p‖) ^ 5 * (v.δ * |v.conePDF p - idealPDF p|) ≤ radialC := by
  obtain ⟨h, _, _, n⟩ := v.geometry hp
  rw [pdf_eq, idealPDF, ← sub_div,
      show -U p = -v.u p + (v.u p - U p) from by ring, exp_add, ← mul_sub,
      abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by positivity : 0 < 2 * π),
      ← mul_div_assoc, mul_left_comm v.δ, ← abs_of_pos v.δ_pos, ← abs_mul,
      ← mul_div_assoc]
  unfold radialC
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (2 + v.u p) ^ 5 * (rexp (-v.u p) * (32 * (2 + v.u p) ^ 2)) := by
      gcongr 2
      · linarith
      · exact v.adj_diff hp
    _ = 32 * (rexp (-v.u p) * (2 + v.u p) ^ 7) := by ring
    _ ≤ 32 * (rexp (-v.u p) * (rexp (2 + v.u p) * Nat.factorial 7)) := by
      gcongr
      rw [← div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 7)]
      exact pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by rw [← mul_assoc (rexp _), ← exp_add]; ring_nf

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
