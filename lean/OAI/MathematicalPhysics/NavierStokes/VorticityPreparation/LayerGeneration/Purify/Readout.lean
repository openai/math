module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Screen.Scope
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff Topology FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Readout
open Screen LocalizedVorticity.Lens LocalizedVorticity.Lens.Heat

inductive Color where
  | heat
  | comm

def pick (g : Fin 3 → Fin 3 → ℝ) : Color → ℝ
  | .heat => g 0 0
  | .comm => g 0 0 - g 0 1 ^ 2 / g 1 1

/-- Gram on rows. -/
def entry (M : Mat 3 3) (i j) := dot (row i M) (row j M)

/-- Intensity in bleach-squared units, as an observable of
the normalized inverse. -/
def factor (C : Color) (M : Mat 3 3) := pick (entry M) C

def area (M : Mat 3 3) := ‖cross (row 0 M) (row 1 M)‖

variable {M J : Mat 3 3}

lemma area_sq : area M ^ 2 = entry M 0 0 * entry M 1 1 - entry M 0 1 ^ 2 := by
  rw [area, ← dot_self, dot_cross_cross, dot_comm (row 1 M) (row 0 M), sq]; rfl

lemma comm_eq (d : entry M 1 1 ≠ 0) : factor .comm M = area M ^ 2 / entry M 1 1 := by
  rw [area_sq, sub_div, mul_div_cancel_right₀ _ d]; rfl

lemma diag (i) : entry M i i = ‖row i M‖ ^ 2 := dot_self _

lemma factor_heat : factor .heat M = ‖row 0 M‖ ^ 2 := diag 0

lemma comm_le : factor .comm M ≤ factor .heat M :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (by rw [diag]; exact sq_nonneg _))

/-- Matrix and duality budgets in the frame. -/
structure Bound (M J : Mat 3 3) (B : ℝ) : Prop where
  dual : M * J = 1
  direct : ‖J‖ ≤ B
  inverse : ‖M‖ ≤ B

namespace Bound

variable {B : ℝ} (h : Bound M J B)
include h

lemma row_bound (i) : ‖row i M‖ ≤ B := (row_le i M).trans h.inverse
lemma col_bound (i) : ‖col i J‖ ≤ B := (col_le i J).trans h.direct

lemma pos : 0 < B := by pay [product h.dual 0, h.col_bound 0]

lemma entry_le (i j) : |entry M i j| ≤ B ^ 2 := by
  refine (norm_dot_le (row i M) (row j M)).trans ?_
  pay [h.row_bound i, h.row_bound j]

lemma diagonal (i) : (B ^ 2)⁻¹ ≤ entry M i i ∧ entry M i i ≤ B ^ 2 := by
  rw [diag]
  constructor <;> pay [h.row_bound i, product h.dual i, h.col_bound i]

lemma square_pos (i) : 0 < entry M i i := by pay [h.pos, (h.diagonal i).1]

/-- Area times column norm controls the other row.
After cancellation this will bound Schur complement below. -/
lemma sharp : ‖row 1 M‖ ≤ area M * ‖col 0 J‖ := by
  simpa only [cross_cross_left, Heat.dual h.dual, unitVec_apply,
    area, ite_true, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), one_smul, zero_smul, sub_zero] using
    norm_cross_le (cross (row 0 M) (row 1 M)) (col 0 J)

lemma area_cost : (B ^ 2)⁻¹ ≤ area M ∧ area M ≤ B ^ 2 := by
  constructor
  · pay [h.sharp, h.col_bound 0, product h.dual 1, h.col_bound 1]
  · unfold area
    exact (norm_cross_le ..).trans (by pay [h.row_bound 0, h.row_bound 1])

lemma sharp_comm : 1 ≤ factor .comm M * ‖col 0 J‖ ^ 2 := by
  rw [comm_eq (h.square_pos 1).ne', diag]
  pay [h.sharp, product h.dual 1]

lemma comm_pos : 0 < factor .comm M := by pay [h.sharp_comm]

lemma cost (C) : (B ^ 2)⁻¹ ≤ factor C M ∧ factor C M ≤ B ^ 2 := by
  cases C
  · exact h.diagonal 0
  · exact ⟨by pay [h.sharp_comm, h.col_bound 0], comm_le.trans (h.diagonal 0).2⟩

end Bound

/-! ## Screen intensities -/

def intensity (C : Color) (p : TierBudgets) (S : Screen) (O : Axes)
    (x : R3) (F : Motion) (t : ℝ) := pick (S.gram p O F t x) C

variable {S : Screen} {h : ℝ} {x : R3}

section

variable (r : S.Regular h) (hx : x ∈ S.dom) (p : TierBudgets) (F : Motion) (O : Axes)
include r hx

lemma det_Y (t) : (S.Y p F t x).det ≠ 0 := by
  rw [Y, mat_det_smul, det_inverse]
  exact mul_ne_zero (by payfund []) (inv_ne_zero (r.det_ne F t hx))

lemma cont_var : Continuous (fun t => S.var p F t x) :=
  have y : Continuous (fun t => S.Y p F t x) :=
    ((r.joint_Y F p).continuousOn.comp_continuous
      (continuous_id.prodMk (continuous_const (y := x))) (fun _ => ⟨trivial, hx⟩) :)
  y.clm_comp ((transpCLM ℝ).continuous.comp y)

lemma cont_gram (i j) : Continuous (fun t => S.gram p O F t x i j) :=
  ((dotCLM ℝ) (aim O i)).continuous.comp
    ((cont_var r hx p F).clm_apply (continuous_const (y := aim O j)))

omit r hx in
lemma variance (t) (z) :
    dot z (S.var p F t x z) = ‖transp (S.Y p F t x) z‖ ^ 2 := by
  rw [var, mul_apply_eq_comp, ← dot_transp, dot_self]

lemma denom (i) (t) : S.gram p O F t x i i ≠ 0 := by
  rw [gram, variance]
  set M := transp (S.Y p F t x)
  have hd : M.det ≠ 0 := (det_transp _).trans_ne (det_Y r hx p F t)
  apply pow_ne_zero
  intro he
  apply one_ne_zero (α := ℝ)
  rw [← show ‖aim O i‖ = 1 by rw [aim, O.norm_map, norm_unitVec],
    ← show (1 : Mat 3 3) (aim O i) = aim O i from rfl, ← mat_inverse_mul hd, mul_apply_eq_comp,
    norm_eq_zero.mp he, map_zero, norm_zero]

lemma continuous (C : Color) : Continuous (intensity C p S O x F) := by
  have g := cont_gram r hx p F O
  cases C
  · exact g 0 0
  · exact (g 0 0).sub (((g 0 1).pow 2).div (g 1 1) (denom r hx p F O 1))

end

/-! ## Across a frame -/

variable {p : TierBudgets} {F : Motion} {t : ℝ} {q : Depth}

lemma spread (hh : 0 < h) (hq : q.Ordered) :
    Spread (p.V * h) q (S.R h q F t x).inverse (S.Y p F t x) := by
  refine ⟨hq, by payfund [hh], ?_⟩
  apply ContinuousLinearMap.ext; intro z
  rw [Y, inverse_D hh hq, lift, smul_apply, mul_apply_eq_comp, smul_apply, smul_smul, mul_inv]; rfl

lemma size_eq : size (p.V * h) q = bleach p h q := (mul_inv _ _).symm

lemma price (hq : q.Ordered) (i) :
    (p.V * h)⁻¹ * (q.scale i)⁻¹ = bleach p h q * (q.d / q.scale i) := by
  rw [bleach, mul_inv _ q.d, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hq.pos.ne']

lemma gram_eq (hh : 0 < h) (hq : q.Ordered) (i j) :
    S.gram p q.axes F t x i j =
      ((p.V * h)⁻¹ * (q.scale i)⁻¹) * (((p.V * h)⁻¹ * (q.scale j)⁻¹) *
      entry (S.R h q F t x).inverse i j) := by
  rw [gram, var, mul_apply_eq_comp, ← dot_transp, aim, aim,
    (spread hh hq).transp_axes, (spread hh hq).transp_axes,
    dot_smul_left, dot_smul_right]
  rfl

private lemma schur {b : ℝ} (hb : b ≠ 0) (a X Y Z : ℝ) :
    a * (a * X) - (a * (b * Y)) ^ 2 / (b * (b * Z)) = a ^ 2 * (X - Y ^ 2 / Z) := by
  rw [mul_pow, mul_pow, ← mul_assoc b b, ← sq, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hb),
    mul_sub, ← mul_assoc, ← sq]

/-- Both intensities are analytic factors on normalized frames, times bleach squared. -/
lemma intensity_eq (hh : 0 < h) (hq : q.Ordered) (C) :
    intensity C p S q.axes x F t =
      bleach p h q ^ 2 * factor C (S.R h q F t x).inverse := by
  cases C
  · rw [intensity, pick, gram_eq hh hq, ← mul_assoc, ← sq, Depth.scale_zero, ← size_eq]; rfl
  · rw [intensity, pick, gram_eq hh hq, gram_eq hh hq, gram_eq hh hq,
      schur (by payfund [hh, hq.pos_scale 1]), ← size_eq]; rfl

end VorticityPreparation.LayerGeneration.Purify.Readout

end

end OAI.MathematicalPhysics.NavierStokes
