module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tint
public import OAI.Probability.Langlands.Cov.HotOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mission geometry at a singular target

Restriction to a kernel gives the strict precision domination
needed to transfer. Choose heat time large and second-axis
destination precision small together, by a limit in triangular frames.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands Probability.Langlands

open _root_.Matrix Ink Filter
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma inv_pd_iff {P Q : Cov.Point ι} :
    (P⁻¹.val - Q⁻¹.val).PosDef ↔ (Q.val - P.val).PosDef := by
  obtain ⟨F,x,y,rfl,rfl⟩ := Cov.simultaneous_diag P Q
  simp only [Cov.inv_smul_point, Cov.inv_diag, Cov.smul_posDef_iff, Cov.diag_posDef,
    Pi.neg_apply, neg_lt_neg_iff]

lemma rect_prec (s r) :
    (rect s r : MainCov ι)⁻¹.val =
      fromBlocks (Real.exp s • 1) 0 0 (Real.exp r • 1) := by
  rw [rect_split, Cov.inv_prod, Cov.inv_scale, Cov.inv_scale,
    Cov.inv_one_point, Cov.Point.val_prod, Cov.val_scale, Cov.val_scale, Cov.Point.val_one]
  ring_nf

lemma pd_strip {P Q : Cov.Point ι} (A : Mat ι)
    (h : (Aᴴ * (P.val-Q.val) * A).PosDef) : (P.val-Q.val).PosDef := by
  have u : IsUnit Aᴴ := by
    have := h.isUnit
    rw [Matrix.isUnit_iff_isUnit_det] at *
    rw [det_mul, det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff] at this
    exact this.1.1.isUnit
  rw [← Cov.smul_posDef_iff u.unit, Cov.Point.val_smul, Cov.Point.val_smul,
    ← Matrix.sub_mul, ← Matrix.mul_sub, IsUnit.unit_spec, conjTranspose_conjTranspose]
  exact h

def Spectrum.graph (R : Spectrum ι) (z : R.Time) : Matrix (PairIx ι) ι ℂ :=
  fromRows 1 (-((Age.rt z)⁻¹ • R.U z.2))

/-- Source precision restricted to the graph with first component identity. -/
def Spectrum.net (R : Spectrum ι) (P : MainCov ι) (z : R.Time) : Mat ι :=
  (R.graph z)ᴴ * P⁻¹.val * R.graph z

namespace Flank

variable (R : Spectrum ι) (P : MainCov ι) (s : ℝ) (z : R.Time)

lemma row_eq : R.mainRow z = tint 1 (R.hue z) := by
  rw [Spectrum.mainRow, tint, Spectrum.hue, vol_neg, one_smul]
  rfl

lemma rank_row : (R.mainRow z).rank = Fintype.card ι := by
  rw [row_eq]
  exact rank_tint one_ne_zero _

def charge : Cov.Point ι :=
  (Cov.marginal P _ (rank_row R z))⁻¹

def shift (x : ℝ) : Mat (PairIx ι) :=
  fromBlocks 1 0 (-((Age.rt z)⁻¹ • R.U z.2)) (x • 1)

def gap (x : ℝ) : Mat (PairIx ι) :=
  P⁻¹.val - fromBlocks (Real.exp s • 1) 0 0 (x • 1)

def view (x : ℝ) :=
  (shift R z x)ᴴ * gap P s x * shift R z x + fromBlocks 0 0 0 (charge R P z).val

lemma smooth : Cg 0 (view R P s z) := by
  have a : Cg 0 (shift R z) :=
    block contDiffAt_const contDiffAt_const contDiffAt_const
      (contDiffAt_id.smul contDiffAt_const)
  have b : Cg 0 (gap P s) :=
    contDiffAt_const.sub (block contDiffAt_const contDiffAt_const contDiffAt_const
      (contDiffAt_id.smul contDiffAt_const))
  exact (mm (mm (ct a) b) a).add contDiffAt_const

lemma center :
    view R P s z 0 =
      fromBlocks (R.net P z - Real.exp s • 1) 0 0 (charge R P z).val := by
  have sh : shift R z 0 = fromCols (R.graph z) 0 := by
    rw [shift, zero_smul]
    ext (i|i) (j|j) <;> rfl
  rw [view, sh, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_mul_fromCols, fromBlocks_add]
  simp [gap, Spectrum.net, Spectrum.graph, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul]

lemma gain {x T : ℝ} (hx : T * x^2 = 1) (B : Mat ι) :
    (shift R z x)ᴴ * (T • ((R.mainRow z)ᴴ * B * R.mainRow z)) * shift R z x =
      fromBlocks 0 0 0 B := by
  have e : R.mainRow z * shift R z x = fromCols 0 (x • 1) := by
    simp [Spectrum.mainRow,shift,fromCols_mul_fromBlocks]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ _ (R.mainRow z),
    Matrix.mul_assoc _ (R.mainRow z), ← Matrix.mul_assoc _ _ B, ← conjTranspose_mul, e,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    fromBlocks_smul]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, conjTranspose_smul,
    conjTranspose_one, star_trivial, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul]
  rw [smul_smul x, ← sq, smul_smul, hx, one_smul]

lemma taken {x t : ℝ} (hx : 0 < x) (ht : (Real.exp (2*t) - 1)*x^2 = 1) :
    view R P s z x =
      (shift R z x)ᴴ *
        ((Cov.hot P (R.mainRow z) t)⁻¹.val - (rect s (Real.log x))⁻¹.val)
        * shift R z x := by
  rw [rect_prec, Real.exp_log hx, Cov.Point.val_inv,
    Cov.hot_formula _ _ (rank_row R z), add_sub_right_comm, Matrix.mul_add, Matrix.add_mul,
    gain R z ht]
  rfl

lemma room (h : (R.net P z - Real.exp s • 1).PosDef) :
    ∃ t, 0 ≤ t ∧ ∃ r, (1 - (R.heated P s r t z).val).PosDef := by
  have hc : (view R P s z 0).PosDef := by
    rw [center]
    exact (Cov.Point.prod ⟨_,h⟩ (charge R P z)).posDef
  obtain ⟨x,H,hx⟩ := ((eventually_posDef (smooth R P s z).continuousAt hc).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  change 0 < x at hx
  let t := Real.log ((x^2)⁻¹+1) / 2
  have ht : (Real.exp (2*t) - 1)*x^2 = 1 := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by positivity),
      add_sub_cancel_right, inv_mul_cancel₀ (by positivity)]
  refine ⟨t, div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) zero_le_two,
    Real.log x, ?_⟩
  rw [← Cov.Point.val_one, Spectrum.heated, ← Cov.smul_posDef_iff (window (ι := ι) s _),
    smul_inv_smul, ← inv_pd_iff]
  apply pd_strip (shift R z x)
  rw [taken R P s z hx ht] at H
  apply H
  have e (p : MainCov ι) : p.valᴴ = p.val := p.posDef.1
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_sub, e, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma pane (L s r : ℝ) :
    window (ι := ι) (2*L+s) (2*L+r) = Cov.scaling (-L) * window s r := by
  apply Units.ext
  rw [window, window, Units.val_mul, Cov.coe_scaling, Matrix.smul_mul, Matrix.one_mul,
    Cov.Frame.coe_prod, Cov.Frame.coe_prod, fromBlocks_smul, smul_zero]
  simp only [Cov.coe_scaling, smul_smul, ← Real.exp_add]
  ring_nf

lemma scale (L s r t : ℝ) :
    R.heated (Cov.scale (-L) P) (2*L+s) (2*L+r) t z = R.heated P s r t z := by
  rw [Spectrum.heated, pane, Cov.hot_scale, ← Cov.scaling_smul, _root_.mul_inv_rev,
    ← smul_smul,
    inv_smul_smul]
  rfl

def chart (r t : ℝ) (y : ℝ × Hue ι) :=
  (window (ι := ι) y.1 r)⁻¹ • Cov.hot P (tint 1 y.2) t

lemma chart_hue (r t) :
    chart P r t (s,R.hue z) = R.heated P s r t z := by
  rw [Spectrum.heated,row_eq,chart]

lemma smooth_chart (r t) (x : ℝ × Hue ι) :
    InkAt x (chart P r t) := by
  let T (y : ℝ × Hue ι) := tint 1 y.2
  have cT : Cg x T := tint_smooth contDiffAt_const contDiffAt_id.snd
  let Y y := Cov.hot P (T y) t
  have cy : InkAt x (fun y => (Y y)⁻¹) := by
    have j : Cg x (fun y => (T y * P.val * (T y)ᴴ)⁻¹) :=
      Ink.inv (mm (mm cT contDiffAt_const) (ct cT))
        (Cov.marginal P _ (rank_tint one_ne_zero _)).isUnit
    unfold InkAt
    simp only [Y, T, Cov.Point.val_inv, Cov.hot_formula _ _ (rank_tint one_ne_zero _)]
    have h : Cg x (fun _ => Real.exp (2*t) - 1) := contDiffAt_const
    exact contDiffAt_const.add (h.smul (mm (mm (ct cT) j) cT))
  have c : InkAt x Y := by
    have d : InkAt x (fun y => ((Y y)⁻¹)⁻¹) := Ink.inv cy (Cov.Point.isUnit _)
    simpa only [inv_inv] using d
  have w : Cg x (fun y => ((window (ι := ι) y.1 r)⁻¹ : Cov.Frame _) |>.val) := by
    simp only [window, Cov.Frame.inv_prod, Cov.Frame.coe_prod, Cov.inv_scaling,
      Cov.coe_scaling]
    exact block (((contDiffAt_id.fst.neg.div_const _).neg.exp).smul contDiffAt_const)
      contDiffAt_const contDiffAt_const contDiffAt_const
  exact mm (mm w c) (ct w)

end Flank

end OAI.NumberTheory.Langlands.BlochKato.SR
