module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Rigging
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JetBounds.Special
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.ResonantWave.Profile

open Set Filter VortexLayer
open scoped ContDiff FastVector Real Topology

open Real Resonance

/-! ## Uncut wave -/

abbrev α : ℝ := 1.25
abbrev β : ℝ := 0.75

def E (t : ℝ) := exp (α * t) * smoothTransition (2 + -t)
def residue (t : ℝ) := α ^ 2 * E t - deriv (deriv E) t

lemma E_smooth : ContDiff ℝ ∞ E :=
  (contDiff_const.mul contDiff_id).exp.mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id.neg))

lemma slope_smooth : ContDiff ℝ ∞ (deriv E) := (contDiff_infty_iff_deriv.mp E_smooth).2

lemma residue_smooth : ContDiff ℝ ∞ residue :=
  (contDiff_const.mul E_smooth).sub (contDiff_infty_iff_deriv.mp slope_smooth).2

variable {t : ℝ}

lemma E_left (ht : t < 1) : E t = exp (α * t) := by
  rw [E, smoothTransition.one_of_one_le (by linarith), mul_one]

lemma E_right (ht : 2 < t) : E =ᶠ[𝓝 t] (fun _ => 0) := by
  filter_upwards [lt_mem_nhds ht] with s hs using
    show E s = 0 by rw [E, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma slope_left (ht : t < 1) : deriv E t = α * E t := by
  have h : E =ᶠ[𝓝 t] (fun s => exp (α * s)) :=
    (gt_mem_nhds ht).mono fun _ hs => E_left hs
  rw [h.deriv_eq, E_left ht, mul_comm]
  simpa using ((hasDerivAt_id' t).const_mul α).exp.deriv

lemma residue_zero (ht : t ∉ Icc 1 2) : residue t = 0 := by
  rcases lt_or_ge t 1 with h | h
  · have eqn : deriv E =ᶠ[𝓝 t] (fun s => α * E s) :=
      (gt_mem_nhds h).mono fun _ hs => slope_left hs
    rw [residue, eqn.deriv_eq, deriv_const_mul_field, slope_left h]
    ring
  · have h0 := E_right (lt_of_not_ge fun h' => ht ⟨h, h'⟩)
    rw [residue, h0.self_of_nhds, h0.deriv.deriv_eq]
    simp

def X (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma X_le (i) : ‖X i‖ ≤ 1 :=
  norm_euc_proj_le i

def θ := X 2 - β • X 1
def tone (b q : ℝ → ℝ) (x : R3) := b (x 0) * q (θ x)

variable {b q : ℝ → ℝ}

lemma tone_smooth (hb : ContDiff ℝ ∞ b) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (tone b q) :=
  (hb.comp (X 0).contDiff).mul (hq.comp θ.contDiff)

lemma tone_pd (hb : ContDiff ℝ ∞ b) (hq : ContDiff ℝ ∞ q) (x : R3) :
    partialDeriv 0 (tone b q) x = deriv b (x 0) * q (θ x) ∧
    partialDeriv 1 (tone b q) x = b (x 0) * (deriv q (θ x) * -β) ∧
    partialDeriv 2 (tone b q) x = b (x 0) * deriv q (θ x) := by
  have calc_pd (i) :
      partialDeriv i (tone b q) x =
        deriv b (x 0) * unitVec i 0 * q (θ x) +
        b (x 0) * (deriv q (θ x) * (unitVec i 2 - β * unitVec i 1)) := by
    have aux {q : ℝ → ℝ} (L : R3 →L[ℝ] ℝ) (h : ContDiff ℝ ∞ q) :
        partialDeriv i (q ∘ L) x = deriv q (L x) * L (unitVec i) := by
      rw [Function.comp_def, partialDeriv_comp _ (h.differentiable (by simp) _) L.differentiableAt,
        partialDeriv_linear, fderiv_eq_deriv_mul]
    refine (partialDeriv_mul i ((hb.comp (X 0).contDiff).differentiable (by simp) x)
      ((hq.comp θ.contDiff).differentiable (by simp) x)).trans ?_
    rw [aux _ hb, aux _ hq]
    rfl
  simp [calc_pd]

def a (x : R3) : R3 :=
  ((-β) • tone E cos x) • unitVec 0 + (-tone (deriv E) sin x) • unitVec 1

lemma a_smooth : ContDiff ℝ ∞ a :=
  ((contDiff_const.fun_smul (tone_smooth E_smooth contDiff_cos)).fun_smul contDiff_const).add
    ((tone_smooth slope_smooth contDiff_sin).neg.fun_smul contDiff_const)

lemma curl_a (x : R3) :
    curl a x = grad (tone E cos) x + tone residue sin x • ez := by
  have A0 : (fun x => a x 0) = fun x => (-β) • tone E cos x := by ext; simp [a]
  have A1 : (fun x => a x 1) = fun x => -tone (deriv E) sin x := by ext; simp [a]
  have A2 : (fun x => a x 2) = fun _ => 0 := by ext; simp [a]
  simp only [curl, ← partialDeriv_val _ (a_smooth.differentiable (by simp) x), A0, A1, A2,
    partialDeriv_const_smul, partialDeriv_neg, partialDeriv_const]
  ext i
  fin_cases i <;> simp [grad_apply, ez,
    tone_pd E_smooth contDiff_cos, tone_pd slope_smooth contDiff_sin]
  all_goals first | unfold tone residue; ring | ring

/-! ## Cutoff and the final profile fields -/

variable (d : Rigging)

def mask (x : R3) := cutBall 0 1 (N d) (hor x)

/-- Spectator source. Always in the strip x∈[1,2] (see source). -/
public def f (x : R3) : ℝ := mask d x * tone residue sin x

/-- Longitudinal primitive of f, same localization. -/
public def g (x : R3) : ℝ := mask d x * -tone residue cos x

/-- Potential for comparing W to f. -/
public def φ (x : R3) : ℝ := mask d x * tone E cos x

/-- Quasimode velocity; solenoidal, approximates gradient plus spectator source. -/
public def W : R3 → R3 := curl fun x => mask d x • a x

lemma smooth_mask : ContDiff ℝ ∞ (mask d) := contDiff_cutBall.comp hor.contDiff

public lemma smooth_f : ContDiff ℝ ∞ (f d) :=
  (smooth_mask d).mul (tone_smooth residue_smooth contDiff_sin)

public lemma smooth_g : ContDiff ℝ ∞ (g d) :=
  (smooth_mask d).mul (tone_smooth residue_smooth contDiff_cos).neg

public lemma smooth_φ : ContDiff ℝ ∞ (φ d) :=
  (smooth_mask d).mul (tone_smooth E_smooth contDiff_cos)

public lemma smooth_W : ContDiff ℝ ∞ (W d) :=
  contDiff_curl ((smooth_mask d).fun_smul a_smooth) (by simp)

public lemma div_W (x) : coordDivergence (W d) x = 0 :=
  coordDivergence_curl ((((smooth_mask d).fun_smul a_smooth).of_le (by decide)).contDiffAt)

lemma defect_eq (x : R3) :
    W d x - (grad (φ d) x + f d x • ez) =
    cross (grad (mask d) x) (a x) - tone E cos x • grad (mask d) x := by
  have hm := (smooth_mask d).differentiable (by simp) x
  unfold φ
  rw [W, curl_smul hm (a_smooth.differentiable (by simp) x), curl_a,
    grad_mul hm ((tone_smooth E_smooth contDiff_cos).differentiable (by simp) x),
    smul_add, f, mul_smul]
  abel

public lemma g_pd (x : R3) : partialDeriv 2 (g d) x = f d x := by
  have hm : partialDeriv 2 (mask d) x = 0 := by
    unfold mask
    rw [partialDeriv_comp _ (contDiff_cutBall.differentiable (by simp) _) hor.differentiableAt,
      partialDeriv_linear, show hor (unitVec 2) = 0 from hor_ez, map_zero]
  unfold g
  rw [partialDeriv_mul _ ((smooth_mask d).differentiable (by simp) x)
    ((tone_smooth residue_smooth contDiff_cos).neg.differentiable (by simp) x),
    hm, partialDeriv_neg, (tone_pd residue_smooth contDiff_cos x).2.2]
  simp [f, tone]

public lemma periods (x : R3) :
    f d (x + (2 * π) • ez) = f d x ∧
    g d (x + (2 * π) • ez) = g d x ∧
    φ d (x + (2 * π) • ez) = φ d x ∧
    W d (x + (2 * π) • ez) = W d x := by
  have b : ez 0 = 0 := by simp [ez]
  have e : θ ez = 1 := by simp [θ, X, ez]
  have hw : W d (x + (2 * π) • ez) = W d x := by
    unfold W
    rw [← curl_op.comp_add_right]
    simp [a, tone, mask, b, e]
  simp [hw, f, g, φ, tone, mask, b, e]

lemma mask_zero {x} (hx : N d < ‖hor x‖) : mask d x = 0 :=
  cutBall_zero zero_le_one (by payfund []) (by simpa using hx.le)

public lemma outer {x} (hx : N d < ‖hor x‖) : φ d x = 0 ∧ W d x = 0 := by
  have h : mask d =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hor.continuous.norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact mask_zero d hy
  refine ⟨by rw [φ, h.self_of_nhds, zero_mul], ?_⟩
  have ha : (fun y => mask d y • a y) =ᶠ[𝓝 x] 0 :=
    h.mono fun y hy => by simp [hy]
  rw [W, curl_op.congr ha, curl_op.zero]
  rfl

public lemma source {x} (h : f d x ≠ 0 ∨ g d x ≠ 0) :
    x 0 ∈ Icc 1 2 ∧ |x 1| ≤ N d := by
  constructor
  · by_contra hx
    simp [f, g, tone, residue_zero hx] at h
  · apply (PiLp.norm_apply_le (hor x) 1).trans
    by_contra! hx
    simp [f, g, mask_zero d hx] at h

/-! ## Core ellipse -/

lemma core {x} (hx : ‖hor x‖ < 1) :
    W d x 0 = tone (deriv E) cos x ∧ W d x 1 = β • tone E sin x := by
  have ha : (fun y => mask d y • a y) =ᶠ[𝓝 x] a := by
    filter_upwards [hor.continuous.norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    have : mask d y = 1 := cutBall_one (by payfund []) (by simpa using le_of_lt hy)
    rw [this, one_smul]
  rw [W, curl_op.congr ha, curl_a]
  simp [ez, grad_apply, tone_pd E_smooth contDiff_cos]
  unfold tone
  constructor <;> ring

/-- The exact core transverse profile sweeps positive area. -/
public lemma ellipse {x : R3} (hx : |x 0| ≤ 0.01) (hy : |x 1| ≤ 0.01) :
    0.5 ≤ W d x 0 * partialDeriv 2 (W d) x 1 - W d x 1 * partialDeriv 2 (W d) x 0 := by
  have hh : ‖hor x‖ < 1 := by
    apply lt_of_le_of_lt (norm_le_sum_coord _)
    rw [Fin.sum_univ_two]; exact (add_le_add hx hy).trans_lt (by norm_num)
  have ev := hor.continuous.norm.continuousAt.eventually (gt_mem_nhds hh)
  have hh₀ : (fun y => W d y 0) =ᶠ[𝓝 x] tone (deriv E) cos :=
    ev.mono fun _ h => (core d h).1
  have hh₁ : (fun y => W d y 1) =ᶠ[𝓝 x] (fun y => β • tone E sin y) :=
    ev.mono fun _ h => (core d h).2
  have hx0 := abs_le.mp hx
  have hx1 : x 0 < 1 := hx0.2.trans_lt (by norm_num)
  calc
    0.5 ≤ α * β * E (x 0) ^ 2 := by
      rw [E_left hx1, ← exp_nat_mul]
      calc
        0.5 ≤ α * β * (↑(2 : ℕ) * (α * (-0.01)) + 1) := by norm_num [α, β]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((add_one_le_exp _).trans (exp_le_exp.mpr (by unfold α; gcongr; exact hx0.1)))
          (by unfold α β; positivity)
    _ = _ := by
      simp only [← partialDeriv_val _ ((smooth_W d).differentiable (by simp) x),
        partialDeriv_eq_of_eventuallyEq hh₀, partialDeriv_eq_of_eventuallyEq hh₁,
          partialDeriv_const_smul, tone_pd slope_smooth contDiff_cos,
        tone_pd E_smooth contDiff_sin]
      rw [(core d hh).1, (core d hh).2]
      simp [tone, slope_left hx1]
      linear_combination (-α * β * E (x 0) ^ 2) * sin_sq_add_cos_sq (θ x)

/-! ## Bounds -/

lemma E_jet (u : ℝ) : JetBoundAt 5 2 1 E u (d.p.tierBudget 0) := by
  rcases le_or_gt u 2 with hu | hu
  · let L := α • ContinuousLinearMap.id ℝ ℝ
    have he : JetBoundAt 5 2 1 (fun s => exp (α * s)) u (3 ^ 4) :=
      (jetAt_exp L.contDiff.contDiffAt).weaken (calc
        _ ≤ exp ((4 : ℕ) * 1) := Real.exp_le_exp.mpr (by
          refine le_trans (add_le_add (jetSeminorm_clm L)
            (mul_le_mul_of_nonneg_left hu (by norm_num [α]))) ?_
          norm_num [L, α, norm_smul])
        _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _)
    let H := -ContinuousLinearMap.id ℝ ℝ
    have hc := ((jetAt_smoothTransition (k := 5) (2 + H u)).scale
      (show (1 : ℝ) ≤ 2048 by norm_num)).pull H (r := 1) (by simp [H])
    exact (he.mul hc).weaken (by payfund [])
  · exact (JetBoundAt.zero.congr (E_right hu)).weaken (by payfund [])

lemma slope_jet (u : ℝ) : JetBoundAt 4 2 1 (deriv E) u (d.p.tierBudget 1) :=
  ((E_jet d u).dir zero_lt_one (1 : ℝ)).weaken (by norm_num; payfund [])

lemma residue_jet (u : ℝ) : JetBoundAt 3 2 1 residue u (d.p.tierBudget 2) :=
  (((JetBoundAt.const (α ^ 2)).mul ((E_jet d u).order (by decide))).sub
    ((slope_jet d u).dir zero_lt_one (1 : ℝ))).weaken (by norm_num [α]; payfund [])

lemma tone_jet {x : R3} {A} (hb : JetBoundAt 3 2 1 b (X 0 x) A)
    (ha : A ≤ d.p.tierBudget 2) (hq : JetBoundAt 3 2 1 q (θ x) 3) :
    JetBoundAt 3 2 1 (tone b q) x (d.p.tierBudget 3) := by
  have hθ : ‖θ‖ * 1 ≤ 2 * 1 := by
    rw [mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have ht := add_le_add (X_le 2) (mul_le_mul_of_nonneg_left (X_le 1) (norm_nonneg β))
    exact ht.trans (by norm_num [β])
  exact ((hb.precomp (X 0) (r := 1) (by simpa using X_le 0)).mul
    ((hq.scale (by norm_num)).precomp θ hθ)).weaken (by payfund [ha])

variable (x : R3)

lemma potential_jet : JetBoundAt 3 2 1 (tone E cos) x (d.p.tierBudget 3) :=
  tone_jet d ((E_jet d _).order (by decide)) (by payfund []) jetAt_cos

lemma a_jet : JetBoundAt 3 2 1 a x (d.p.tierBudget 4) :=
  ((((potential_jet d x).const_smul (-β)).smul (JetBoundAt.const _)).add
    ((tone_jet d ((slope_jet d _).order (by decide)) (by payfund []) jetAt_sin).neg.smul
      (JetBoundAt.const _))).weaken (by norm_num [β]; payfund [])

lemma slow_mask : JetBoundAt 3 2 (d.p.tierBudget 8800) (mask d) x 36 := by
  have h : d.p.tierBudget 8800 * 8192 + 1 ≤ N d := by payfund []
  apply JetBoundAt.precomp hor (jetAt_cutBall zero_le_one (by payfund []))
  apply (mul_le_mul_of_nonneg_right norm_hor_le_one (by payfund [])).trans
  rw [one_mul]; exact (le_div_iff₀ (by norm_num)).mpr (le_sub_iff_add_le.mpr h)

lemma mask_jet : JetBoundAt 3 2 1 (mask d) x 36 := (slow_mask d x).shrink (by payfund [])

public lemma f_size : ‖f d x‖ ≤ d.p.tierBudget 100 :=
  (((mask_jet d x).mul (tone_jet d (residue_jet d _) le_rfl jetAt_sin)).norm_le).trans
    (by payfund [])

public lemma g_size : ‖g d x‖ ≤ d.p.tierBudget 100 :=
  (((mask_jet d x).mul (tone_jet d (residue_jet d _) le_rfl jetAt_cos).neg).norm_le).trans
    (by payfund [])

public lemma W_jet : JetBoundAt 2 2 1 (W d) x (d.p.tierBudget 100) :=
  (((mask_jet d x).smul (a_jet d x)).curl zero_lt_one).weaken (by norm_num [pdCost]; payfund [])

/-- Tiny defect in units of profile scale (one). -/
public lemma defect_jet :
    JetBoundAt 2 2 1 (fun y => W d y - (grad (φ d) y + f d y • ez)) x (d.p.tierBudget 8500)⁻¹ := by
  simp_rw [defect_eq]
  have hm := ((slow_mask d x).grad (k := 2) (by payfund [])).shrink
    (show 1 ≤ _ by payfund [])
  exact ((hm.cross ((a_jet d x).order (by decide))).sub
    (((potential_jet d x).order (by decide)).smul hm)).weaken (by norm_num [pdCost]; payfund [])

end VorticityPreparation.LayerGeneration.ResonantWave.Profile

end

end OAI.MathematicalPhysics.NavierStokes
