module

public import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.Equation
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.VectorCalculus.Energy
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Fourier.WeightedSobolev.FourierCoefficients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ClassicalBreakdown

open Filter _root_.MeasureTheory Metric Set Function
open scoped Topology ContDiff FastVector

abbrev Field := R3 → R3
abbrev B (r : ℝ) := closedBall (0 : R3) r

/-! ## Integral estimates -/

def vol := volume.real (ball (0 : R3) 1)

lemma vol_eq {r : ℝ} (hr : 0 ≤ r) : volume.real (B r) = r ^ 3 * vol := by
  rw [Measure.addHaar_real_closedBall _ _ hr, show Module.finrank ℝ R3 = 3 from by simp]
  rfl

section

variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f : R3 → F} {g : R3 → G} {μ : Measure R3}

def l2 (f : R3 → F) (μ : Measure R3 := volume) :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)

lemma l2_nonneg : 0 ≤ l2 f μ := Real.sqrt_nonneg _

lemma l2_sq : l2 f μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := Real.sq_sqrt (by positivity)

lemma square_int (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma mem_compact {S : Set R3} (hf : Continuous f) (hS : IsCompact S) :
    MemLp f 2 (volume.restrict S) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).continuousOn.integrableOn_compact hS)

lemma l2_lp (hf : MemLp f 2 μ) : l2 f μ = lpNorm f 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable]
  simp [l2, Real.sqrt_eq_rpow]

lemma l2_sub {b : R3 → F} (hf : MemLp f 2 μ) (hb : MemLp b 2 μ) :
    l2 (f - b) μ ≤ l2 f μ + l2 b μ := by
  rw [l2_lp hf, l2_lp hb, l2_lp (hf.sub hb)]
  exact lpNorm_sub_le hf (by norm_num)

lemma l2_add {b : R3 → F} (hf : MemLp f 2 μ) (hb : MemLp b 2 μ) :
    l2 (f + b) μ ≤ l2 f μ + l2 b μ := by
  rw [l2_lp hf, l2_lp hb, l2_lp (hf.add hb)]
  exact lpNorm_add_le hf (by norm_num)

lemma l2_restrict (hf : MemLp f 2 μ) {S : Set R3} : l2 f (μ.restrict S) ≤ l2 f μ :=
  Real.sqrt_le_sqrt (setIntegral_le_integral (square_int hf) (.of_forall fun _ => sq_nonneg _))

lemma l2_le {b : ℝ} (hb : 0 ≤ b) (hg : MemLp g 2 μ) (h : ∀ x, ‖f x‖ ≤ b * ‖g x‖) :
    l2 f μ ≤ b * l2 g μ := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hb l2_nonneg, ?_⟩
  rw [mul_pow, l2_sq, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((square_int hg).const_mul _)
    (.of_forall fun x => by dsimp; rw [← mul_pow]; gcongr; exact h x)

/-- One near contribution and one error integral. -/
lemma cauchy_plus {S : Set R3} (hS : MeasurableSet S)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 (μ.restrict S)) {a d : R3 → ℝ}
    (hd : Integrable d μ)
    (h : ∀ x, ‖a x‖ ≤ S.indicator (fun x => ‖f x‖ * ‖g x‖) x + d x) :
    |∫ x, a x ∂μ| ≤ l2 f μ * l2 g (μ.restrict S) + ∫ x, d x ∂μ := by
  have hf' : MemLp f 2 (μ.restrict S) := hf.restrict S
  have i := (integrable_indicator_iff hS).mpr (hf'.norm.integrable_mul hg.norm)
  apply (norm_integral_le_of_norm_le (i.add hd) (.of_forall h)).trans
  rw [integral_add' i hd, integral_indicator hS]
  exact add_le_add ((integral_mul_le_sqrt_mul_sqrt hf'.norm hg.norm).trans
    (mul_le_mul_of_nonneg_right (l2_restrict hf) l2_nonneg)) le_rfl

lemma cauchy {a : R3 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ x, ‖a x‖ ≤ ‖f x‖ * ‖g x‖) :
    |∫ x, a x ∂μ| ≤ l2 f μ * l2 g μ :=
  (norm_integral_le_of_norm_le (hf.norm.integrable_mul hg.norm) (.of_forall h)).trans
    (integral_mul_le_sqrt_mul_sqrt hf.norm hg.norm)

end

section

variable {I : Set ℝ} {S : Set R3}

lemma compact_cont {f : ℝ → R3 → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn (uncurry f) (I ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x in S, f t x) I :=
  continuousOn_compact_integral (g := fun x t => f t x) hS
    (hf.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ h => ⟨h.2, trivial⟩)

/-- Parametric integral of smooth fields supported in a fixed compact set. -/
lemma compact_hasDeriv {f : ℝ → R3 → ℝ} {f' : R3 → ℝ} (hI : IsOpen I)
    {t} (ht : t ∈ I) (hf : ContDiffOn ℝ ∞ (uncurry f) (I ×ˢ univ))
    (hS : IsCompact S) (hc : ∀ t x, x ∉ S → f t x = 0)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (f' x) t) :
    HasDerivAt (fun t => ∫ x, f t x) (∫ x, f' x) t := by
  simp_rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (hc _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := f') (s := S) (by
    intro x hx
    exact (hd x).unique (by simp_rw [hc _ x hx]; exact hasDerivAt_const _ _))]
  have joint : JointC ∞ S (fun x t => f t x) t := by
    intro x _
    have hx := hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (t, x) ∈ _ from ⟨ht, trivial⟩))
    exact hx.comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (joint.of_le (by simp)).integral_hasDerivAt volume hS fun x _ => hd x

end

/-- Squared `L⁴` norm on the closed ball of radius `r`. -/
def fourth (r : ℝ) (u : Field) :=
  l2 (fun x => ‖u x‖ ^ 2) (volume.restrict (B r))

lemma fourth_nonneg {r} {u} : 0 ≤ fourth r u := l2_nonneg

lemma fourth_eq (r) (u) : fourth r u = Real.sqrt (∫ x in B r, ‖u x‖ ^ 4) := by
  simp [fourth, l2, ← pow_mul]

lemma fourth_cont {I : Set ℝ} {f : ℝ → Field} (r : ℝ)
    (hf : ContinuousOn (uncurry f) (I ×ˢ univ)) :
    ContinuousOn (fun t => fourth r (f t)) I := by
  simp_rw [fourth_eq]
  refine (compact_cont (isCompact_closedBall ..) ?_).sqrt
  exact hf.norm.pow 4

/-! ## Test the equation -/

open Energy (pair)

def nonlinear (v φ : Field) := Energy.pair (advect v φ) v
def pressurePair (p g : R3 → ℝ) := ∫ x, g x * p x

namespace SolvesClassically

open Energy

variable {ν : ℝ} {a : R3 → R3} {I : Set ℝ}
  {u : ℝ → R3 → R3} {p : ℝ → R3 → ℝ} {E : ℝ} (hu : SolvesClassically ν a I u p E) {t : ℝ}

include hu

lemma slice (ht : t ∈ I) : ContDiff ℝ ∞ (u t) :=
  hu.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨ht, trivial⟩

lemma slice_p (ht : t ∈ I) : ContDiff ℝ ∞ (p t) :=
  hu.smooth_p.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨ht, trivial⟩

lemma pair_rhs (hI : IsOpen I) (ht : t ∈ I)
    {φ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    HasDerivAt (fun s => pair φ (u s))
      (pair φ (ν • coordLaplacian (u t) - advect (u t) (u t) - grad (p t))) t := by
  refine compact_hasDeriv hI ht ?_ hc (fun _ x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]) fun x => ?_
  · exact (((dotCLM ℝ).contDiff.comp (hφ.comp contDiff_snd)).contDiffOn).clm_apply hu.smooth
  · exact (dotCLM ℝ (φ x)).hasFDerivAt.comp_hasDerivAt t (hu.equation t ht x)

lemma mem (ht : t ∈ I) : MemLp (u t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (hu.slice ht).continuous.aestronglyMeasurable).mpr
    (hu.square_integrable t ht)

lemma mass_le (ht : t ∈ I) : l2 (u t) ≤ Real.sqrt E := Real.sqrt_le_sqrt (hu.energy t ht)

lemma grad_zero (ht : t ∈ I) {g} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pair (grad g) (u t) = 0 :=
  pair_grad_zero hc hg (hu.slice ht) (hu.solenoidal t ht)

lemma momentum (hI : IsOpen I) (ht : t ∈ I) {φ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasDerivAt (fun s => pair φ (u s))
      (ν * pair (coordLaplacian φ) (u t) + nonlinear (u t) φ +
        pressurePair (p t) (coordDivergence φ)) t := by
  have su := hu.slice ht
  have sp := hu.slice_p ht
  have l : Continuous (ν • coordLaplacian (u t)) :=
    (contDiff_coordLaplacian su (m := ∞) (by decide)).continuous.const_smul ν
  have a := (contDiff_advect su su (by simp)).continuous
  have g := (contDiff_grad sp (k := ∞) (by simp)).continuous
  have h := hu.pair_rhs hI ht hc hφ
  rw [pair_sub hc hφ.continuous (l.sub a) g, pair_sub hc hφ.continuous l a,
    pair_grad hc hφ (sp.of_le (by simp)), pair_smul, pair_coordLaplacian hc hφ su,
    pair_advect hc hφ su su (hu.solenoidal t ht), sub_neg_eq_add, sub_neg_eq_add] at h
  exact h

end SolvesClassically

namespace Pressure

variable {r d L : ℝ} {g : R3 → ℝ} {φ : Field}

/-! ## Low frequencies

The smooth remainder `newtonErrorOp L` in Newton inversion is essentially
at low frequency for large L. Applied to our test functions it tends to zero strongly.
-/

section Error

variable {F : Type} [NormedAddCommGroup F]
  {f : R3 → F}

theorem compact (hs : tsupport f ⊆ closedBall 0 r) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs

variable [NormedSpace ℝ F] [KernelTheory]

theorem newton_support (hs : tsupport f ⊆ closedBall 0 r)
    (hL : 0 < L) (h : 2 * r ≤ L) :
    tsupport (newtonianPotential L f) ⊆ closedBall 0 L := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x
  contrapose!
  intro hx
  rw [Function.notMem_support]
  apply newtonianPotential_vanish hL
  intro y hy
  refine image_eq_zero_of_notMem_tsupport (fun h' => ?_)
  have hy' := hs h'
  rw [mem_closedBall, dist_comm] at hy
  rw [mem_closedBall] at hx hy'
  linarith only [dist_triangle x y 0, hx, hy, hy', hL, h]

variable [CompleteSpace F]

theorem error_as_lap (hf : ContDiff ℝ ∞ f) (hL : 0 < L) :
    newtonErrorOp L f = f + coordLaplacian (newtonianPotential L f) := by
  rw [coordLaplacian_newtonianPotential (hf.of_le (by simp)) (.inl hL), add_neg_cancel_left]

theorem error_support (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r)
    (hL : 0 < L) (h : 2 * r ≤ L) :
    tsupport (newtonErrorOp L f) ⊆ closedBall 0 L := by
  rw [error_as_lap hf hL]
  exact (tsupport_add ..).trans <| union_subset
    (hs.trans (closedBall_subset_closedBall (by linarith)))
    (tsupport_coordLaplacian_subset.trans (newton_support hs hL h))

theorem error_lap (hf : ContDiff ℝ ∞ f) (hL : 0 < L) :
    coordLaplacian (newtonErrorOp L f) = newtonErrorOp L (coordLaplacian f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast)
  have hf' : ContDiff ℝ ∞ (coordLaplacian f) := contDiff_coordLaplacian hf (by norm_cast)
  have he : newtonErrorOp L f = f + newtonianPotential L (coordLaplacian f) := by
    rw [newtonianPotential_coordLaplacian hf2 (.inl hL), add_neg_cancel_left]
  rw [he, error_as_lap hf' hL]
  have hn : ContDiff ℝ 2 (newtonianPotential L (coordLaplacian f)) :=
    (contDiff_newtonianPotential hf' (.inl hL)).of_le (by norm_cast)
  exact funext fun _ => coordLaplacian_add hf2.contDiffAt hn.contDiffAt

theorem error_l2 (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    Tendsto (fun L => l2 (newtonErrorOp L f)) atTop (𝓝 0) := by
  unfold l2
  rw [← Real.sqrt_zero]
  apply Tendsto.sqrt
  let A := ∫ x, ‖f x‖
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun x => sq_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 3) (by decide))
      (a := (newtonC * A) ^ 2 * vol))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * r)] with L hL h
  let B := newtonC / L ^ 3 * A
  have hb x : ‖newtonErrorOp L f x‖ ≤ B := by
    dsimp only [B, A]
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((hf.continuous.integrable_of_hasCompactSupport (compact hs)).norm.const_mul _)
      (.of_forall fun y => ?_)
    rw [norm_smul]
    gcongr
    exact (newtonEst.newtonError hL 0 _ trivial).norm_le
  calc
    _ = ∫ x in closedBall 0 L, ‖newtonErrorOp L f x‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have : x ∉ tsupport (newtonErrorOp L f) := fun h' => hx (error_support hf hs hL h h')
        simp [image_eq_zero_of_notMem_tsupport this]).symm
    _ ≤ B ^ 2 * volume.real (closedBall (0 : R3) L) := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const
        (isCompact_closedBall ..).measure_lt_top fun x _ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _
    _ = _ := by
      rw [vol_eq hL.le]
      dsimp only [B]
      field_simp

omit [CompleteSpace F] in
theorem error_deriv (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ L, 0 < L → ∀ x, ‖fderiv ℝ (newtonErrorOp L f) x‖ ≤ a L := by
  obtain ⟨C, hc⟩ := hc.exists_bound_of_continuous hf
  refine ⟨fun L => newtonC * C / (L / newtonC),
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_div_const newtonC_pos),
    fun L hL x => (newtonErrorOp_jetNorm hf hL x 1 (fun y _ => hc y)).fderiv_le
      (div_pos hL newtonC_pos) le_rfl⟩

omit [CompleteSpace F] in
theorem smooth_newton (hf : ContDiff ℝ ∞ f) (hL : 0 < L) :
    ContDiff ℝ ∞ (newtonianPotential L f) := contDiff_newtonianPotential hf (.inl hL)

theorem error_div (hf : ContDiff ℝ ∞ φ) (hL : 0 < L) (x) :
    coordDivergence (newtonErrorOp L φ) x = coordDivergence φ x +
      coordLaplacian (newtonianPotential L (coordDivergence φ)) x := by
  rw [error_as_lap hf hL, newtonianPotential_coordDivergence (hf.of_le (by simp)) (.inl hL)]
  have hn := smooth_newton hf hL
  rw [coordDivergence_op.coordLaplacian_comm (hn.contDiffAt.of_le (by norm_cast))]
  have hnl : ContDiff ℝ 1 (coordLaplacian (newtonianPotential L φ)) :=
    contDiff_coordLaplacian hn (by norm_cast)
  exact coordDivergence_op.add (hf.differentiable (by simp) x) (hnl.differentiable one_ne_zero x)

end Error

/-! ## Hessian estimates -/

def farCost : ℝ := 12 * newtonC ^ 3

theorem farCost_pos [KernelTheory] : 0 < farCost := mul_pos (by norm_num) (pow_pos newtonC_pos _)

/-- Off-support, use the order −3 kernel. -/
theorem far [KernelTheory] (hg : Continuous g) (hs : tsupport g ⊆ closedBall 0 r)
    (hd : 0 < d) {x} (hx : x ∉ closedBall 0 (r + d)) :
    ‖fderiv ℝ (grad (newtonianPotential L g)) x‖ ≤ farCost * (d⁻¹ ^ 3 * ∫ y, |g y|) := by
  have hC := newtonC_pos
  have j : JetBoundAt 2 2 (d / newtonC) (newtonianPotential L g) x (newtonC * d⁻¹ * ∫ y, |g y|) := by
    rw [mem_closedBall_zero_iff] at hx
    have z := (newtonCLM_bound ℝ).jetNorm_conv_far (by norm_num) hg
      ((subset_tsupport _).trans hs) hd (le_of_not_ge hx) L 2
    rw [show 2 - (↑(3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at z
    exact z
  have hp := div_pos hd hC
  convert (j.grad (k := 1) hp).fderiv_le hp le_rfl using 1
  norm_num [farCost, pdCost]
  field_simp
  ring

theorem hessian (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    l2 (fderiv ℝ (grad g)) ≤ l2 (coordLaplacian g) := by
  have hg1 : ContDiff ℝ 1 (grad g) := contDiff_grad hg (by norm_cast)
  have hg2 : ContDiff ℝ 2 (grad g) := contDiff_grad hg (by norm_cast)
  simp only [l2, Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt
  apply (integral_norm_fderiv_sq_le hg1 (hasCompactSupport_diffOp (hf := hc) grad_op)).trans_eq
  have e := integral_dot_coordLaplacian hg1 (hasCompactSupport_diffOp (hf := hc) grad_op) hg2
  have l x := grad_op.coordLaplacian_comm (x := x) (hg.contDiffAt.of_le (by norm_cast))
  simp_rw [l, dot_self] at e
  have hl : ContDiff ℝ 1 (coordLaplacian g) := contDiff_coordLaplacian hg (by norm_cast)
  rw [← (neg_eq_iff_eq_neg.mpr e), ← integral_coordDivergence_mul hg1
    (hasCompactSupport_diffOp (hf := hc) grad_op)
    (fun _ _ => hl.contDiffAt)]
  have l' x := coordDivergence_grad (x := x) (hg.contDiffAt.of_le (by norm_cast))
  simp_rw [l', sq]

/-- Global, via two integrations by parts. -/
theorem near [KernelTheory] (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ closedBall 0 r)
    (hL : 0 < L) (h : 2 * r ≤ L) :
    l2 (fderiv ℝ (grad (newtonianPotential L g))) ≤ l2 g + l2 (newtonErrorOp L g) := by
  have hn := smooth_newton hg hL
  apply (hessian hn (compact (newton_support hs hL h))).trans
  have h₁ := hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (compact hs)
  have h₂ := (smooth_newtonErrorOp hg.continuous L).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (compact (error_support hg hs hL h))
  rw [coordLaplacian_newtonianPotential
    (hg.of_le (by simp)) (.inl hL), add_comm (-g), ← sub_eq_add_neg, add_comm]
  exact l2_sub h₂ h₁

/-! ## The limit lemma -/

/-- Mean value trick to discard the time derivative of a vanishing quantity. -/
theorem discard {t p b : ℝ} (F : ℝ → ℝ → ℝ)
    (hF : ∀ᶠ s in 𝓝 t, Tendsto (fun L => F L s) atTop (𝓝 0))
    {P B : ℝ × ℝ → ℝ}
    (hP : Tendsto P (atTop ×ˢ 𝓝 t) (𝓝 p))
    (hB : Tendsto B (atTop ×ˢ 𝓝 t) (𝓝 b))
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 t, ∃ a, HasDerivAt (F z.1) a z.2 ∧ P z ≤ B z + |a|) :
    p ≤ b := by
  -- If the inequality fails at t, we must have |F'|>ε on a fixed interval
  -- for all large L. Impossible by MVT and pointwise decay.
  by_contra! hpb
  obtain ⟨ε, hε, hlt⟩ := exists_between (sub_pos.mpr hpb)
  have hm : ∀ᶠ z in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (F z.1) z.2 ∧ ε < |deriv (F z.1) z.2| := by
    filter_upwards [h, (hP.sub hB).eventually (lt_mem_nhds hlt)] with z ⟨a, ha, he⟩ hz
    rw [ha.deriv]
    exact ⟨ha.differentiableAt, hz.trans_le (sub_le_iff_le_add'.mpr he)⟩
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_prod_iff.mp hm
  obtain ⟨l, r, ⟨hl, hr⟩, hV'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV hF)
  obtain ⟨s, hts, hs⟩ := exists_between hr
  have Fs : Tendsto (fun L => F L s) atTop (𝓝 0) := (hV' ⟨hl.trans hts, hs⟩).2
  have hz : Tendsto (fun L => (F L s - F L t) / (s - t)) atTop (𝓝 0) := by
    simpa using (Fs.sub hF.self_of_nhds).div_const (s - t)
  obtain ⟨L, hL, hsmall⟩ := (eventually_mem_set.mpr hU |>.and
    (hz.abs.eventually (gt_mem_nhds (by simpa using hε)))).exists
  have hstep z (hz : z ∈ Icc t s) : DifferentiableAt ℝ (F L) z ∧ ε < |deriv (F L) z| :=
    hsub (show (L, z) ∈ U ×ˢ V from ⟨hL, (hV' (Icc_subset_Ioo hl hs hz)).1⟩)
  have hd : DifferentiableOn ℝ (F L) (Icc t s) :=
    fun z hz => (hstep z hz).1.differentiableWithinAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope _ hts hd.continuousOn
    (hd.mono Ioo_subset_Icc_self)
  exact (hstep z (Ioo_subset_Icc_self hz)).2.not_ge (he ▸ hsmall.le)

/-! ## Testing -/

variable {ν E t : ℝ} {I : Set ℝ} {a : Field} {u : ℝ → Field} {p : ℝ → R3 → ℝ}
  (w : SolvesClassically ν a I u p E) (ht : t ∈ I)

include w ht

theorem pair_le (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |Energy.pair φ (u t)| ≤ l2 φ * Real.sqrt E :=
  (cauchy (hφ.memLp_of_hasCompactSupport hc) (w.mem ht) (fun _ => norm_dot_le ..)).trans
    (mul_le_mul_of_nonneg_left (w.mass_le ht) l2_nonneg)

theorem nonlinear_le (r) {b : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : 0 ≤ b) (h : ∀ x ∉ B r, ‖fderiv ℝ φ x‖ ≤ b) :
    |nonlinear (u t) φ| ≤ fourth r (u t) * l2 (fderiv ℝ φ) + b * E := by
  rw [mul_comm (fourth ..)]
  apply (cauchy_plus (S := B r)
    (a := fun x => dot (advect (u t) φ x) (u t x)) measurableSet_closedBall
    ((hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ))
    (mem_compact ((w.slice ht).continuous.norm.pow 2) (isCompact_closedBall ..))
    ((w.square_integrable t ht).const_mul b) ?_).trans
  · rw [integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (w.energy t ht) hb) _
  · intro x
    rw [advect_eq_fderiv]
    refine (norm_dot_le ..).trans ((mul_le_mul_of_nonneg_right
      ((fderiv ℝ φ x).le_opNorm _) (norm_nonneg _)).trans ?_)
    rw [mul_assoc, ← sq]
    by_cases hx : x ∈ B r
    · rw [indicator_of_mem hx, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [indicator_of_notMem hx, zero_add]
      exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

/-- Test with a gradient. -/
theorem test_lap (hI : IsOpen I) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pressurePair (p t) (coordLaplacian g) = -nonlinear (u t) (grad g) := by
  have hz : HasDerivAt (fun s => Energy.pair (grad g) (u s)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht] with s hs
    exact w.grad_zero hs hg hc
  have h := (w.momentum hI ht (contDiff_grad hg
    (by norm_cast)) (hasCompactSupport_diffOp (hf := hc) grad_op)).unique hz
  have e : coordLaplacian (grad g) = grad (coordLaplacian g) :=
    funext fun _ => grad_op.coordLaplacian_comm (hg.contDiffAt.of_le (by norm_cast))
  have d : coordDivergence (grad g) = coordLaplacian g :=
    funext fun _ => coordDivergence_grad (hg.contDiffAt.of_le (by norm_cast))
  have hz' : Energy.pair (grad (coordLaplacian g)) (u t) = 0 :=
    w.grad_zero ht (contDiff_coordLaplacian hg (by norm_cast)) (hasCompactSupport_coordLaplacian hc)
  rw [e, d, hz', mul_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

theorem integrable_test (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x * p t x) := by
  exact (hg.mul (w.slice_p ht).continuous).integrable_of_hasCompactSupport hc.mul_right

/-! ## Pressure estimate -/

omit w ht in
private theorem triangle {v n x y a b c : ℝ}
    (ha : |v| ≤ a) (hb : |n| ≤ b) (hc : |y| ≤ c) :
    |x| ≤ a + b + c + |v + n + (x + -y)| := by
  calc
    _ = |-v + -n + y + (v + n + (x + -y))| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le ..).trans
      gcongr
      apply (abs_add_le ..).trans
      gcongr
      apply (abs_add_le ..).trans
      simpa using add_le_add ha hb

variable [KernelTheory]

theorem scale (hν : 0 < ν) (hI : IsOpen I) (hd : 0 < d)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ closedBall 0 r)
    (hL : 0 < L) (h : 2 * r ≤ L) {b : ℝ}
    (hb : ∀ x, ‖fderiv ℝ (newtonErrorOp L φ) x‖ ≤ b) :
    ∃ a, HasDerivAt (fun s => Energy.pair (newtonErrorOp L φ) (u s)) a t ∧
      |pressurePair (p t) (coordDivergence φ)| ≤
        ν * (l2 (newtonErrorOp L (coordLaplacian φ)) * Real.sqrt E) + b * E +
        (fourth (r + d) (u t) *
            (l2 (coordDivergence φ) + l2 (newtonErrorOp L (coordDivergence φ))) +
          farCost * (d⁻¹ ^ 3 * ∫ y, |coordDivergence φ y|) * E) + |a| := by
  let g := coordDivergence φ
  have hg : ContDiff ℝ ∞ g := contDiff_coordDivergence hφ (by norm_cast)
  have hgs : tsupport g ⊆ closedBall 0 r := coordDivergence_op.tsupport_subset.trans hs
  have hn := smooth_newton hg hL
  have hnc := compact (newton_support hgs hL h)
  have hnl : ContDiff ℝ ∞ (coordLaplacian (newtonianPotential L g)) :=
    contDiff_coordLaplacian hn (by norm_cast)
  have he := smooth_newtonErrorOp hφ.continuous L
  have hec := compact (error_support hφ hs hL h)
  refine ⟨_, w.momentum hI ht he hec, ?_⟩
  -- The divergence of the low frequencies is not yet the one desired.
  -- For the Laplacian discrepancy, test with a gradient.
  have eq : pressurePair (p t) (coordDivergence (newtonErrorOp L φ)) =
      pressurePair (p t) (coordDivergence φ) + -nonlinear (u t) (grad (newtonianPotential L g)) := by
    rw [← test_lap w ht hI hn hnc]
    simp only [pressurePair, error_div hφ hL, add_mul]
    exact integral_add (integrable_test w ht hg.continuous (compact hgs))
      (integrable_test w ht hnl.continuous (hasCompactSupport_coordLaplacian hnc))
  rw [eq]
  apply triangle
  · rw [abs_mul, abs_of_pos hν, ← error_lap hφ hL]
    exact mul_le_mul_of_nonneg_left (pair_le w ht
      (contDiff_coordLaplacian he (m := 0)
        (by norm_cast)).continuous (hasCompactSupport_coordLaplacian hec)) hν.le
  · -- use an empty near region (only need global sup estimate here)
    have hh : fourth (-1) (u t) = 0 := by simp [fourth_eq, B]
    simpa only [hh, zero_mul, zero_add] using nonlinear_le w ht (-1) he hec
      ((norm_nonneg _).trans (hb 0)) (fun x _ => hb x)
  · have hcost : 0 ≤ farCost * (d⁻¹ ^ 3 * ∫ y, |g y|) :=
      mul_nonneg farCost_pos.le (by positivity)
    apply (nonlinear_le w ht (r + d)
      (contDiff_grad hn (by norm_cast)) (hasCompactSupport_diffOp (hf := hnc) grad_op) hcost
      (fun _ hx => far hg.continuous hgs hd hx)).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_left (near hg hgs hL h)
      (Real.sqrt_nonneg _)) _

/-- Pressure pairing at any interior time. We get control modulo spatial
constants without any hypotheses on the pressure at infinity.

Pass to infinite scale; the low-frequency error disappears. -/
theorem bound (hν : 0 < ν) (hI : IsOpen I) (hd : 0 < d)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ closedBall 0 r) :
    |pressurePair (p t) (coordDivergence φ)| ≤
      fourth (r + d) (u t) * l2 (coordDivergence φ) +
      farCost * (d⁻¹ ^ 3 * ∫ y, |coordDivergence φ y|) * E := by
  have hg : ContDiff ℝ ∞ (coordDivergence φ) := contDiff_coordDivergence hφ (by norm_cast)
  have gs := coordDivergence_op.tsupport_subset.trans hs
  have hP : ContinuousOn (fun s => pressurePair (p s) (coordDivergence φ)) I := by
    refine (compact_cont (compact gs) (f := fun s x => coordDivergence φ x * p s x)
      ((hg.continuous.comp continuous_snd).continuousOn.mul w.smooth_p.continuousOn)).congr ?_
    intro s _
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]).symm
  have h4 := fourth_cont (r + d) w.smooth.continuousOn
  have hn := hI.mem_nhds ht
  obtain ⟨b, bt, hb⟩ := error_deriv hφ.continuous (compact hs)
  have hl := error_l2 (contDiff_coordLaplacian hφ
    (by norm_cast)) (tsupport_coordLaplacian_subset.trans hs)
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 t
  have L : Tendsto Prod.fst l atTop := tendsto_fst
  have s : Tendsto Prod.snd l (𝓝 t) := tendsto_snd
  let cost := farCost * (d⁻¹ ^ 3 * ∫ y, |coordDivergence φ y|) * E
  have hB := ((((hl.comp L).mul_const (Real.sqrt E)).const_mul ν).add ((bt.comp L).mul_const E)).add
    ((((h4.continuousAt hn).tendsto.comp s).mul
      (((error_l2 hg gs).comp L).const_add (l2 (coordDivergence φ)))).add_const cost)
  simp only [zero_mul, mul_zero, add_zero, zero_add] at hB
  refine discard (fun L s => Energy.pair (newtonErrorOp L φ) (u s)) ?_
    (((hP.continuousAt hn).tendsto.comp s).abs) hB ?_
  · filter_upwards [hn] with s hsI
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr := (error_l2 hφ hs).mul_const (Real.sqrt E)
    rw [zero_mul] at hr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hr
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * r)] with L hL h
    exact pair_le w hsI (smooth_newtonErrorOp hφ.continuous L).continuous
      (compact (error_support hφ hs hL h))
  · filter_upwards [s.eventually (eventually_mem_set.mpr hn),
      L.eventually (eventually_gt_atTop 0), L.eventually (eventually_ge_atTop (2 * r))]
      with z hsI hL h
    exact scale w hsI hν hI hd hφ hs hL h (hb _ hL)

end Pressure

end ClassicalBreakdown

end

end OAI.MathematicalPhysics.NavierStokes
