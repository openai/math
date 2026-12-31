module

public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Analysis.VectorCalculus.SmoothIntegrand.Integral
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import Mathlib.MeasureTheory.Group.Integral

/-! # Compact kernels for the parametrix

* Vocabulary for the two special cases: ideal scrub and one-axis Y heat.
  Both are probability averages over **positive-sign** offsets. Common radial
  sampling via `snow`, a smoothly truncated Gaussian (scale determined by
  spectral budget). Thus the scrub isn't separable. Estimates on both kernels
  and their calibration in `Frame`.
* `Wash`: compact kernel with quantitative radius and L¹ cost. This file
  provides basic calculus, especially with localization.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration

namespace Brush

/-- Average (positive-sign offset). -/
def act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : R3 → ℝ) (f : R3 → E) (x : R3) : E :=
  ∫ w, g w • f (x + w)

/-- Smooth compact averaging (potentially signed) kernel with open support radius. -/
structure Wash (g : R3 → ℝ) (r A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  supp : tsupport g ⊆ ball 0 r
  l1 : ∫ w, |g w| ≤ A

end Brush

namespace TierBudgets
variable (p : TierBudgets)

/-- Common estimate on displacements in scrub and Y heat. -/
def mist := p.κ ^ (-0.98199 : ℝ)

attribute [trop_rule] mist.eq_1

def frost (r : ℝ) :=
  Real.smoothTransition (2 * (1 - r / p.tierBudget 156000 ^ 2)) * Real.exp (-r / 4)

def snow (v : R3) :=
  p.frost (‖v‖ ^ 2) / ∫ w : R3, p.frost (‖w‖ ^ 2)

def scrubRate (i : Fin 3) := if i = 0 then p.scrubK else p.scrubB

/-- Linear map sampling ideal scrub offsets. -/
def scrubD : Mat 3 3 :=
  matDiag (fun i => (p.scrubRate i)⁻¹)

/-- Linear map sampling ideal Y-heat offsets. -/
def mistY : Mat 3 3 :=
  matDiag (fun i => if i = 1 then p.scrubB⁻¹ else 0)

lemma scrubD_axis (i) :
    p.scrubD (unitVec i) = (p.scrubRate i)⁻¹ • unitVec i :=
  matDiag_unitVec ..

lemma mistY_apply (z : R3) :
    p.mistY z = (z 1 / p.scrubB) • unitVec 1 := by
  ext i
  by_cases h : i = 1 <;> simp [mistY, h, div_eq_inv_mul]

/-- Density of the ideal scrub. -/
def washK (w : R3) : ℝ :=
  p.snow (p.scrubD.inverse w) / |p.scrubD.det|

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scrub (f : R3 → E) (x : R3) : E :=
  Brush.act p.washK f x

def heatY (f : R3 → E) (x : R3) : E :=
  ∫ w : R3, p.snow w • f (x + p.mistY w)

end TierBudgets

namespace Purify
open Brush

/-- Smoothing in scrub shape. Coarse global rate K, sharp axis costs. -/
structure Fine (p : TierBudgets) (g : R3 → ℝ) : Prop where
  jet (k) : JetBoundOn k 2 (p.tierBudget 196000)⁻¹ g univ (p.tierBudget 196000)
  scaled (k y) : JetBoundAt k 2 (p.tierBudget 158000)⁻¹
    (fun w => g (y + p.scrubD w)) 0 (p.tierBudget 196000)
  smooths {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (k) {f : R3 → E} {x H}
      (hf : ContinuousOn f (ball x p.mist))
      (h : ∀ y ∈ ball x p.mist, ‖f y‖ ≤ H) :
    JetBoundAt k 2 (p.tierBudget 196000)⁻¹ (act g f) x (p.tierBudget 158000 * H)
  wash_pd (i) : Wash (partialDeriv i g) p.mist (p.tierBudget 158000 * p.scrubRate i)

end Purify

/-! ## Calculus with compact washes

No assumptions needed outside the sampling footprint. In particular
`contDiffAt_act` requires only input continuity on the **open** ball.
Although we mostly work with `act`, we also include helpers for more
general shifts (e.g. heat on a single axis).
-/

namespace Brush

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : R3 → ℝ} {r A : ℝ} {f f' : R3 → E} {x : R3}

theorem cut (g : R3 → ℝ) (f : R3 → E) :
    (∫ w, g w • f w) = ∫ w in tsupport g, g w • f w := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

theorem act_const [CompleteSpace E] (y : E) :
    act g (fun _ => y) x = (∫ w, g w) • y :=
  integral_smul_const _ _

namespace Wash
variable (h : Wash g r A)
include h

theorem compact : IsCompact (tsupport g) :=
  (isCompact_closedBall (0 : R3) r).of_isClosed_subset (isClosed_tsupport _)
    (h.supp.trans ball_subset_closedBall)

theorem add_mem {w : R3} (hw : w ∈ tsupport g) : x + w ∈ ball x r := by
  simpa [mem_ball, dist_eq_norm] using h.supp hw

theorem mono {r' A'} (hr : r ≤ r') (hA : A ≤ A') : Wash g r' A' :=
  ⟨h.smooth, h.supp.trans (ball_subset_ball hr), h.l1.trans hA⟩

theorem integrable : Integrable g :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem integrable_smul (hf : ContinuousOn f (tsupport g)) :
    Integrable (fun w => g w • f w) :=
  ((h.smooth.continuous.continuousOn.smul hf).integrableOn_compact h.compact)
    |>.integrable_of_forall_notMem_eq_zero fun w hw => by
      change g w • f w = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

theorem norm_integral {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ w ∈ tsupport g, ‖f w‖ ≤ C) :
    ‖∫ w, g w • f w‖ ≤ A * C := calc
  _ ≤ ∫ w, |g w| * C := norm_integral_le_of_norm_le (h.integrable.abs.mul_const _)
    (Eventually.of_forall fun w => by
      by_cases hw : w ∈ tsupport g
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf _ hw) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hw])
  _ ≤ _ := by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.l1 hC

theorem integrable_act (hf : ContinuousOn f (ball x r)) :
    Integrable (fun w => g w • f (x + w)) :=
  h.integrable_smul (hf.comp (continuousOn_const.add continuousOn_id)
    (fun _ => h.add_mem))

theorem norm_act {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y ∈ ball x r, ‖f y‖ ≤ C) :
    ‖act g f x‖ ≤ A * C :=
  h.norm_integral hC fun _ hw => hf _ (h.add_mem hw)

theorem act_congr (he : EqOn f f' (ball x r)) :
    act g f x = act g f' x := by
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    by_cases hw : w ∈ tsupport g
    · simp only [he (h.add_mem hw)]
    · simp [image_eq_zero_of_notMem_tsupport hw]

theorem act_add (hf : ContinuousOn f (ball x r)) (hf' : ContinuousOn f' (ball x r)) :
    act g (fun y => f y + f' y) x = act g f x + act g f' x := by
  simp_rw [act, smul_add]
  exact integral_add (h.integrable_act hf) (h.integrable_act hf')

theorem act_sub (hf : ContinuousOn f (ball x r)) (hf' : ContinuousOn f' (ball x r)) :
    act g (fun y => f y - f' y) x = act g f x - act g f' x := by
  simp_rw [act, smul_sub]
  exact integral_sub (h.integrable_act hf) (h.integrable_act hf')

theorem sub_act {A'} (h' : Wash g' r A') (hf : ContinuousOn f (ball x r)) :
    act (g - g') f x = act g f x - act g' f x := by
  simp_rw [act, Pi.sub_apply, sub_smul]
  exact integral_sub (h.integrable_act hf) (h'.integrable_act hf)

theorem map_act [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (hf : ContinuousOn f (ball x r)) :
    L (act g f x) = act g (fun y => L (f y)) x := by
  simp_rw [act, ← map_smul]
  exact (L.integral_comp_comm (h.integrable_act hf)).symm

theorem continuousOn_integral {P : Type*} [TopologicalSpace P]
    {φ : P → R3 → E} {s : Set P}
    (hφ : ContinuousOn (fun p => φ p.1 p.2) (s ×ˢ tsupport g)) :
    ContinuousOn (fun p => ∫ w, g w • φ p w) s := by
  simp_rw [fun p => cut g (φ p)]
  have hc : ContinuousOn (Function.uncurry fun w p => g w • φ p w) (tsupport g ×ˢ s) :=
    (h.smooth.continuous.comp continuous_fst).continuousOn.smul
      (hφ.comp (continuousOn_snd.prodMk continuousOn_fst)
        (fun _ h => ⟨h.2, h.1⟩))
  exact continuousOn_compact_integral h.compact hc

/-! ### Right derivatives -/

section Right

variable {d : R3 → R3} {s : Set R3} (hd : Continuous d) (hs : IsOpen s)
    (hx : ∀ w ∈ tsupport g, x + d w ∈ s)
include hd hs hx

theorem room : ∀ᶠ y in 𝓝 x, ∀ w ∈ tsupport g, y + d w ∈ s :=
  h.compact.eventually_forall_of_forall_eventually fun w hw =>
    (continuous_fst.add (hd.comp continuous_snd)).continuousAt.eventually
      (hs.mem_nhds (hx w hw))

theorem right {k : ℕ∞ω} (hk : k ≤ ∞) (hf : ContDiffOn ℝ k f s) :
    ∃ U, x ∈ U ∧ SmoothIntegrand k (fun w y => g w • f (y + d w))
      (volume.restrict (tsupport g)) U := by
  obtain ⟨U, hu, ho, hx⟩ := _root_.mem_nhds_iff.mp (h.room hd hs hx)
  refine ⟨U, hx, SpatialContDiffOn.smoothIntegrand ?_ hk h.compact ho⟩
  exact (cxOn_param (h.smooth.continuous.comp continuous_fst).continuousOn).smul
    ((cxOn_id.add (cxOn_param (hd.comp continuous_fst).continuousOn)).postcompAt f
      fun w y hw => hf.contDiffAt (hs.mem_nhds (hu hw.2 w hw.1)))

end Right

theorem pd_act (i) (hf : ContDiffOn ℝ 1 f (ball x r)) :
    partialDeriv i (act g f) x = act g (partialDeriv i f) x := by
  obtain ⟨U, hx, h⟩ := h.right continuous_id isOpen_ball (fun _ => h.add_mem) (by decide) hf
  unfold act
  simp_rw [fun y => cut g (fun w => f (y + w))]
  rw [cut g (fun w => partialDeriv i f (x + w))]
  refine (SmoothIntegrand.iteratedPartialDeriv_integral h hx [i] le_rfl).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun w =>
    (partialDeriv_const_smul i _ _ _).trans (congrArg _ (partialDeriv_comp_add_right ..)))

theorem op_act {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    [CompleteSpace E] [CompleteSpace F]
    {D : (R3 → E) → R3 → F} {L : Fin 3 → E →L[𝕜] F} {C}
    (hop : IsDiffOp D L C) (hf : ContDiffOn ℝ 1 f (ball x r)) :
    D (act g f) x = act g (D f) x := by
  have hd : ContinuousOn (fderiv ℝ f) (ball x r) :=
    (hf.fderiv_of_isOpen isOpen_ball (show 0 + 1 ≤ (1 : ℕ∞ω) by simp)).continuousOn
  rw [show D f = _ from funext (hop.clm_eq f), ← h.map_act _ hd,
    hop.apply, diffCLM_apply]
  simp_rw [h.pd_act _ hf]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h.map_act
    (ContinuousLinearMap.apply ℝ E (unitVec i)) hd).symm

theorem curl_act {𝕜 : Type} [RCLike 𝕜] {f : R3 → V 3 𝕜}
    (hf : ContDiffOn ℝ 1 f (ball x r)) :
    curl (act g f) x = act g (curl f) x :=
  h.op_act curl_op hf

/-! ### Left derivatives -/

omit h in
/-- After translating so that x only appears in the kernel. -/
theorem translate_cut {K : Set R3}
    (hk : ∀ w ∈ tsupport g, x + w ∈ K) :
    act g f x = ∫ z in K, g (z - x) • f z := by
  symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_add_left_eq_self _ x]
    simp [act]
  · intro z hz
    have : z - x ∉ tsupport g := fun hh =>
      hz (by simpa using hk _ hh)
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]

theorem envelope (x : R3) :
    ∃ K, IsCompact K ∧ K ⊆ ball x r ∧
      ∀ᶠ y in 𝓝 x, ∀ w ∈ tsupport g, y + w ∈ K := by
  have he : ∀ᶠ y in 𝓝 x, ∀ w ∈ tsupport g, y + w ∈ ball x r :=
    h.room continuous_id isOpen_ball (fun _ => h.add_mem)
  obtain ⟨δ, hδ, he⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨_, ((isCompact_closedBall x δ).prod h.compact).image
    (continuous_fst.add continuous_snd), ?_, ?_⟩
  · rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    exact he hy w hw
  · filter_upwards [closedBall_mem_nhds x hδ] with y hy w hw
    exact ⟨(y, w), ⟨hy, hw⟩, rfl⟩

theorem left_cx {K : Set R3} (hf : ContinuousOn f K) :
    SpatialContDiffOn ∞ (fun z y => g (z - y) • f z) (K ×ˢ univ) :=
  (((cxOn_param continuousOn_fst).sub cxOn_id).postcomp g h.smooth).smul
    (cxOn_param (hf.comp continuousOn_fst (fun _ hz => hz.1)))

theorem left {K : Set R3} (hc : IsCompact K) (hf : ContinuousOn f K) :
    SmoothIntegrand ∞ (fun z y => g (z - y) • f z) (volume.restrict K) univ :=
  SpatialContDiffOn.smoothIntegrand (h.left_cx hf) le_rfl hc isOpen_univ

theorem contDiffAt_act (hf : ContinuousOn f (ball x r)) :
    ContDiffAt ℝ ∞ (act g f) x := by
  obtain ⟨K, hc, hK, he⟩ := h.envelope x
  exact ((h.left hc (hf.mono hK)).contDiffAt (mem_univ x)).congr_of_eventuallyEq
    (he.mono fun _ hh => translate_cut hh)

theorem pd_act_left (i) (hf : ContinuousOn f (ball x r)) :
    partialDeriv i (act g f) x = -act (partialDeriv i g) f x := by
  obtain ⟨K, hc, hK, he⟩ := h.envelope x
  have heq : act g f =ᶠ[𝓝 x] fun y => ∫ z in K, g (z - y) • f z :=
    he.mono fun _ hh => translate_cut hh
  rw [partialDeriv_eq_of_eventuallyEq heq, translate_cut (K := K)
    (fun w hw => he.self_of_nhds w (tsupport_partialDeriv_subset i hw))]
  refine (SmoothIntegrand.iteratedPartialDeriv_integral (h.left hc (hf.mono hK))
    (mem_univ x) [i] (nat_le_infty _)).trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change partialDeriv i (fun y => g (z - y) • f z) x = -(partialDeriv i g (z - x) • f z)
  have h1 := (h.smooth.differentiable (by decide) (z - x)).hasFDerivAt
  have hd : HasFDerivAt (fun y => g (z - y)) _ x :=
    h1.comp x ((hasFDerivAt_id x).const_sub z)
  rw [partialDeriv_smul i (c := fun y => g (z - y)) hd.differentiableAt (differentiableAt_const _),
    partialDeriv_const, smul_zero, add_zero]
  simp [partialDeriv, hd.fderiv]

end Wash

end Brush

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
