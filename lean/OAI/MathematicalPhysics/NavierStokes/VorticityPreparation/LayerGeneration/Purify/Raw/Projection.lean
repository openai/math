module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.CompactKernelsForParametrix
public import OAI.Analysis.VectorCalculus.Complex
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Tietze


open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff

namespace VorticityPreparation.LayerGeneration.Purify.Raw

open Amp Brush
open scoped FastVector

variable {p : TierBudgets}

/-! ## Single-axis and joint projections -/

section Projection

section proj

variable (p) (k a : ℝ) {f f' : R3 → R3} {x : R3}

lemma proj_apply (f : R3 → R3) (x : R3) :
    proj p k a f x = a⁻¹ • p.px k (ofRealVec ℂ ∘ f) x := rfl

lemma proj_congr (h : EqOn f f' (closedBall x (1 / 8))) :
    proj p k a f x = proj p k a f' x := by
  rw [proj_apply, proj_apply]
  exact congrArg _ (p.band_congr _ _ h.comp_left)

variable [LPBase p]

lemma continuous_proj (hf : Continuous f) : Continuous (proj p k a f) :=
  (p.continuous_band _ _ ((ofRealVec ℂ).continuous.comp hf)).const_smul _

lemma contDiff_proj (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (proj p k a f) :=
  contDiff_const.smul (p.contDiff_band _ _ (by decide) ((ofRealVec ℂ).contDiff.comp hf))

lemma proj_sub (hf : Continuous f) (hf' : Continuous f') (x : R3) :
    proj p k a (fun y => f y - f' y) x = proj p k a f x - proj p k a f' x := by
  simp only [proj_apply, Function.comp_def, map_sub, ← smul_sub, TierBudgets.px]
  rw [p.band_sub]
  exacts [(ofRealVec ℂ).continuous.comp hf, (ofRealVec ℂ).continuous.comp hf']

lemma norm_proj_one_le {d : ℝ} (h : ∀ t : ℝ, |t| ≤ 1 / 8 → ‖f (x + t • unitVec 0)‖ ≤ d) :
    ‖proj p k 1 f x‖ ≤ p.hard * d := by
  rw [proj_one]
  exact p.norm_band1_le k (fun t ht => by simpa using h t ht)

lemma curl_band (i : Fin 3) {g : Packet} (hg : ContDiff ℝ 1 g) :
    curl (p.band i k g) = p.band i k (curl g) := by
  funext x
  simp_rw [curl_op.apply, p.pd_band _ _ _ hg]
  have hc (j) : Continuous (partialDeriv j g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e : curl g = fun x => ∑ j, curlCoeff j (partialDeriv j g x) :=
    funext (curl_op.apply g)
  rw [e, p.band_sum]
  · exact Finset.sum_congr rfl (fun j _ => (p.band_map i k (hc j) _ x).symm)
  · exact fun j _ => (curlCoeff j).continuous.comp (hc j)

lemma curl_proj (hf : ContDiff ℝ 1 f) :
    curl (proj p k 1 f) = proj p k 1 (curl f) := by
  rw [proj_one, proj_one, TierBudgets.px, curl_band p k _ ((ofRealVec ℂ).contDiff.comp hf)]
  exact congrArg _ (funext (curl_ofRealVec ℂ f))

end proj

section pin

variable (p) (k : ℝ) {f f' : Packet} {x : R3}

lemma cb_subset {x y : R3} {r s t : ℝ} (hy : y ∈ closedBall x r) (hs : s + r ≤ t) :
    closedBall y s ⊆ closedBall x t :=
  fun z hz => (dist_triangle z y x).trans ((add_le_add hz hy).trans hs)

lemma pin_congr (h : EqOn f f' (closedBall x (1 / 4))) :
    pin p k f x = pin p k f' x :=
  p.band_congr _ _ fun _ hy => p.band_congr _ _ (h.mono (cb_subset hy (by norm_num)))

variable [LPBase p]

lemma continuous_px (hf : Continuous f) : Continuous (p.px k f) :=
  p.continuous_band _ _ hf

lemma continuous_pin (hf : Continuous f) : Continuous (pin p k f) :=
  p.continuous_band _ _ (continuous_px p k hf)

lemma pin_sub (hf : Continuous f) (hf' : Continuous f') (x : R3) :
    pin p k (fun y => f y - f' y) x = pin p k f x - pin p k f' x := by
  unfold pin TierBudgets.py TierBudgets.px
  rw [funext (p.band_sub _ _ hf hf'), p.band_sub]
  exacts [continuous_px p k hf, continuous_px p k hf']

lemma pin_sum {ι : Type*} (t : Finset ι) {f : ι → Packet} (hf : ∀ i ∈ t, Continuous (f i)) (x : R3) :
    pin p k (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, pin p k (f i) x := by
  unfold pin TierBudgets.py TierBudgets.px
  rw [funext (p.band_sum _ _ t hf), p.band_sum]
  exact fun i hi => continuous_px p k (hf i hi)

lemma norm_pin_le {d : ℝ}
    (h : ∀ t u : ℝ, |t| ≤ 1 / 8 → |u| ≤ 1 / 8 → ‖f (x + u • unitVec 1 + t • unitVec 0)‖ ≤ d) :
    ‖pin p k f x‖ ≤ p.hard ^ 2 * d := by
  rw [sq, mul_assoc]
  exact p.norm_band1_le _ fun _ hu => p.norm_band1_le _ (fun _ ht => h _ _ ht hu)

lemma norm_pin_sub_le {d : ℝ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ t u : ℝ, |t| ≤ 1 / 8 → |u| ≤ 1 / 8 →
      ‖f (x + u • unitVec 1 + t • unitVec 0) - f' (x + u • unitVec 1 + t • unitVec 0)‖ ≤ d) :
    ‖pin p k f x - pin p k f' x‖ ≤ p.hard ^ 2 * d := by
  rw [← pin_sub p k hf hf']
  exact norm_pin_le p k h

end pin

variable (s : Setting p) (k : ℝ) {f f' : R3 → R3} {x : R3}

lemma read_apply (f : R3 → R3) (x : R3) :
    read s k f x = s.μ⁻¹ • pin p (2 * k) (ofRealVec ℂ ∘ f) x := rfl

lemma read_congr (h : EqOn f f' (closedBall x (1 / 4))) :
    read s k f x = read s k f' x := by
  rw [read_apply, read_apply]
  exact congrArg _ (pin_congr p _ h.comp_left)

variable [LPBase p]

lemma continuous_read (hf : Continuous f) : Continuous (read s k f) :=
  (continuous_pin p _ ((ofRealVec ℂ).continuous.comp hf)).const_smul _

lemma read_sub (hf : Continuous f) (hf' : Continuous f') (x : R3) :
    read s k (fun y => f y - f' y) x = read s k f x - read s k f' x := by
  simp only [read_apply, Function.comp_def, map_sub, ← smul_sub]
  rw [pin_sub]
  exacts [(ofRealVec ℂ).continuous.comp hf, (ofRealVec ℂ).continuous.comp hf']

lemma mem_add_cb {r t : ℝ} (ht : |t| ≤ r) (i : Fin 3) :
    x + t • unitVec i ∈ closedBall x r := by
  simpa [mem_closedBall, norm_smul] using ht

lemma mem_add_add_cb {t u : ℝ} (ht : |t| ≤ 1 / 8) (hu : |u| ≤ 1 / 8) :
    x + u • unitVec 1 + t • unitVec 0 ∈ closedBall x (1 / 4) :=
  cb_subset (mem_add_cb hu 1) (by norm_num) (mem_add_cb ht 0)

lemma norm_read_le {d : ℝ} (h : ∀ y ∈ closedBall x (1 / 4), ‖f y‖ ≤ d) :
    ‖read s k f x‖ ≤ |s.μ⁻¹| * (p.hard ^ 2 * d) := by
  rw [read_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pin_le p _ (fun _ _ ht hu => by
    simpa using h _ (mem_add_add_cb ht hu))) (norm_nonneg _)

end Projection

/-! ## Commutation with frozen kinetic operations -/

section Integral

variable (p) [LPBase p]

lemma band_joint {X : Type*} [TopologicalSpace X] (i : Fin 3) (k : ℝ) {f : X → Packet}
    (hf : Continuous (fun z : X × R3 => f z.1 z.2)) :
    Continuous (fun z : X × R3 => p.band i k (f z.1) z.2) :=
  continuousOn_univ.mp (p.continuousOn_band1 k
    (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add
      (continuous_snd.smul continuous_const)))).continuousOn)

section

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]

lemma band_integral (i : Fin 3) (k : ℝ) {K : Set X} (hc : IsCompact K) {f : X → Packet}
    (hf : Continuous (fun z : X × R3 => f z.1 z.2)) (x : R3) :
    p.band i k (fun y => ∫ a in K, f a y ∂μ) x = ∫ a in K, p.band i k (f a) x ∂μ := by
  simp_rw [TierBudgets.band, TierBudgets.band1, ← integral_smul]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply ContinuousOn.integrableOn_compact ((isCompact_closedBall ..).prod hc)
  exact (((LPBase.continuous k).comp continuous_fst).smul (hf.comp
    (continuous_snd.prodMk (continuous_const.add
      (continuous_fst.smul continuous_const))))).continuousOn

variable {p}

lemma read_integral (s : Setting p) (k : ℝ) {K : Set X} (hc : IsCompact K) {f : X → R3 → R3}
    (hf : Continuous (fun z : X × R3 => f z.1 z.2)) (x : R3) :
    Continuous (fun a => read s k (f a) x) ∧
    read s k (fun y => ∫ a in K, f a y ∂μ) x = ∫ a in K, read s k (f a) x ∂μ := by
  let g a := ofRealVec ℂ ∘ f a
  have hg : Continuous (fun z : X × R3 => g z.1 z.2) := (ofRealVec ℂ).continuous.comp hf
  have hx := band_joint p 0 (2 * k) (f := g) hg
  constructor
  · have hy := band_joint p 1 0 (f := fun a => p.band 0 (2 * k) (g a)) hx
    exact (hy.comp (continuous_id.prodMk (continuous_const (y := x)))).const_smul s.μ⁻¹
  have e : ofRealVec ℂ ∘ (fun y => ∫ a in K, f a y ∂μ) = fun y => ∫ a in K, g a y ∂μ :=
    funext fun _ => ((ofRealVec ℂ).integral_comp_comm
      ((hf.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hc)).symm
  simp_rw [read_apply]
  rw [integral_smul, e]
  unfold pin TierBudgets.px TierBudgets.py
  rw [funext (band_integral p μ _ _ hc hg), band_integral p μ _ _ hc hx]

/-- Transfer an integral identity on a ball, with residual error `d`.
`r` records the reading of each slice of the integrand.
We extend the integrand off the ball to apply `read_integral`. -/
lemma read_response {s : Setting p} {k d : ℝ} {x : R3}
    {f : X → R3 → R3} {r : X → C3} {g : R3 → R3} {K : Set X} (hc : IsCompact K)
    (hf : ContinuousOn (fun z : X × R3 => f z.1 z.2) (K ×ˢ closedBall x (1 / 4)))
    (hr : ∀ a ∈ K, read s k (f a) x = r a)
    (hg : Continuous g) (he : ∀ y ∈ closedBall x (1 / 4), ‖g y - ∫ a in K, f a y ∂μ‖ ≤ d) :
    ContinuousOn r K ∧
    ‖read s k g x - ∫ a in K, r a ∂μ‖ ≤ |s.μ⁻¹| * (p.hard ^ 2 * d) := by
  let : TietzeExtension R3 := TietzeExtension.of_tvs ℝ
  obtain ⟨F, eq⟩ := ContinuousMap.exists_restrict_eq
    (hc.isClosed.prod isClosed_closedBall) ⟨_, hf.domRestrict⟩
  let G a y := F (a, y)
  have eq {a y} (ha : a ∈ K) (hy : y ∈ closedBall x (1 / 4)) : G a y = f a y :=
    DFunLike.congr_fun eq ⟨(a, y), ha, hy⟩
  obtain ⟨h, swap⟩ := read_integral μ s k hc (f := G) F.continuous x
  have e : EqOn r (fun a => read s k (G a) x) K := fun _ ha =>
    ((read_congr s k (fun _ => eq ha)).trans (hr _ ha)).symm
  refine ⟨h.continuousOn.congr e, ?_⟩
  have cont : Continuous (fun y => ∫ a in K, G a y ∂μ) :=
    continuousOn_univ.mp (continuousOn_compact_integral hc F.continuous.continuousOn)
  rw [setIntegral_congr_fun hc.measurableSet e, ← swap, ← read_sub s k hg cont]
  refine norm_read_le s k (fun y hy => ?_)
  rw [setIntegral_congr_fun hc.measurableSet (fun _ ha => eq ha hy)]
  exact he y hy

end

variable {g : R3 → ℝ} {r A : ℝ}

lemma act_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : R3 → ℝ) (f : R3 → E) :
    act g f = fun y => ∫ w in tsupport g, g w • f (y + w) :=
  funext fun y => Brush.cut g (fun w => f (y + w))

lemma act_smul (g : R3 → ℝ) (a : ℝ) (f : Packet) : act g (a • f) = a • act g f := by
  funext x
  simp only [act, Pi.smul_apply, smul_comm _ a, integral_smul]

lemma band_act (i : Fin 3) (k : ℝ) (h : Wash g r A) {f : Packet} (hf : Continuous f) :
    p.band i k (act g f) = act g (p.band i k f) := by
  funext x
  rw [act_cut, act_cut, band_integral p volume _ _ h.compact]
  · refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [p.band_real_smul i k _ (fun y => f (y + w))]
    unfold TierBudgets.band
    exact congrArg _ (p.band1_congr k (fun _ _ => by rw [add_right_comm]))
  · exact ((h.smooth.continuous.comp continuous_fst).smul
      (hf.comp (continuous_snd.add continuous_fst)))

variable {f : R3 → R3}

lemma act_complex (h : Wash g r A) (hf : Continuous f) :
    ofRealVec ℂ ∘ act g f = act g (ofRealVec ℂ ∘ f) :=
  funext fun _ => h.map_act _ hf.continuousOn

lemma proj_act (k a : ℝ) (h : Wash g r A) (hf : Continuous f) :
    proj p k a (act g f) = act g (proj p k a f) := by
  unfold proj TierBudgets.px
  rw [act_smul, act_complex h hf, band_act p _ _ h ((ofRealVec ℂ).continuous.comp hf)]

variable {p}

lemma read_act (s : Setting p) (k : ℝ) (h : Wash g r A) (hf : Continuous f) :
    read s k (act g f) = act g (read s k f) := by
  have hc := (ofRealVec ℂ).continuous.comp hf
  unfold Amp.read pin TierBudgets.px TierBudgets.py
  rw [act_smul, act_complex h hf, band_act p _ _ h hc,
    band_act p _ _ h (p.continuous_band _ _ hc)]

end Integral

end VorticityPreparation.LayerGeneration.Purify.Raw

end

end OAI.MathematicalPhysics.NavierStokes
