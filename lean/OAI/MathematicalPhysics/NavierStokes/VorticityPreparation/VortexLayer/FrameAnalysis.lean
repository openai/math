module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
import OAI.Analysis.NormEstimates.Triangle

/-!
# Physical-side inputs to frame propagation

To unwind we want to use label-frame estimates on actual physical
solutions. Two of the inputs we need for that are well-structured
launch data and control on a far-velocity splitting.

Here: common tools for both layer proofs (direct and full).
`Blueprint` constructs an exact planar launch. `Frame.beta_jet`,
`Split` and `Arena` help with the far-velocity term.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Set Filter
open scoped Topology FastVector ContDiff

/-! ## Planar launch

Common to direct and full layer preparation. In flat coordinates
take impulse `u dz`. Push through the chart and extend periodically.

* Covariance of curl for exact frame values; the nonzero entries are
  the two horizontal vorticity components and the vertical impulse.
* Chart axes to read off physical jet bounds, with the $R^{-2}$ gain.
-/

/-- Hypotheses for placing the vertical message `u`. -/
structure Blueprint (c : Chart) (I : Set ℝ) (G L t : ℝ) (S : Set R3)
    (u : R3 → ℝ) : Prop where
  chart : ChartBound c I G
  fits : ChartFits c I L
  mem : t ∈ I
  interior : c.Interior S
  support : Function.support u ⊆ S
  periodic : ZPer c.per u

namespace Blueprint

/-- The row acting on longitudinal covectors. -/
def verticalRow : Mat 3 3 →L[ℝ] R3 :=
  (ContinuousLinearMap.apply ℝ R3 ez).comp (transpCLM ℝ)

lemma row_norm : ‖verticalRow‖ ≤ 1 :=
  verticalRow.opNorm_le_bound zero_le_one fun A => by
    change ‖transp A ez‖ ≤ _
    simpa using (transp A).le_opNorm ez

def seed (c : Chart) (t : ℝ) (u : R3 → ℝ) (x : R3) : R3 :=
  u x • transp (fderiv ℝ (c.F t) x).inverse ez

/-- Initialize the physical impulse. -/
def init (c : Chart) (L t : ℝ) : (R3 → ℝ) →ₗ[ℝ] (R3 → R3) where
  toFun u := c.push L t (seed c t u)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, Chart.push]
    split <;> simp [seed, add_smul]
  map_smul' a u := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, Chart.push]
    split <;> simp [seed, mul_smul]

variable {c : Chart} {I : Set ℝ} {G L t : ℝ} {S : Set R3}
    {u : R3 → ℝ} {x y : R3}

private lemma vertical (d : ℝ) : transp (vertScale d) ez = d • ez := by
  ext i
  change mentry (transp _) i 2 = _
  rw [mentry_transp]
  simp [mentry, ez, eq_comm]

lemma curl_pull {F m : R3 → R3} (hF : ContDiffAt ℝ ∞ F x)
    (hD : (fderiv ℝ F x).det = 1) (hm : ContDiff ℝ 1 m) :
    curl (fun z => transp (fderiv ℝ F z) (m (F z))) x =
      (fderiv ℝ F x).inverse (curl m (F x)) := by
  have h := curl_pullOne (hF.of_le (by decide)) (hm.differentiable (by decide) _)
  unfold pullOne pullTwo at h
  rw [inverse_eq_adjug, hD, inv_one, one_smul]
  simpa only [ofRealMat_real, jacobian_eq_fderiv] using h

/-- Label curl of `u dz`. -/
def whirl (u : R3 → ℝ) (x : R3) : R3 :=
  !₂[partialDeriv 1 u x, -partialDeriv 0 u x, 0]

private lemma curl_flat (hu : DifferentiableAt ℝ u x) :
    curl (fun z => u z • ez) x = whirl u x := by
  have h (i) : partialDeriv i (fun z => u z • ez) x = partialDeriv i u x • ez :=
    partialDeriv_clm i (ContinuousLinearMap.toSpanSingleton ℝ ez) hu
  simp [curl, h, whirl]

/-- The depth gain from pushing a longitudinal covector. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.IsChart.seed_inv
    (h : IsChart c I)
    (ht : t ∈ I) (hx : x ∈ c.dom) :
    transp (fderiv ℝ (c.F t) x).inverse ez =
      (c.R t ^ 2)⁻¹ • transp (c.L t x).inverse ez := by
  rw [h.inverse_fderiv ht hx, transp_comp, ContinuousLinearMap.comp_apply,
    Chart.ax, ← transpCLM_apply (_ • _), map_smul, transpCLM_apply,
    smul_apply, vertical, smul_smul, map_smul]
  congr 1
  have := h.R_pos ht
  field_simp

variable (h : Blueprint c I G L t S u)
include h

lemma descends : c.Descends (seed c t u) := by
  intro x y hx hy hxy
  unfold seed
  rw [← hxy.eq h.periodic,
    (h.chart.descends_F h.mem).fderiv h.chart.dom_open hx hy hxy]

lemma supported : c.Supported S (seed c t u) := by
  intro z _ hz
  have : u z = 0 := not_ne_iff.mp (fun hn => hz (h.support hn))
  rw [seed, this, zero_smul]

lemma inv_seed (hx : x ∈ c.dom) :
    transp (fderiv ℝ (c.F t) x).inverse ez =
      (c.R t ^ 2)⁻¹ • transp (c.L t x).inverse ez := h.chart.seed_inv h.mem hx

lemma per : IsPer L (init c L t u) :=
  h.fits.per_push h.mem h.descends

lemma outside (hy : y ∉ c.inside L t S) :
    init c L t u =ᶠ[𝓝 y] 0 :=
  h.fits.push_outside_space h.interior h.supported h.mem hy

lemma pull (hx : x ∈ c.dom) :
    transp (fderiv ℝ (c.F t) x) (init c L t u (c.F t x)) = u x • ez := by
  rw [show init c L t u (c.F t x) = _ from h.fits.push_F h.mem h.descends hx,
    seed, map_smul, ← ContinuousLinearMap.comp_apply, ← transp_comp,
    show (fderiv ℝ (c.F t) x).inverse.comp _ = 1 from
      (h.chart.inv_fderiv h.mem hx).inverse_comp_self,
    transp_one, one_apply_eq_self]

private lemma jet_covector (hx : x ∈ c.dom) (k : ℕ) :
    JetBoundAt k 2 ((4*G)⁻¹)
      (fun z => transp (fderiv ℝ (c.F t) (x + c.ax t z)).inverse ez)
      0 (‖(c.R t ^ 2)⁻¹‖ * (160 * G ^ 4)) := by
  have j := h.chart.jet_inverse_L h.mem hx k
  refine (JetBoundAt.const_smul ((c.R t ^ 2)⁻¹) (j.map_of_le_one verticalRow row_norm)).congr ?_
  exact (h.chart.eventually_dom t hx).mono fun _ hy => h.inv_seed hy

private lemma seed_jet
    (hy : c.LabelAt L t y x)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ (4*G)⁻¹) {A : ℝ} {k : ℕ}
    (hj : JetBoundAt k 2 r (fun z => u (x + c.ax t z)) 0 A) :
    JetBoundAt k 2 (r / (800*G^11)) (init c L t u) y
      (A * (‖(c.R t ^ 2)⁻¹‖ * (160 * G ^ 4))) := by
  refine h.fits.jet_push h.chart h.mem h.descends hy le_rfl hr (hr'.trans ?_)
    (hj.smul ((h.jet_covector hy.1 k).shrink hr'))
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num) h.chart.one)

lemma cx (hc : ContDiff ℝ ∞ u) :
    SpatialContDiffOn ∞ (fun s => init c L s u) (I ×ˢ univ) := by
  have b (s) (hs : s ∈ I) : Blueprint c I G L s S u := {h with mem := hs}
  refine h.fits.cx_push h.interior le_rfl (f := fun s => seed c s u) ?_
    (fun s hs => (b s hs).descends) (fun s hs => (b s hs).supported)
  exact (cxOn_space fun _ _ _ => hc.contDiffAt).smul
    (h.fits.cx_inverse_fderiv.postcomp _ verticalRow.contDiff)

lemma smooth (hc : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (init c L t u) :=
  (h.cx hc).contDiff h.mem

/-- Global Gevrey jet for the impulse. -/
lemma jet {k A} (hr : 4*G ≤ c.R t)
    (hj : DJetOn k ((c.R t ^ 3)⁻¹) u univ A) :
    JetBoundOn k 2 ((c.R t)⁻¹ / (800*G^11)) (init c L t u) univ
      (A * (‖(c.R t ^ 2)⁻¹‖ * (160 * G ^ 4))) := by
  have := h.chart.one
  have rp := h.chart.R_pos h.mem
  intro y _
  by_cases hy : y ∈ c.inside L t S
  · obtain ⟨x, _, hx⟩ := hy
    refine h.seed_jet hx (by positivity) (by gcongr) ?_
    have j := hj x trivial
    rw [DJetAt, ← smul_zero (c.R t)] at j
    simpa only [map_smul, Chart.ax, smul_apply] using
      (j.precomp_smul rp.le (mul_inv_cancel₀ rp.ne').le).mono
        le_rfl (show (1 : ℝ) ≤ 2 by norm_num) le_rfl
  · have := (hj 0 trivial).nonneg
    exact (JetBoundAt.zero.congr (h.outside hy)).weaken (by positivity)

omit h in
/-- Recover the exact desired label state after the push. -/
lemma state {F : Frame} (h : Blueprint F.toChart I G L t S u)
    (hf : F.fast = false) (hu : Differentiable ℝ u)
    (hc : ContDiff ℝ 1 (init F.toChart L t u)) (hx : x ∈ F.dom) :
    F.state t x (init F.toChart L t u (F.F t x)) (curl (init F.toChart L t u) (F.F t x)) 0 0 =
      GS.pack (u x • ez) (whirl u x) 0 0 := by
  have col : F.col t x = (fderiv ℝ (F.F t) x).comp (vertScale (F.k t)) := rfl
  have km : F.m t = F.k t := by simp [Frame.m, Frame.k, hf]
  have kn : F.k t ≠ 0 := by
    simp only [Frame.k, hf, Bool.false_eq_true, ↓reduceIte]
    exact inv_ne_zero (pow_ne_zero _ (h.chart.R_pos h.mem).ne')
  have hm : F.pullM t x (init F.toChart L t u (F.F t x)) = u x • ez := by
    rw [Frame.pullM, km, col, transp_comp, ContinuousLinearMap.comp_apply,
      h.pull hx, map_smul, vertical, smul_comm (u x), inv_smul_smul₀ kn]
  have hw : F.pullW t x (curl (init F.toChart L t u) (F.F t x)) = whirl u x := by
    have hJ := h.chart.inv_fderiv h.mem hx
    have hi := hJ.comp (mat_isInvertible.mpr ((det_vertScale _).trans_ne kn))
    have he : vertScale (F.k t) (whirl u x) = whirl u x := by
      ext i
      fin_cases i <;> simp [whirl]
    rw [Frame.pullW, km, col, div_self kn, one_smul, hi.inverse_apply_eq,
      ContinuousLinearMap.comp_apply, he, ← hJ.inverse_apply_eq,
      ← curl_pull (h.chart.smooth.smooth ⟨h.mem, hx⟩) (h.chart.vol _ h.mem _ hx) hc,
      ← curl_flat (hu x)]
    exact curl_op.congr ((h.chart.dom_open.eventually_mem hx).mono
      fun _ hz => h.pull hz)
  rw [Frame.state, hm, hw, mul_zero, map_zero, smul_zero]

end Blueprint

/-! ## Far velocity

We use the graph propagation theorem with the far (including
incident) velocity as *data*. When handling actual solutions we
need not only far-velocity bounds, but Gevrey bounds for the
resulting data. In the label frame we measure both the velocity
and its frame derivative (`Frame.beta`) on natural axes — unit
transverse length together with longitude scale $R^{-3}$.

This file has tools common to the two routes (direct launch; full
preparation). In particular:

* Gevrey transfer to label axes.
* Regularity, identities. Exponential accuracy lets us omit a tiny
  velocity defect from the splitting.

We use `PotentialTheory.BiotSavart.TailBS.jetNorm` for the physical-space estimate itself:
after removing the local kernel we have a bound by sup of
impulse, with radius slightly smaller than the splitting scale.
-/

namespace Frame

variable (f : Frame) {I : Set ℝ} {K t : ℝ} {x : R3}

/-- The frame derivative here is just the derivative in the label axes
with the last column scaled by `s`. -/
private lemma beta_eq (hc : IsChart f.toChart I)
    (ht : t ∈ I) (hx : x ∈ f.dom)
    {v : R3 → R3} (hv : ContDiffAt ℝ 1 v (f.F t x)) :
    let q := fun y => x + vertScale ((f.R t ^ 3)⁻¹) y
    let w := fun y => v (f.F t (q y))
    let s := f.R t ^ 3 * f.k t
    (fun y => f.beta t (q y) v) =ᶠ[𝓝 0]
      (fun y => (f.b t)⁻¹ • (w y, (fderiv ℝ w y).comp (vertScale s))) := by
  intro q w s
  have hq : Tendsto q (𝓝 0) (𝓝 x) := by
    have : Continuous q := continuous_const.add (vertScale _).continuous
    simpa [q] using this.tendsto 0
  have hg := (hc.diff ht hx).continuousAt.tendsto.comp hq
  filter_upwards [hq.eventually (hc.dom_open.mem_nhds hx),
    hg.eventually (hv.eventually (by simp))] with y hy hv'
  have hF := (hc.diff ht hy).hasFDerivAt.comp y ((vertScale _).hasFDerivAt.const_add x)
  have he := ((hv'.differentiableAt one_ne_zero).hasFDerivAt.comp y hF).fderiv
  have eq : (f.R t ^ 3)⁻¹ * s = f.k t :=
    inv_mul_cancel_left₀ (pow_ne_zero _ (hc.R_pos ht).ne') _
  change fderiv ℝ w y = _ at he
  rw [he, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, vertScale_comp, eq]
  rfl

/-- Gevrey jet of the label pullback of velocity + frame derivative. -/
lemma beta_jet (hc : ChartBound f.toChart I K)
    {σ : ℝ} (hσ : 2 ≤ σ) (ht : t ∈ I) (hx : x ∈ f.dom)
    {r} (hr : 0 < r) (hr' : r ≤ 1)
    {k A v} (hv : JetBoundAt (k+1) σ r v (f.F t x) A) :
    let d := (r * f.R t / K^2) / (2 : ℝ)^σ
    let s := f.R t ^ 3 * f.k t
    JetBoundAt k σ d
      (fun y => f.beta t (x + vertScale ((f.R t ^ 3)⁻¹) y) v)
      0 (|(f.b t)⁻¹| * (A + max 1 |s| * (A / d))) := by
  intro d s
  have hK := lt_of_lt_of_le zero_lt_one hc.one
  have hR := hc.R_pos ht
  have hj := hc.jet_pull_vertScale ht hx hσ hr.le hr'
    (show 0 ≤ (f.R t ^ 3)⁻¹ by positivity) le_rfl hv
  have ha : d ≤ r * f.R t / K^2 :=
    div_le_self (by positivity) (Real.one_le_rpow (by norm_num) (by linarith only [hσ]))
  have hb := hj.fderiv_half (by positivity) (by linarith only [hσ])
  let P : (R3 →L[ℝ] R3) →L[ℝ] _ := ContinuousLinearMap.precomp R3 (vertScale s)
  have hcost : ‖P‖ ≤ max 1 |s| := (norm_precomp_le _ _).trans (norm_vertScale_le s)
  exact (((hj.shrink ha).order (Nat.le_succ k)).prodMk
    ((hb.map P).weaken (mul_le_mul_of_nonneg_right hcost hb.nonneg))).const_smul _
    |>.congr (f.beta_eq hc.toIsChart ht hx (hv.smooth.of_le (by simp)))

end Frame

namespace Split

/-- Outer Biot–Savart velocity. -/
def tail (L r : ℝ) (w : R3 → R3) :=
  biotSavart L w - biotSavart r w

lemma tail_smul (L r a : ℝ) (f : R3 → R3) :
    tail L r (a • f) = a • tail L r f := by
  rw [tail, biotSavart_smul, biotSavart_smul, ← smul_sub]; rfl

variable [KernelTheory] {L r : ℝ} {f g : R3 → R3}

lemma tail_sub (hl : 0 < L) (hr : 0 < r) (hf : Continuous f) (hg : Continuous g) :
    tail L r (f - g) = tail L r f - tail L r g := by
  rw [tail, biotSavart_sub hf hg (.inl hl), biotSavart_sub hf hg (.inl hr), sub_sub_sub_comm]
  rfl

/-- Far velocity: incident plus outer. -/
def far (L : ℝ) (r : ℝ → ℝ) (w v : ℝ → R3 → R3) (t : ℝ) :=
  v t + tail L (r t) (w t)

/-- Regularity to evaluate the splitting. -/
structure Valid (L : ℝ) (r : ℝ → ℝ) (w v : ℝ → R3 → R3) (I : Set ℝ) : Prop where
  pos : 0 < L
  radius : ∀ t ∈ I, 0 < r t
  continuousOn : ContinuousOn r I
  vort : SpatialContDiffOn 1 w (I ×ˢ univ)
  inc : SpatialContDiffOn 1 (fun u => v u.time) ((TimeR.time ⁻¹' I) ×ˢ univ)

namespace Valid

variable {r : ℝ → ℝ} {w v : ℝ → R3 → R3} {I : Set ℝ} (h : Valid L r w v I)
include h

private lemma near_cx : SpatialContDiffOn 1 (fun t => biotSavart (r t) (w t)) (I ×ˢ univ) :=
  SpatialContDiffOn.biotSavart_vary (n := 1) h.radius h.continuousOn h.vort

private lemma cx :
    SpatialContDiffOn 1 (fun u => far L r w v u.time) ((TimeR.time ⁻¹' I) ×ˢ univ) :=
  h.inc.add
    (((SpatialContDiffOn.biotSavart_vary (n := 1) (fun _ _ => h.pos) continuousOn_const h.vort).sub
    h.near_cx).param TimeR.time (TimeR.continuous_time.comp continuous_fst).continuousOn
      (fun _ hy => hy))

variable {q : Frame} {t : ℝ} (ht : t ∈ I)
include ht

lemma diff : Differentiable ℝ (far L r w v t) :=
  (h.cx.contDiff (t := TimeR.mk t) ht).differentiable one_ne_zero

lemma cont (hc : IsChart q.toChart I) {x} (hx : x ∈ q.dom) :
    ContinuousWithinAt (fun y => q.beta y.1 y.2 (far L r w v y.1))
      ((I ∩ Ici t) ×ˢ q.dom) (t, x) :=
  q.beta_cont_right hc h.cx ht hx

lemma secant {w' v'} (h' : Valid L r w' v' I) (a : ℝ) :
    a • (far L r w v t - far L r w' v' t) =
      a • (v t - v' t) + tail L (r t) (a • (w t - w' t)) := by
  rw [far, far, add_sub_add_comm, smul_add, tail_smul, tail_sub h.pos (h.radius _ ht)
    (h.vort.contDiff ht).continuous (h'.vort.contDiff ht).continuous]

lemma error {u H e} (eq : u = H + v t + e + biotSavart L (w t)) {x}
    (de : DifferentiableAt ℝ e (q.F t x)) :
    q.beta t x (u - H) -
      q.beta t x (biotSavart (r t) (w t)) - q.beta t x (far L r w v t) = q.beta t x e := by
  have du := h.diff ht
  have dn := (h.near_cx.contDiff ht).differentiable one_ne_zero
  have alg : u - H = e + far L r w v t + biotSavart (r t) (w t) := by
    rw [eq, far, tail]; abel
  rw [alg, q.beta_add _ _ (de.add (du _)) (dn _), add_sub_cancel_right,
    q.beta_add _ _ de (du _), add_sub_cancel_right]

end Valid
end Split

/-! ## Integration on the fundamental cube

For far comparison estimates. We're evaluating at points near
the origin and can restrict to this cube. Use an explicit
regularized weight, with logarithmically bounded mass, to take
out a sup in either pointwise or integral estimates.
-/

namespace Arena

open Metric _root_.MeasureTheory

def weight (r : ℝ) (o y : R3) : ℝ :=
  (max (dist o y) r ^ 3)⁻¹

lemma weight_nonneg (r : ℝ) (o y : R3) : 0 ≤ weight r o y := by
  unfold weight
  positivity

lemma weight_integral [RieszTheory] {L r : ℝ}
    (hr : 0 < r) (hL : r ≤ L) {o : R3} (ho : ‖o‖ ≤ L / 10) :
    IntegrableOn (weight r o) (perBox L) volume ∧
    ‖∫ y in perBox L, weight r o y‖ ≤
      shellC 3 * (((3 : ℕ) : ℝ)⁻¹ + Real.log (2 * L / r)) := by
  have hc : perBox L ⊆ closedBall o (2 * L) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le ..).trans ?_
    linarith [norm_le_of_mem_perBox_three (hr.le.trans hL) hy]
  have hi := RieszTheory.integrable_max_dist hr o (2 * L)
  refine ⟨hi.mono_set hc, ?_⟩
  have hm : MeasurableSet (perBox L : Set R3) := measurableSet_perBox _
  rw [Real.norm_of_nonneg (setIntegral_nonneg hm (fun y _ => weight_nonneg r o y)),
    ← RieszTheory.integral_max_dist hr (show r ≤ 2 * L by linarith) o]
  exact setIntegral_mono_set hi (Eventually.of_forall (weight_nonneg r o)) hc.eventuallyLE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma restrictCell {t C : ℝ} {K : ℝ → R3 → R3 →L[ℝ] E} (hk : RieszBound t C K)
    {r L : ℝ} (hr : 0 < r) (hL : r ≤ L) (m : R3 → R3) {o : R3} (ho : ‖o‖ ≤ L / 10) :
    (∫ y in perBox L, kernelTail K L r (o - y) (m y)) = kconv (kernelTail K L r) m o := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hy' : L / 2 ≤ ‖y‖ := by
    by_contra! h
    exact hy (ball_subset_perBox _ (by rwa [mem_ball, dist_zero_right]))
  have hout : 3 * L / 8 < ‖o - y‖ := by
    have h := norm_sub_le o (o - y)
    rw [sub_sub_cancel] at h
    linarith
  rw [hk.tail_far hr hL hout]
  rfl

end Arena
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
