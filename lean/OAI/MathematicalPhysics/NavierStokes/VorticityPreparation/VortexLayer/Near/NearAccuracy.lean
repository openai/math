module

public import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
public import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.Analysis.Calculus.JointSpatial.ParametricInverse
public import OAI.Analysis.VectorCalculus.Identities


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology FastVector

namespace VorticityPreparation.VortexLayer.Near

section Basic

open scoped ContDiff

variable {G E ρ : ℝ}

lemma Small.E_one (hs : Small G E ρ) : 1 ≤ E := le_trans (by norm_num) hs.two

lemma Small.E_pos (hs : Small G E ρ) : 0 < E := zero_lt_one.trans_le hs.E_one

lemma Small.sqrt_le_E (hs : Small G E ρ) (hG : 1 ≤ G) :
    Real.sqrt ρ ≤ (E ^ 10)⁻¹ := by
  pay [hs.two, hs.pos, hs.le, hG]

lemma Small.sqrt_small (hs : Small G E ρ) (hG : 1 ≤ G) :
    Real.sqrt ρ ≤ 1 / 1024 := by
  pay [hs.sqrt_le_E hG, hs.two]

variable {p : Window} {I : Set ℝ} {M : ℝ}

section Offsets

variable (hp : WinBounds p I G M)
include hp

lemma point_box {t} (ht : t ∈ I) {x h : R3} {r} (hh : ‖h‖ ≤ r) :
    point p t x h ∈ box x p.B r :=
  box_mono_left (hp.span_pos ht) (hp.B_large _ ht)
    ((box_apply (hp.span_pos ht).ne' _).mpr hh)

omit hp in
lemma norm_segment {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : R3) :
    ‖θ • h‖ ≤ ‖h‖ := by
  rw [norm_smul, Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

theorem local_eq (hs : Small G E ρ) {t} (ht : t ∈ I) {x : R3} {g g' : R3 → GS}
    (heq : EqOn g g' (box x p.B (E ^ 10)⁻¹)) :
    p.near ρ E t g x = p.near ρ E t g' x := by
  apply setIntegral_congr_fun measurableSet_closedBall
  intro h hh
  rw [mem_closedBall, dist_zero_right] at hh
  have hh' := hh.trans (hs.sqrt_le_E hp.one)
  have havg : avg p t g x h = avg p t g' x h := setIntegral_congr_fun measurableSet_Icc
    fun _ hθ => congrArg _ (heq (point_box hp ht ((norm_segment hθ h).trans hh')))
  dsimp only [integrand]
  rw [havg, heq (point_box hp ht hh'), heq (center_mem_box.mpr (by positivity))]

end Offsets

/-- The offset correction matrix. For actual graphs `warp (row ...)`
is the inverse Jacobian in frame units. The operator uses an averaged
version of the matrix. -/
def warp (v : R3) : Mat 3 3 := 1 + outer ez v

lemma warp_apply (v h : R3) : warp v h = h + dot v h • ez := by
  rw [warp, add_apply, outer_apply]
  rfl

lemma norm_warp_sub (v : R3) : ‖warp v - 1‖ ≤ ‖v‖ := by
  rw [warp, add_sub_cancel_left]
  simpa using norm_outer_le ez v

lemma norm_warp (v : R3) : ‖warp v‖ ≤ 1 + ‖v‖ := by
  calc _ ≤ ‖(1 : Mat 3 3)‖ + ‖outer ez v‖ := norm_add_le _ _
       _ ≤ _ := add_le_add (by simp) (by simpa using norm_outer_le ez v)

lemma warp_upper {v : R3} (hv : ‖v‖ ≤ 1 / 2) (h) :
    ‖warp v h‖ ≤ 3 / 2 * ‖h‖ :=
  ((warp v).le_opNorm h).trans (mul_le_mul_of_nonneg_right
    ((norm_warp v).trans (by linarith)) (norm_nonneg _))

lemma finish_eq (p : Window) (t x h v) :
    finish p t x h v = point p t x (warp v h) := by rw [warp_apply]; rfl

section Offsets

variable (hp : WinBounds p I G M)
include hp

lemma observe_box {t} (ht : t ∈ I) (x : R3) {a : ℝ} (ha : |a| ≤ 1 / 2) :
    p.path t 1 x a ∈ box p.w p.B 7.5 :=
  box_mono (by linarith) (hp.path_bound ht (right_mem_Icc.mpr zero_le_one) x a)

lemma point_mem {t} (ht : t ∈ I) {x : R3} (hx : x ∈ box p.w p.B 7.5)
    {h : R3} (hh : ‖h‖ ≤ 1 / 2) :
    point p t x h ∈ p.dom := by
  apply hp.sub
  rw [show (8 : ℝ) = 7.5 + 1 / 2 by norm_num]
  exact box_trans hx (point_box hp ht hh)

lemma op_mem (hs : Small G E ρ) {t} (ht : t ∈ I) {x h : R3} (hx : x ∈ box p.w p.B 7.5)
    (hh : ‖h‖ ≤ Real.sqrt ρ) {v : R3} (hv : ‖v‖ ≤ 1 / 2) :
    x ∈ p.dom ∧ finish p t x h v ∈ p.dom := by
  refine ⟨hp.sub (box_mono (by norm_num) hx), ?_⟩
  rw [finish_eq]
  exact point_mem hp ht hx ((warp_upper hv h).trans
    (by linarith [hh.trans (hs.sqrt_small hp.one)]))

end Offsets

lemma abs_height (p : Window) (t u) : |height p t u| ≤ 1 / 4 := by
  rw [height, neg_div]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left ..)⟩

lemma row_den_pos (v : R3) : 0 < max 1 (4 * ‖v‖) + v 2 := by
  have h : -(v 2) ≤ ‖v‖ := (neg_le_abs _).trans (PiLp.norm_apply_le v 2)
  linarith [le_max_left (1 : ℝ) (4 * ‖v‖), le_max_right (1 : ℝ) (4 * ‖v‖)]

lemma norm_rowMap (v : R3) : ‖rowMap v‖ ≤ 1 / 3 := by
  rw [rowMap, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (row_den_pos v).le,
    inv_mul_le_iff₀ (row_den_pos v)]
  have h : -(v 2) ≤ ‖v‖ := (neg_le_abs _).trans (PiLp.norm_apply_le v 2)
  linarith [le_max_right (1 : ℝ) (4 * ‖v‖)]

lemma continuous_rowMap : Continuous rowMap :=
  ((((continuous_const.max (continuous_const.mul continuous_norm)).add
      (EuclideanSpace.proj 2).continuous).inv₀ (fun v => (row_den_pos v).ne')).neg).smul
    continuous_id

lemma norm_row (p : Window) (t u) : ‖row p t u‖ ≤ 1 / 3 := norm_rowMap _

lemma norm_avg (p : Window) (t g x h) : ‖avg p t g x h‖ ≤ 1 / 3 := by
  unfold avg
  apply (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
    (fun _ _ => norm_row ..)).trans
  simp

section Continuity

variable {P : Type*} [TopologicalSpace P] {S : Set P}

lemma kernel_eq (E r y) :
    kernel E r y = kernelTail lerayKernel r (delta E r) y := rfl

lemma continuous_kernel [KernelTheory] {r : P → ℝ} (hr : ∀ q ∈ S, 0 < r q)
    (hc : ContinuousOn r S) {y : P → R3} (hy : ContinuousOn y S) :
    ContinuousOn (fun q => kernel E (r q) (y q)) S := by
  have hi := hc.inv₀ (fun q h => (hr q h).ne')
  have hi3 := (hc.pow 3).inv₀ (fun q h => pow_ne_zero _ (hr q h).ne')
  have h := ((lerayKernel_bound (𝕜 := ℝ)).tail_smooth 1 (Real.exp (-(10 * E ^ 2))))
    |>.continuous.comp_continuousOn (hi.smul hy)
  apply (hi3.smul h).congr
  intro q hq
  change kernel E (r q) (y q) = ((r q) ^ 3)⁻¹ •
    kernelTail lerayKernel 1 _ ((r q)⁻¹ • y q)
  rw [← lerayTail_scale (hr q hq), mul_one]
  rfl

lemma action_cont {K A : P → Mat 3 3} {m w : P → R3}
    (hK : ContinuousOn K S) (hA : ContinuousOn A S)
    (hm : ContinuousOn m S) (hw : ContinuousOn w S) :
    ContinuousOn (fun q => action (K q) (A q) (m q) (w q)) S :=
  (hK.clm_apply hm).prodMk
    (hK.clm_comp (((crossCLM ℝ).continuous.comp_continuousOn hw).clm_comp hA))

variable (hp : WinBounds p I G M)
include hp

lemma col_inv {t x} (ht : t ∈ I) (hx : x ∈ p.dom) : (p.col t x).IsInvertible := by
  rw [mat_isInvertible, p.det_col hp.toIsChart ht hx]
  exact (hp.scales _ ht).k_pos.ne'

lemma col_inv_cx : SpatialContDiffOn ∞ (fun t x => (p.col t x).inverse) (I ×ˢ p.dom) :=
  hp.col_cx.postcompAt _ fun _ _ h => (col_inv hp h.1 h.2).contDiffAt_map_inverse

variable {t : P → ℝ} (ht : ContinuousOn t S) (htm : MapsTo t S I)
include ht htm

lemma continuous_point {x h : P → R3} (hx : ContinuousOn x S) (hh : ContinuousOn h S) :
    ContinuousOn (fun q => point p (t q) (x q) (h q)) S :=
  hx.add ((continuous_vertScale.comp_continuousOn
    (hp.span_cont.comp ht htm)).clm_apply hh)

lemma continuous_row {u : P → GS} (hu : ContinuousOn u S) :
    ContinuousOn (fun q => row p (t q) (u q)) S :=
  continuous_rowMap.comp_continuousOn ((hp.factor_cont.comp ht htm).smul
    (GS.j.continuous.comp_continuousOn hu))

lemma response_cont [KernelTheory] (hρ : 0 < ρ)
    {x y : P → R3} (hx : ContinuousOn x S) (hy : ContinuousOn y S)
    (hmem : ∀ q ∈ S, x q ∈ p.dom ∧ y q ∈ p.dom)
    {u : P → GS} (hu : ContinuousOn u S) :
    ContinuousOn (fun q =>
      action (kernel E (ρ / p.R (t q)) (p.F (t q) (x q) - p.F (t q) (y q)))
        (p.col (t q) (x q)) (impulse p (t q) (y q) (u q)) (vort p (t q) (y q) (u q))) S := by
  have X : MapsTo (fun q => (t q, x q)) S (I ×ˢ p.dom) :=
    fun q h => ⟨htm h, (hmem q h).1⟩
  have Y : MapsTo (fun q => (t q, y q)) S (I ×ˢ p.dom) :=
    fun q h => ⟨htm h, (hmem q h).2⟩
  have hF := hp.smooth.continuousOn
  have hA := hp.col_cx.continuousOn
  have hm := hp.m_cont.comp ht htm
  have hI := (col_inv_cx hp).continuousOn.comp (ht.prodMk hy) Y
  apply action_cont
  · exact continuous_kernel (fun _ h => div_pos hρ (hp.R_pos (htm h)))
      (continuousOn_const.div (hp.R_cont.comp ht htm) (fun _ h => (hp.R_pos (htm h)).ne'))
      ((hF.comp (ht.prodMk hx) X).sub (hF.comp (ht.prodMk hy) Y))
  · exact hA.comp (ht.prodMk hx) X
  · exact hm.smul (((transpCLM ℝ).continuous.comp_continuousOn hI).clm_apply
      (GS.m.continuous.comp_continuousOn hu))
  · exact (hm.div (hp.k_cont.comp ht htm) (fun _ h => (hp.scales _ (htm h)).k_pos.ne')).smul
      ((hA.comp (ht.prodMk hy) Y).clm_apply (GS.w.continuous.comp_continuousOn hu))

variable {g : ℝ → R3 → GS} (hg : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
include hg

lemma continuous_avg {x h : P → R3} (hx : ContinuousOn x S) (hh : ContinuousOn h S) :
    ContinuousOn (fun q => avg p (t q) (g (t q)) (x q) (h q)) S := by
  let a (θ : ℝ) q := point p (t q) (x q) (θ • h q)
  have ht' : ContinuousOn (t ∘ Prod.snd) (Icc (0 : ℝ) 1 ×ˢ S) :=
    ht.comp continuousOn_snd (fun _ h => h.2)
  have ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) 1 ×ˢ S) :=
    continuous_point hp ht' (fun _ h => htm h.2)
      (hx.comp continuousOn_snd (fun _ h => h.2))
      (continuousOn_fst.smul (hh.comp continuousOn_snd (fun _ h => h.2)))
  have hu := hg.comp (ht'.prodMk ha) (fun _ h => ⟨htm h.2, trivial⟩)
  exact continuousOn_compact_integral
    (g := fun θ q => row p (t q) (g (t q) (a θ q)))
    isCompact_Icc (continuous_row hp ht' (fun _ h => htm h.2) hu)

lemma continuous_integrand [KernelTheory] (hs : Small G E ρ) {x h : P → R3}
    (hx : ContinuousOn x S) (hh : ContinuousOn h S) (hhb : ∀ q ∈ S, ‖h q‖ ≤ Real.sqrt ρ) :
    ContinuousOn (fun q => integrand p ρ E (t q) (g (t q)) (x q) (h q)) S := by
  have hx' := hg.comp (ht.prodMk hx) (fun _ h => ⟨htm h, trivial⟩)
  have ha : ContinuousOn (fun q => height p (t q) (g (t q) (x q))) S :=
    continuousOn_const.sup (continuousOn_const.inf
      ((hp.factor_cont.comp ht htm).neg.mul (GS.s.continuous.comp_continuousOn hx')))
  have hv := continuous_avg hp ht htm hg hx hh
  have h₀ := hp.path_cont 1 ht htm hx ha
  have h₁ := continuous_point hp ht htm h₀
    (hh.add ((((dotCLM ℝ).continuous.comp_continuousOn hv).clm_apply hh).smul
      (continuousOn_const (c := ez))))
  have hu := hg.comp (ht.prodMk (continuous_point hp ht htm hx hh))
    (fun _ h => ⟨htm h, trivial⟩)
  have hr := (EuclideanSpace.proj 2).continuous.comp_continuousOn
    (continuous_row hp ht htm hu)
  have hc := response_cont (E := E) hp ht htm hs.pos h₀ h₁
    (fun q h => op_mem hp hs (htm h)
      (observe_box hp (htm h) (x q) ((abs_height ..).trans (by norm_num)))
      (hhb q h) ((norm_avg ..).trans (by norm_num))) hu
  exact (hp.inv_b_cont.comp ht htm).smul
    (((hp.span_cont.comp ht htm).mul ((continuousOn_const (c := 1)).add hr)).smul hc)

omit ht htm in
theorem continuous_near [KernelTheory] (hs : Small G E ρ) :
    ContinuousOn (fun q => p.near ρ E q.1 (g q.1) q.2) (I ×ˢ univ) := by
  apply continuousOn_compact_integral
    (g := fun h (q : ℝ × R3) => integrand p ρ E q.1 (g q.1) q.2 h) (isCompact_closedBall ..)
  exact continuous_integrand hp continuousOn_snd.fst (fun _ h => h.2.1) hg hs
    continuousOn_snd.snd continuousOn_fst (fun _ h => by
      rw [← dist_zero_right]
      exact h.1)

omit ht htm hg in
theorem integrable_integrand [KernelTheory] (hs : Small G E ρ)
    {s} (hs' : s ∈ I) {f : R3 → GS} (hf : Continuous f) (x : R3) :
    IntegrableOn (integrand p ρ E s f x) (closedBall 0 (Real.sqrt ρ)) := by
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
  exact continuous_integrand hp continuousOn_const (fun _ _ => hs')
    (g := fun _ => f) (hf.comp_continuousOn continuousOn_snd)
    hs continuousOn_const continuousOn_id (fun _ h => by
      rw [← dist_zero_right]
      exact h)

end Continuity

end Basic

/-!
## Local geometry

We need two properties in the ball of offsets:

* For **actual** graph increments, the image in physical space
  is schlicht and covers a ball of radius `ρ/R`.
* For **arbitrary** state parameters (within bounds), physical
  distances have the expected lower bound.

In both cases we prove that, in axes coordinates based at the
observer, the map has derivative close to identity. The result is
`Offset.estimate`; see `separation`, `TrueOn.offset`,
`Offset.covers`, `TrueOn.pull_integral` for applications.

-/

section Geometry

variable {G E ρ : ℝ} {p : Window} {I : Set ℝ} {M t : ℝ} {x : R3}

@[simp] lemma point_zero (p : Window) (t x) : point p t x 0 = x := by simp [point]

lemma deriv_point (p : Window) (t x h) :
    HasFDerivAt (point p t x) (vertScale (p.span t)) h :=
  (vertScale _).hasFDerivAt.const_add x

lemma point_eq (hR : p.R t ≠ 0) (x h) :
    point p t x h = x + p.ax t ((p.R t)⁻¹ • h) := by
  simp [point, Window.span, Chart.ax, smul_smul, hR]

lemma jet_axis {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : R3 → Y} {k σ r A} {y z}
    (hz : y = x + p.ax t z)
    (hf : JetBoundAt k σ r (fun u => f (y + p.ax t u)) 0 A) :
    JetBoundAt k σ r (fun u => f (x + p.ax t u)) z A := by
  rw [show (0 : R3) = -z + z by simp] at hf
  convert hf.shift using 2
  simp [hz, add_assoc]

open scoped NNReal

/-- A family of source points given by a small-distortion vertical warp. -/
structure Offset (p : Window) (t ρ : ℝ) (x : R3) (y : R3 → R3) : Prop where
  base : x ∈ box p.w p.B 7.5
  zero : y 0 = x
  move : ∀ h, ‖h‖ ≤ Real.sqrt ρ →
    ∃ k, y h = point p t x k ∧ ‖k‖ ≤ 3 / 2 * ‖h‖
  deriv : ∀ h, ‖h‖ ≤ Real.sqrt ρ →
    ∃ v, ‖v‖ ≤ 1 / 2 ∧ HasFDerivAt y ((vertScale (p.span t)).comp (warp v)) h

variable {y : R3 → R3}

lemma offset_finish (hx : x ∈ box p.w p.B 7.5) {v : R3} (hv : ‖v‖ ≤ 1 / 2) :
    Offset p t ρ x (fun h => finish p t x h v) := by
  simp only [finish_eq]
  refine ⟨hx, by simp, fun h _ => ⟨_, rfl, warp_upper hv h⟩, fun h _ => ⟨v, hv, ?_⟩⟩
  exact (deriv_point ..).comp h (warp v).hasFDerivAt

section
variable (hp : WinBounds p I G M) (hs : Small G E ρ) (ht : t ∈ I)
include hp ht

lemma L_diff (hx : x ∈ box p.w p.B 7.5) {k} (hk : ‖k‖ ≤ 1 / 2) :
    ‖p.L t (point p t x k) - p.L t x‖ ≤ 16 * G ^ 3 * ((p.R t)⁻¹ * ‖k‖) := by
  have hR := hp.R_pos ht
  have hG := hp.one
  let s := closedBall (0 : R3) ((1 / 2) / p.R t)
  have hj : ∀ z ∈ s,
      JetBoundAt 1 2 (4 * G)⁻¹ (fun u => p.L t (x + p.ax t u)) z (4 * G ^ 2) := by
    intro z hz
    refine jet_axis (p := p) rfl (hp.jet_L ht ?_ 1)
    have hz' : ‖p.R t • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm, ← le_div_iff₀ hR]
      simpa [s] using hz
    simpa [point_eq hR.ne', smul_smul, hR.ne'] using point_mem hp ht hx hz'
  have he : ‖(p.R t)⁻¹ • k‖ = (p.R t)⁻¹ * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hk' : (p.R t)⁻¹ • k ∈ s := by
    unfold s
    rw [mem_closedBall, dist_zero_right, he]
    rw [div_eq_mul_inv, mul_comm (1 / 2)]
    gcongr
  have h := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hj z hz).smooth.differentiableAt (by simp))
    (fun z hz => (hj z hz).fderiv_le (by positivity) le_rfl)
    (mem_closedBall_self (by positivity)) hk'
  rw [map_zero, add_zero, sub_zero, he,
    show 4 * G ^ 2 / (4 * G)⁻¹ = 16 * G ^ 3 by rw [div_inv_eq_mul]; ring] at h
  rwa [point_eq hR.ne']

omit ht in
lemma Offset.x_mem (hy : Offset p t ρ x y) : x ∈ p.dom :=
  hp.sub (box_mono (by norm_num) hy.base)

include hs

omit ht in
lemma Offset.bounds (hy : Offset p t ρ x y) {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    ∃ k, y h = point p t x k ∧ ‖k‖ ≤ 3 / 2 * ‖h‖ ∧ ‖k‖ ≤ 1 / 2 := by
  obtain ⟨k, hk, hk'⟩ := hy.move h hh
  exact ⟨k, hk, hk', by pay [hk', hh, hs.sqrt_small hp.one]⟩

lemma Offset.mem (hy : Offset p t ρ x y) {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    y h ∈ p.dom := by
  obtain ⟨_, he, _, hk⟩ := hy.bounds hp hs hh
  rw [he]
  exact point_mem hp ht hy.base hk

def adjust (p : Window) (t : ℝ) (x : R3) : Mat 3 3 := p.R t • (p.L t x).inverse

lemma Offset.deriv_adjust (hy : Offset p t ρ x y) {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    ∃ A : Mat 3 3, HasFDerivAt (fun k => adjust p t x (p.F t (y k))) A h ∧ ‖A - 1‖ ≤ 3 / 4 := by
  obtain ⟨v, hv, hv'⟩ := hy.deriv h hh
  have hym := hy.mem hp hs ht hh
  have hx := hy.x_mem hp
  refine ⟨((p.L t x).inverse.comp (p.L t (y h))).comp (warp v), ?_, ?_⟩
  · convert! (adjust p t x).hasFDerivAt.comp h
      ((hp.diff ht hym).hasFDerivAt.comp h hv') using 1
    ext1 w
    simp [adjust, Chart.L, Chart.ax, Window.span]
  · have hj : ‖(p.L t x).inverse.comp (p.L t (y h)) - 1‖ ≤ 1 / 6 := by
      rw [show (1 : Mat 3 3) = (p.L t x).inverse.comp (p.L t x)
            from (hp.inv_L ht hx).inverse_comp_self.symm,
          ← ContinuousLinearMap.comp_sub]
      apply (ContinuousLinearMap.opNorm_comp_le ..).trans
      obtain ⟨k, he, hk, h1⟩ := hy.bounds hp hs hh
      rw [he]
      pay [hp.norm_inverse_L ht hx, L_diff hp ht hy.base h1, hk, hh, hp.R_one _ ht,
        hs.le, hs.two, hp.one, hs.pos]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (warp v) _).trans
    calc _ ≤ (1 : ℝ) / 6 * (3 / 2) + 1 / 2 := by
               apply add_le_add _ ((norm_warp_sub v).trans hv)
               have he := ContinuousLinearMap.opNorm_comp_le
                 ((p.L t x).inverse.comp (p.L t (y h)) - 1) (warp v)
               rw [ContinuousLinearMap.sub_comp] at he
               refine he.trans (mul_le_mul hj ?_ (norm_nonneg _) (by norm_num))
               linarith [norm_warp v]
         _ ≤ _ := by norm_num

lemma Offset.estimate (hy : Offset p t ρ x y) :
    InverseEstimate (fun h => p.F t (y h)) (closedBall 0 (Real.sqrt ρ))
      (p.R t * (40 * G ^ 4)) := by
  have hR := hp.R_pos ht
  have hx := hy.x_mem hp
  apply InverseEstimate.of_close (convex_closedBall ..) (adjust p t x)
  · intro a b he
    exact (hp.inv_L ht hx).inverse.injective (smul_right_injective _ hR.ne' he)
  · rw [adjust, norm_smul, Real.norm_of_nonneg hR.le]
    calc
      _ ≤ 4 * (p.R t * (10 * G ^ 4)) := by gcongr; exact hp.norm_inverse_L ht hx
      _ = _ := by ring
  · exact fun h hh => hy.deriv_adjust hp hs ht (mem_closedBall_zero_iff.mp hh)

/-- Physical distance estimate for the extended coefficient formula. -/
lemma separation (hx : x ∈ box p.w p.B 7.5) {v : R3} (hv : ‖v‖ ≤ 1 / 2)
    {h : R3} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    ‖h‖ ≤ p.R t * (40 * G ^ 4) * ‖p.F t x - p.F t (finish p t x h v)‖ := by
  have ho := offset_finish (t := t) (ρ := ρ) hx hv
  simpa [finish_eq] using (ho.estimate hp hs ht).lower (x' := h)
    (mem_closedBall_self (Real.sqrt_nonneg ρ)) (by simpa using hh)

lemma Offset.covers (hy : Offset p t ρ x y) :
    SurjOn (fun h => p.F t (y h)) (closedBall 0 (Real.sqrt ρ))
      (closedBall (p.F t x) (ρ / p.R t)) := by
  intro z hz
  refine (hy.estimate hp hs ht).cover .rfl ?_
  rw [hy.zero]
  pay [hp.R_pos ht, mem_closedBall.mp hz, hp.one, hs.le, hs.two, hs.pos]

end

lemma det_warp (v : R3) : (warp v).det = 1 + v 2 := by
  rw [← det_transp, warp, transp_add,
    transp_one, transp_outer]
  simpa [mat_det_one, adjug_one, ez] using det_add_col 1 2 v 1

lemma warp_den_pos {v : R3} (hv : ‖v‖ ≤ 1 / 2) : 0 < 1 + v 2 := by
  have h : -(v 2) ≤ ‖v‖ := (neg_le_abs _).trans (PiLp.norm_apply_le v 2)
  linarith

lemma rowMap_small {v : R3} (hv : ‖v‖ ≤ 1 / 4) :
    rowMap v = (-(1 + v 2)⁻¹) • v := by
  rw [rowMap, max_eq_left (by linarith)]

lemma inv_warp {v : R3} (hv : ‖v‖ ≤ 1 / 4) : (warp v).inverse = warp (rowMap v) := by
  have hv' := (warp_den_pos (hv.trans (by norm_num))).ne'
  have hi : (warp v).IsInvertible := mat_isInvertible.mpr (by rwa [det_warp])
  ext1 h
  apply hi.injective
  rw [hi.self_apply_inverse, warp_apply, warp_apply, dot_add_right, dot_smul_right,
    show dot v ez = v 2 from dot_unitVec_right v 2, add_assoc, ← add_smul]
  have hc : dot (rowMap v) h + (dot v h + dot (rowMap v) h * v 2) = 0 := by
    rw [rowMap_small hv, dot_smul_left]
    field_simp
    ring
  rw [hc, zero_smul, add_zero]

/-- Flat source obtained from a graph-space offset. -/
def flatAt (p : Window) (t : ℝ) (g : R3 → GS) (x h : R3) : R3 :=
  let z := point p t x h
  p.flat t z (g z)

@[simp] lemma flatAt_zero (p : Window) (t g x) :
    flatAt p t g x 0 = p.flat t x (g x) := by simp [flatAt]

lemma height_small {u} (hu : |p.shift t u| ≤ 1 / 4) :
    height p t u = p.shift t u := by
  rw [height, min_eq_right (abs_le.mp hu).2, neg_div, max_eq_right (abs_le.mp hu).1]

lemma J_eq (u : GS) (hf : p.fast = false) :
    p.J t u = warp (p.factor t • GS.j u) := by
  ext1 h
  rw [warp_apply]
  simp [Frame.J, hf, Window.factor, outer_apply, dot_smul_left, smul_smul]

section

variable {m ω : R3 → R3} {g : R3 → GS}
  (hp : WinBounds p I G M) (hs : Small G E ρ) (ht : t ∈ I)
  (hg : TrueOn p.toFrame t m ω g (box p.w p.B 4))
  (hx : x ∈ box p.w p.B 3)

include hp ht hs hx

lemma true_mem {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    point p t x h ∈ box p.w p.B 4 :=
  box_mono (by linarith [hs.sqrt_small hp.one])
    (box_trans hx (point_box hp ht hh))

namespace TrueOn
include hg

omit hs in
lemma flat_start :
    p.flat t x (g x) = p.path t 1 x (height p t (g x)) := by
  rw [← p.arg_eq (hp.B_pos_of_mem ht) t hx, Window.arg, height_small]
  cases hf : p.fast
  · simp only [Window.shift, Window.factor, hf, Bool.false_eq_true, ↓reduceIte, neg_mul,
      abs_neg, abs_mul, abs_inv, abs_of_pos (hp.scales _ ht).c_pos]
    rw [inv_mul_le_iff₀ (hp.scales _ ht).c_pos, ← mul_div_assoc, mul_one]
    exact hg.s_le hf x (box_mono (by norm_num) hx)
  · norm_num [Window.shift, Window.factor, hf]

lemma deriv_flatAt {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    HasFDerivAt (flatAt p t g x)
      ((vertScale (p.span t)).comp (warp (row p t (g (point p t x h))))) h := by
  cases hf : p.fast
  · have hm := true_mem hp hs ht hx hh
    obtain ⟨A, hA, hA'⟩ := hg.deriv _ hm
    have hc := (hp.scales _ ht).c_pos
    have hj := hg.j_le hf _ hm
    convert! hA.comp _ (deriv_point ..) using 1
    ext1 w
    specialize hA' w
    rw [J_eq _ hf, inv_warp, show p.k t = p.span t by simp [hf, Frame.k, Window.span]] at hA'
    · exact hA'.symm
    · simp [Window.factor, hf, norm_smul, abs_of_pos hc, inv_mul_le_iff₀ hc]
      linarith
  · rw [show flatAt p t g x = point p t x by ext1; simp [flatAt, Frame.flat, hf]]
    convert! deriv_point p t x h using 1
    ext1 w
    simp [warp_apply, row, rowMap, Window.factor, hf]

end TrueOn
end

lemma segment_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f f' : ℝ → Y} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Icc (0 : ℝ) 1)) :
    f 1 = f 0 + ∫ t in Icc (0 : ℝ) 1, f' t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa [uIcc_of_le zero_le_one] using hf), add_sub_cancel]
  exact hc.intervalIntegrable_of_Icc zero_le_one

namespace TrueOn
variable {m ω : R3 → R3} {g : R3 → GS}
  (hp : WinBounds p I G M) (hs : Small G E ρ) (ht : t ∈ I)
  (hg : TrueOn p.toFrame t m ω g (box p.w p.B 4))
  (hx : x ∈ box p.w p.B 3)

include hp ht hs hx hg

lemma finish_actual {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    flatAt p t g x h = finish p t (p.flat t x (g x)) h (avg p t g x h) := by
  let v := fun θ : ℝ => row p t (g (point p t x (θ • h)))
  have hm (θ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖θ • h‖ ≤ Real.sqrt ρ :=
    (norm_segment hθ h).trans hh
  have hv : ContinuousOn v (Icc 0 1) :=
    continuous_rowMap.comp_continuousOn <| (continuousOn_const (c := p.factor t)).smul <|
      GS.j.continuous.comp_continuousOn <| hg.cont.comp
        (Continuous.continuousOn (by unfold point; fun_prop))
        (fun θ hθ => true_mem hp hs ht hx (hm θ hθ))
  let V := vertScale (p.span t)
  let L := V.comp (((dotCLM ℝ).flip h).smulRight ez)
  have hL : ContinuousOn (fun θ => L (v θ)) (Icc 0 1) := L.continuous.comp_continuousOn hv
  have hd : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => flatAt p t g x (s • h))
      (V h + L (v θ)) θ := by
    intro θ hθ
    rw [show V h + L (v θ) = V (warp (v θ) h) by rw [warp_apply, map_add]; rfl]
    exact (hg.deriv_flatAt hp hs ht hx (hm θ hθ)).comp_hasDerivAt θ
      (by simpa using (hasDerivAt_id' θ).smul_const h)
  have he := segment_ftc hd (continuousOn_const.add hL)
  rw [one_smul, zero_smul, flatAt_zero,
    integral_add (integrable_const _) (hL.integrableOn_compact isCompact_Icc),
    L.integral_comp_comm (hv.integrableOn_compact isCompact_Icc)] at he
  rw [he, setIntegral_const, finish, point, map_add]
  rw [show volume.real (Icc (0 : ℝ) 1) = 1 by simp, one_smul]
  rfl

lemma offset : Offset p t ρ (p.flat t x (g x)) (flatAt p t g x) where
  base := by
    rw [hg.flat_start hp ht hx]
    exact observe_box hp ht x
      ((abs_height ..).trans (by norm_num))
  zero := flatAt_zero ..
  move h hh := by
    rw [hg.finish_actual hp hs ht hx hh, finish_eq]
    exact ⟨_, rfl, warp_upper ((norm_avg ..).trans (by norm_num)) _⟩
  deriv h hh := ⟨_, (norm_row ..).trans (by norm_num), hg.deriv_flatAt hp hs ht hx hh⟩

lemma flat_mem {h} (hh : ‖h‖ ≤ Real.sqrt ρ) : flatAt p t g x h ∈ p.dom :=
  (hg.offset hp hs ht hx).mem hp hs ht hh

/-- Local graph change of variables for integrands supported near the observer. -/
theorem pull_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : R3 → Y)
    (hf : ∀ z ∉ closedBall (p.F t (p.flat t x (g x))) (ρ / p.R t), f z = 0) :
    ∫ z, f z =
    ∫ h in closedBall 0 (Real.sqrt ρ),
      (p.span t * (1 + row p t (g (point p t x h)) 2)) • f (p.F t (flatAt p t g x h)) := by
  have ho := hg.offset hp hs ht hx
  let J (h) := (fderiv ℝ (p.F t) (flatAt p t g x h)).comp
    ((vertScale (p.span t)).comp (warp (row p t (g (point p t x h)))))
  have hJ (h : R3) (hh : h ∈ closedBall 0 (Real.sqrt ρ)) :
      HasFDerivAt (fun h => p.F t (flatAt p t g x h)) (J h) h := by
    rw [mem_closedBall, dist_zero_right] at hh
    exact (hp.diff ht (hg.flat_mem hp hs ht hx hh)).hasFDerivAt.comp h
      (hg.deriv_flatAt hp hs ht hx hh)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => hf z (fun hz' => hz (ho.covers hp hs ht hz'))),
    integral_image_eq_integral_abs_det_fderiv_smul _ measurableSet_closedBall
      (fun h hh => (hJ h hh).hasFDerivWithinAt) (ho.estimate hp hs ht).injOn]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro h hh
  rw [mem_closedBall, dist_zero_right] at hh
  simp only [J, det_comp_clm, det_vertScale, det_warp, hp.vol _ ht _ (hg.flat_mem hp hs ht hx hh),
    one_mul]
  rw [abs_of_pos (mul_pos (hp.span_pos ht)
    (warp_den_pos ((norm_row ..).trans (by norm_num))))]

end TrueOn

end Geometry

/-!
## Accuracy

On inputs satisfying the local graph relations,
the near operator computes the localized Biot–Savart velocity
and its derivative up to an exponentially small error in the
regularization parameter. Here the velocity and derivative are
measured in perturbation and frame units as in the graph equation.
See `TrueOn.accuracy`, with explicit threshold.

We first prove the identity for the difference between two radii
(the smaller radius is the regularization). There are two related
formulas:

1. The Biot–Savart difference is a smooth convolution against the
   impulse `m`, with kernel `K`.
2. Its derivative in a physical direction `v` equals the same
   convolution against `ω × v`.

Thus if the frame at the observer is `A`, we convolve against
`(m, ω × A)`. Performing the graph change of variables yields
the near operator formula exactly. The missing inner Biot–Savart
is easily bounded using one crude derivative.

We use global physical fields; no graph values outside the
observation patch are needed.

-/

variable {E r : ℝ} {m ω : R3 → R3}

lemma delta_pos (hr : 0 < r) : 0 < delta E r := mul_pos hr (Real.exp_pos _)

lemma delta_le (hr : 0 < r) : delta E r ≤ r :=
  mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

def physical (E r : ℝ) (m ω : R3 → R3) (A : Mat 3 3) (x y : R3) : Output :=
  action (kernel E r (x - y)) A (m y) (ω y)

section
variable [KernelTheory]

lemma kernel_far (hr : 0 < r) {x : R3} (hx : r < ‖x‖) :
    kernel E r x = 0 := by
  rw [kernel_eq]
  exact lerayKernel_bound.tail_far (delta_pos hr) (delta_le hr) (by linarith)

lemma physical_far (hr : 0 < r) {A x y} (hy : y ∉ closedBall x r) :
    physical E r m ω A x y = 0 := by
  rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
  rw [physical, kernel_far hr hy]
  rfl

lemma integrable_physical (hr : 0 < r) (hm : Continuous m) (hw : Continuous ω)
    (A x) : Integrable (physical E r m ω A x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuousOn_univ.mp
    exact action_cont
      (continuous_kernel (fun _ _ => hr) continuousOn_const
        (continuousOn_const.sub continuousOn_id))
      continuousOn_const hm.continuousOn hw.continuousOn
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
      (Function.support_subset_iff'.mpr (fun y hy => physical_far hr hy))

lemma diff_bs (hw : ContDiff ℝ 1 ω) (hr : 0 < r) : Differentiable ℝ (biotSavart r ω) :=
  (contDiff_biotSavart (k := 1) hw (.inl hr)).differentiable (by simp)

end

lemma physical_eq [ImpulseTheory] (hr : 0 < r)
    (hm : ContDiff ℝ 2 m) (hw : curl m = ω)
    (A x) :
    let u := biotSavart r ω - biotSavart (delta E r) ω
    ∫ y, physical E r m ω A x y = (u x, (fderiv ℝ u x).comp A) := by
  have hδ := delta_pos (E := E) hr
  have hw' : ContDiff ℝ 1 ω := hw ▸ (contDiff_curl hm) (by norm_num)
  have hd : coordDivergence ω = 0 := hw ▸ funext fun _ => coordDivergence_curl hm.contDiffAt
  have hi := integrable_physical (E := E) hr hm.continuous hw'.continuous A x
  dsimp only
  refine Prod.ext ?_ ?_
  · have he := biotSavart_tail_curl (hm.of_le (by decide)) (.inl hr) hδ
    rw [hw] at he
    rw [fst_integral hi, he, add_sub_cancel_left]
    simp only [physical, action, kernel_eq]
    rfl
  · rw [snd_integral hi]
    ext1 v
    rw [ContinuousLinearMap.integral_apply hi.snd, Prod.snd, ContinuousLinearMap.comp_apply,
      fderiv_biotSavart_tail_cross hw' hd (.inl hr) hδ]
    simp only [physical, action, ContinuousLinearMap.comp_apply,
      crossCLM_apply, kernel_eq, ofRealVec_real]
    rfl

variable {p : Window} {I : Set ℝ} {G M ρ t : ℝ} {g : R3 → GS} {x : R3}

private lemma integral_real {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure R3} (c : ℝ) (f : R3 → Y) :
    ∫ x, c • f x ∂μ = c • ∫ x, f x ∂μ :=
  integral_smul ..

namespace TrueOn
variable (hp : WinBounds p I G M) (hs : Small G E ρ) (ht : t ∈ I)
    (hg : TrueOn p.toFrame t m ω g (box p.w p.B 4)) (hx : x ∈ box p.w p.B 3)
include hp ht hg

lemma source_eq {z : R3} (hz : z ∈ box p.w p.B 4)
    {x₁} (he : p.flat t z (g z) = x₁) (h₁ : x₁ ∈ p.dom) :
    impulse p t x₁ (g z) = m (p.F t x₁) ∧ vort p t x₁ (g z) = ω (p.F t x₁) := by
  have hi := col_inv hp ht h₁
  have hit : (transp (p.col t x₁)).IsInvertible := by
    rwa [mat_isInvertible, det_transp, ← mat_isInvertible]
  have hm := (hp.scales _ ht).m_pos.ne'
  have hk := (hp.scales _ ht).k_pos.ne'
  rw [impulse, vort, hg.m_eq _ hz, hg.w_eq _ hz, he, Frame.pullM, Frame.pullW, transp_inverse,
    map_smul, hit.inverse_apply_self, smul_inv_smul₀ hm,
    map_smul, hi.self_apply_inverse, smul_smul,
    show (p.m t / p.k t) * (p.k t / p.m t) = 1 by field_simp, one_smul]
  exact ⟨rfl, rfl⟩

include hs hx

lemma integrand_eq {h} (hh : ‖h‖ ≤ Real.sqrt ρ) :
    integrand p ρ E t g x h =
      (p.b t)⁻¹ • (p.span t * (1 + row p t (g (point p t x h)) 2)) •
        physical E (ρ / p.R t) m ω (p.col t (p.flat t x (g x)))
          (p.F t (p.flat t x (g x))) (p.F t (flatAt p t g x h)) := by
  obtain ⟨hm, hω⟩ := hg.source_eq hp ht (true_mem hp hs ht hx hh)
    (x₁ := flatAt p t g x h) rfl (hg.flat_mem hp hs ht hx hh)
  simp only [integrand, ← hg.flat_start hp ht hx, ← hg.finish_actual hp hs ht hx hh,
    hm, hω, physical]

/-- Exact identity with inner truncation. -/
theorem near_exact [ImpulseTheory] (hm : ContDiff ℝ 2 m) (hw : curl m = ω) :
    p.near ρ E t g x =
      p.beta t (p.flat t x (g x)) (biotSavart (ρ / p.R t) ω)
        - p.beta t (p.flat t x (g x)) (biotSavart (delta E (ρ / p.R t)) ω) := by
  have hr := div_pos hs.pos (hp.R_pos ht)
  have hw' : ContDiff ℝ 1 ω := hw ▸ (contDiff_curl hm) (by norm_num)
  rw [← p.beta_sub _ _ (diff_bs hw' hr _) (diff_bs hw' (delta_pos hr) _)]
  simp only [Frame.beta]
  rw [← physical_eq hr hm hw, hg.pull_integral hp hs ht hx _ (fun _ => physical_far hr),
    ← integral_real]
  exact setIntegral_congr_fun measurableSet_closedBall
    (fun h hh => hg.integrand_eq hp hs ht hx (by simpa using hh))

end TrueOn

section

variable (hp : WinBounds p I G M) (hs : Small G E ρ) (ht : t ∈ I)
include hp ht

lemma norm_col (hx : x ∈ p.dom) : ‖p.col t x‖ ≤ G ^ 2 := by
  rw [p.col_eq (hp.R_pos ht).ne']
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (hp.scales _ ht).norm_down_one).trans
    (hp.norm_L ht hx)

lemma norm_beta (hx : x ∈ p.dom) {v : R3 → R3} {a}
    (hv : ‖v (p.F t x)‖ ≤ a) (hd : ‖fderiv ℝ v (p.F t x)‖ ≤ a) :
    ‖p.beta t x v‖ ≤ (p.b t)⁻¹ * (a * G ^ 2) := by
  have ha := (norm_nonneg _).trans hv
  have hb := inv_pos.mpr (hp.scales _ ht).b_pos
  simp only [Frame.beta, norm_smul, Real.norm_of_nonneg hb.le]
  apply mul_le_mul_of_nonneg_left _ hb.le
  refine max_le ?_ ?_
  · exact hv.trans (le_mul_of_one_le_right ha (one_le_pow₀ hp.one))
  · exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul hd (norm_col hp ht hx) (norm_nonneg _) ha)

include hs

lemma delta_tiny {C : ℝ} (hc : C ≤ E) :
    C * delta E (ρ / p.R t) * G ^ 2 ≤ Real.exp (-5 * E) := by
  unfold delta
  have he : Real.exp (-(10 * E ^ 2)) ≤ Real.exp (-5 * E) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.two])
  pay [hc, he, Real.exp_pos (-(10 * E ^ 2)), hs.two, hs.pos, hp.one, hs.le, hp.R_one _ ht]

theorem TrueOn.accuracy [ImpulseTheory]
    (hE : TailBS.C ≤ E) (hm : ContDiff ℝ 2 m) (hw : curl m = ω)
    {A : ℝ} (ha : ∀ y, ‖ω y‖ ≤ A ∧ ‖fderiv ℝ ω y‖ ≤ A)
    (hg : TrueOn p.toFrame t m ω g (box p.w p.B 4))
    (hx : x ∈ box p.w p.B 3) :
    ‖p.beta t (p.flat t x (g x)) (biotSavart (ρ / p.R t) ω) - p.near ρ E t g x‖ ≤
        Real.exp (-5 * E) * (A / p.b t) := by
  rw [hg.near_exact hp hs ht hx hm hw, sub_sub_cancel]
  have hA := (norm_nonneg _).trans (ha 0).1
  have hd := delta_pos (E := E) (div_pos hs.pos (hp.R_pos ht))
  have hw' : ContDiff ℝ 1 ω := hw ▸ (contDiff_curl hm) (by norm_num)
  obtain ⟨hv, hv'⟩ := TailBS.near_C1 (x := p.F t (p.flat t x (g x)))
    hd hw' (fun y _ => ha y)
  apply (norm_beta hp ht ((hg.offset hp hs ht hx).x_mem hp) hv hv').trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (delta_tiny hp hs ht hE)
    (div_nonneg hA (hp.scales _ ht).b_pos.le))
  exact le_of_eq (by ring)

end

end VorticityPreparation.VortexLayer.Near

end

end OAI.MathematicalPhysics.NavierStokes
