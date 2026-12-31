module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.Scene
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.Calculus.JointSpatial.ParametricInverse
import OAI.Analysis.Calculus.JetBounds.Inverse
import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Derivative
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Pressure on the panel

The interior estimates and reach are from the Cartan method. Everything
outside is estimated all together: outer kernels are slow (huge prefactor
allowed), and by subtraction from the total field, with its sharp prior
bounds, we can give them an inexpensive quote.

The input is the pair price, including on neighboring panels within reach.
This also lets us comfortably use subtraction on an enlarged plot, needed
for conversion of Gevrey estimates, without any loss of radius.

The result is `Scene.pressure` at the end of this file, a self-velocity
price *including derivatives*. The inputs do **not** include derivatives
of the pair. Here by "pressure estimate" we mean a bound for the entire observed
velocity (the localized Biot–Savart output).
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

open Screen
variable {p : TierBudgets}

/-! ## Physical patch, in stretched coordinates

Budgeting the pose at a given time against a panel's marked stretches.
The placement is smooth uniformly in the stretches, so we can afford a
physical pressure patch slightly larger than all the marked columns.
Prepare for changing variables: injective placement, image covers.
Along the way, derive the estimates that keep a factor of the separation
in the jet bounds.
-/

namespace Scene
open LocalizedVorticity LocalizedVorticity.Lens
variable {l : Scene p} {t : ℝ} {X y : R3} {n : Panel p}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translate, difference: a gain proportional to the stretched displacement. -/
lemma shot_diff {q : Depth} {h : ℝ} {f : R3 → E} {w} {r A : ℝ}
    (hh : 0 < h) (hq : q.Ordered) (hr : 0 ≤ r)
    (hf : ∀ u ∈ segment ℝ 0 w, ContDiffAt ℝ ∞ f (y + lift h q u))
    (hd : ∀ u ∈ segment ℝ 0 w, Shot h q r (dev h q f) (y + lift h q u) A) :
    Shot h q r (fun z => f z - f (z + lift h q w)) y (A * ‖w‖) := by
  let g (u) := f (y + lift h q u)
  have hs (k : ℕ) (u) (hu : u ∈ segment ℝ 0 w) : ContDiffAt ℝ k g u :=
    ((hf u hu).of_le (by exact_mod_cast le_top)).comp u
      (contDiffAt_const.add (lift h q).contDiff.contDiffAt)
  intro k
  have hj : JetBoundOn k 2 r (fderiv ℝ g) (segment ℝ 0 w) A := by
    intro u hu
    have hz := hd u hu k
    rw [show (0 : R3) = -u + u by simp] at hz
    have ha := hz.shift
    simp only [map_add, map_neg, add_assoc, add_neg_cancel_left] at ha
    simpa only [dev_add hh hq] using ha
  have h := (djet_iff (hs k _ (right_mem_segment ..))
      (hs k _ (left_mem_segment ..))).mp
    (djet_mean_of_deriv (hs (k + 1)) hj hr)
  simpa [g, add_comm (lift _ _ w), ← add_assoc] using h.neg

namespace Now
variable (j : l.Now n t)

/-! ### A pressure patch -/

/-- In physical space, split pressure at this scale. -/
def scale := p.tierBudget 104000 * j.beam

/-- Radius in stretched coordinates. -/
def radius := p.tierBudget 105000 * j.beam

attribute [scoped trop_rule] scale.eq_1 radius.eq_1

def disk := ball (0 : R3) j.radius

/-- Placement from the patch. -/
def place (y w) := l.Φ t (y + j.lift w)

lemma place_zero (y) : j.place y 0 = l.Φ t y := by simp [place]

lemma disk_zero : (0 : R3) ∈ j.disk := mem_ball_self (by payfund [])

lemma disk_norm {w} (hw : w ∈ j.disk) : ‖w‖ ≤ j.radius := (mem_ball_zero_iff.mp hw).le

lemma disk_seg {w} (hw : w ∈ j.disk) : segment ℝ 0 w ⊆ j.disk :=
  (convex_ball _ _).segment_subset j.disk_zero hw

lemma jump {w} (hw : w ∈ j.disk) : Jump p l.o (j.lift w) :=
  j.snap.toSlot.patch_jump l.h_pos (by change ‖w‖ ≤ _ * j.beam; payfund [j.disk_norm hw])

/-- The stretched patch stays in the work domain. -/
def Inside (y : R3) := ∀ ⦃w⦄, w ∈ j.disk → y + j.lift w ∈ l.S.dom

def coreSize := p.tierBudget 104500 * j.beam
def core := closedBall (0 : R3) j.coreSize

attribute [scoped trop_rule] coreSize.eq_1

lemma core_disk : j.core ⊆ j.disk := closedBall_subset_ball (by payfund [])

def gap (w y) := l.Φ t y - j.place y w

namespace Inside
variable {j} (h : j.Inside y) {w : R3}
include h

lemma center : y ∈ l.S.dom := by simpa using h j.disk_zero

lemma has (hw : w ∈ j.disk) :
    HasFDerivAt (j.place y) (j.R (y + j.lift w)) w :=
  (l.has_Φ t (h hw)).comp (f := fun w => y + j.lift w)
    w (j.lift.hasFDerivAt.const_add y)

lemma smooth : ContDiffOn ℝ ∞ (j.place y) j.disk :=
  (l.regular.smooth_place l.F t).comp
    (f := fun w => y + j.lift w)
    (contDiffOn_const.add j.lift.contDiff.contDiffOn) (fun _ hw => h hw)

lemma shot_gap (hw : w ∈ j.disk) :
    j.Shot (geo p)⁻¹ (gap j w) y (geo p * ‖w‖) :=
  shot_diff l.h_pos j.ord (by payfund [])
    (fun _ hu => l.smooth_Φ t (h (j.disk_seg hw hu)))
    (fun _ hu => j.shot_R (h (j.disk_seg hw hu)))

lemma shot_gap_J (hw : w ∈ j.disk) :
    j.Shot ((geo p)⁻¹ / 4) (fun z => l.J t z - l.J t (z + j.lift w)) y
      (p.tierBudget 170200 * ‖w‖) :=
  shot_diff l.h_pos j.ord (by payfund []) (fun _ hu => l.smooth_J t (h (j.disk_seg hw hu)))
    (fun _ hu => ((j.shot_J (h (j.disk_seg hw hu))).dev_shot l.h_pos j.ord
      (by payfund [])).mono le_rfl (by payfund []))

lemma vary_R (hw : w ∈ j.disk) :
    ‖j.R (y + j.lift w) - j.R y‖ ≤ (p.tierBudget 102000)⁻¹ := by
  let s := (fun u => y + j.lift u) '' j.disk
  have hc : Convex ℝ s := by
    have c : Convex ℝ j.disk := convex_ball ..
    simpa only [image_image] using! (c.linear_image j.lift.toLinearMap).translate y
  have hs (z) (hz : z ∈ s) : j.Shot (geo p)⁻¹ j.R z (geo p) := by
    obtain ⟨u, hu, rfl⟩ := hz
    exact j.shot_R (h hu)
  refine (shot_lip hs l.h_pos j.ord
    (by payfund []) hc ⟨w, hw, rfl⟩ ⟨0, j.disk_zero, by simp⟩).trans ?_
  rw [add_sub_cancel_left, lower_lift l.h_pos j.ord]
  payfund [j.disk_norm hw]

private lemma estimates :
    InverseEstimate (j.place y) j.disk (p.tierBudget 102000) := by
  have hd := j.det_ne h.center
  have hn := (j.shot_inv_R h.center).norm_le
  have hl : Function.LeftInverse (j.R y) (j.R y).inverse := by
    intro v
    rw [← mul_apply_eq_comp, mat_mul_inverse hd]; rfl
  apply InverseEstimate.of_close (convex_ball ..) _ hl.injective (by payfund [hn])
  intro w hw
  refine ⟨(j.R y).inverse * j.R _, (j.R y).inverse.hasFDerivAt.comp w (h.has hw), ?_⟩
  rw [← mat_inverse_mul hd, ← mul_sub]
  refine (norm_mul_le ..).trans ?_
  payfund [h.vary_R hw, hn]

lemma separated (hw : w ∈ j.disk) : ‖w‖ ≤ p.tierBudget 102000 * ‖j.gap w y‖ := by
  simpa only [zero_sub, norm_neg, place_zero, gap] using h.estimates.lower j.disk_zero hw

lemma inj : InjOn (j.place y) j.disk := h.estimates.injOn

lemma core_cover : closedBall (l.Φ t y) j.scale ⊆ j.place y '' j.core := by
  intro z hz
  apply h.estimates.cover j.core_disk
  rw [place_zero]; payfund [mem_closedBall.mp hz]

/-- Extend a field on the placement image to a global smooth field. -/
private lemma extend {f : R3 → E} (hf : ContDiffOn ℝ ∞ f j.disk) :
    ∃ g : R3 → E, ContDiff ℝ ∞ g ∧ ∀ w ∈ j.core, g ∘ j.place y =ᶠ[𝓝 w] f := by
  have hc : j.coreSize < j.radius := by payfund []
  obtain ⟨s, hcs, hsd⟩ := exists_between hc
  obtain ⟨r, hcr, hrs⟩ := exists_between hcs
  have hr : 0 ≤ r := (show 0 ≤ j.coreSize by payfund []).trans hcr.le
  have hs : closedBall 0 s ⊆ j.disk := closedBall_subset_ball hsd
  have hd w (hw : w ∈ j.disk) : (fderiv ℝ (j.place y) w).IsInvertible := by
    rw [(h.has hw).fderiv]
    exact mat_isInvertible.mpr (j.det_ne (h hw))
  have hv : ContDiffOn ℝ ∞ (fun w => cutBall 0 r s w • f w) j.disk :=
    contDiff_cutBall.contDiffOn.smul hf
  obtain ⟨hg, he, -⟩ := contDiff_restrict_extend isOpen_ball (by simp) h.smooth hd hv
    (fun _ hw _ hw' he => by rw [h.inj hw hw' he])
    ((isCompact_closedBall ..).image_of_continuousOn (h.smooth.continuousOn.mono hs)).isClosed
    (image_mono hs) (fun w _ hw => ⟨w, tsupport_cutBall hr hrs
      (subset_closure (show cutBall 0 r s w ≠ 0 from left_ne_zero_of_smul hw)), rfl⟩)
  refine ⟨_, hg, fun w hw => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hcr hw)] with z hz
  rw [he (hs (ball_subset_closedBall (ball_subset_ball hrs.le hz)))]
  simp only [cutBall_one hrs (mem_ball.mp hz).le, one_smul]

end Inside

/-- Physical derivative of a column, on the covered patch. -/
def shear (v x : R3) : Mat 3 3 :=
  j.dev (fun u => l.J t u v) x * (j.R x).inverse

/-- Extend a column from the patch. -/
lemma Inside.column {j : l.Now n t} (h : j.Inside y) (v : R3) :
    ∃ g : R3 → R3, ContDiff ℝ ∞ g ∧ ∀ w ∈ j.core,
      g (j.place y w) = l.J t (y + j.lift w) v ∧
      fderiv ℝ g (j.place y w) = j.shear v (y + j.lift w) := by
  let f (u) := l.J t u v
  have hf (w) (hw : w ∈ j.disk) :
      ContDiffAt ℝ ∞ (fun w => f (y + j.lift w)) w :=
    ((l.smooth_J t (h hw)).clm_apply contDiffAt_const).comp w
      (contDiffAt_const.add j.lift.contDiff.contDiffAt)
  obtain ⟨g, hg, he⟩ := h.extend (fun _ hw => (hf _ hw).contDiffWithinAt)
  refine ⟨g, hg, fun w hw => ⟨(he w hw).self_of_nhds, ?_⟩⟩
  have hwd := j.core_disk hw
  have hd : j.dev f (y + j.lift w) = fderiv ℝ g (j.place y w) * j.R (y + j.lift w) :=
    (dev_add l.h_pos j.ord w).trans ((he w hw).fderiv_eq.symm.trans
      (((hg.differentiable (by simp) _).hasFDerivAt.comp w (h.has hwd)).fderiv))
  rw [shear, hd, mul_assoc, mat_mul_inverse (j.det_ne (h hwd)), mul_one]

lemma core_meas : MeasurableSet j.core := measurableSet_closedBall

variable {j}

/-- Change variables into the patch, including integrability. -/
lemma Inside.cv (h : j.Inside y) {f : R3 → E}
    (hi : Integrable f)
    (hs : ∀ z, j.scale < ‖l.Φ t y - z‖ → f z = 0)
    {g : R3 → E} (he : ∀ w ∈ j.core, g w = f (j.place y w)) :
    IntegrableOn g j.core ∧ ∫ z, f z = ∫ w in j.core, g w := by
  have hd := fun w (hw : w ∈ j.core) =>
    (h.has (j.core_disk hw)).hasFDerivWithinAt (s := j.core)
  have hj := h.inj.mono j.core_disk
  have he' (w) (hw : w ∈ j.core) :
      |(j.R (y + j.lift w)).det| • f (j.place y w) = g w := by
    have hdet : (j.R (y + j.lift w)).det = 1 :=
      (l.regular.det_R _ _ (h (j.core_disk hw)) j.ord).trans j.snap.view.det_axes
    rw [hdet, abs_one, one_smul, he w hw]
  constructor
  · exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      j.core_meas hd hj f).mp hi.integrableOn).congr_fun he' j.core_meas
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_image_eq_integral_abs_det_fderiv_smul volume j.core_meas hd hj f]
    · exact setIntegral_congr_fun j.core_meas he'
    · intro z hz
      exact hs z (by rw [← dist_eq_norm, dist_comm]; exact lt_of_not_ge (fun hu => hz (h.core_cover hu)))

end Now
end Scene

/-! ## Inner pressure and the Cartan derivative

We write the inner part exactly as an integral on the patch throughout
a panel, including its derivative. Using Cartan, differentiating costs
*pair* data (including cell curl) but no derivatives thereof. And no power
loss in anisotropy, thanks to the moving direction field transported by
the chart.
-/

namespace Scene
variable (l : Scene p) {t : ℝ} {y : R3} {n : Panel p}

lemma curl_C1 (ht : t ∈ l.I) : ContDiff ℝ 1 (curl (l.m t)) :=
  contDiff_curl (l.valid.reg.slice t ht).smooth (by decide)

/-- Biot–Savart pulled along placement. -/
def pull (t r : ℝ) := biotSavart r (curl (l.m t)) ∘ l.Φ t

lemma diff_pull [KernelTheory] (ht : t ∈ l.I) (hy : y ∈ l.S.dom) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (l.pull t r) y :=
  ((contDiff_biotSavart (k := 1) (l.curl_C1 ht) (.inl hr)).differentiable
    (by simp) _).comp y (l.has_Φ t hy).differentiableAt

variable {l}

lemma cartan (m Y : R3 → R3) (z : R3) :
    cartanTerm m Y z = cross (curl m z) (Y z) - transp (fderiv ℝ Y z) (m z) := by
  rw [cartanTerm, ofRealVec_real]
  congr 1
  ext i
  rw [← dot_unitVec_right (transp _ _), dot_transp]
  simp only [ofRealVec_real]
  rfl

lemma divg_trace (Y : R3 → R3) (z : R3) : coordDivergence Y z = mtrace (fderiv ℝ Y z) := rfl

namespace Now
variable (j : l.Now n t)

/-- The near part cuts out an exponentially small inner scale too (the dust). -/
def near := l.pull t j.scale - l.pull t (dust p)
-- Cache the real specialization with local normed-space instances.
private lemma kernel_bound [KernelTheory] :
    RieszBound 0 newtonC (lerayKernel : ℝ → R3 → Mat 3 3) :=
  lerayKernel_bound

def K : R3 → Mat 3 3 := kernelTail (lerayKernel : ℝ → R3 → Mat 3 3) j.scale (dust p)

/-- Integrand for velocity. -/
def atom (w y) :=
  j.K (j.gap w y) (l.m t (j.place y w))

/-- Cartan source of the differentiated velocity. -/
def truss (v x) :=
  l.unroll t x (cross (l.Z true t x) v) -
  transp (j.shear v x) (l.m t (l.Φ t x)) +
  mtrace (j.shear v x) • l.m t (l.Φ t x)

/-- Integrand for derivative. -/
def atomD (v w y) :=
  j.K (j.gap w y) (j.truss v (y + j.lift w)) +
    fderiv ℝ j.K (j.gap w y)
      ((l.J t y - l.J t (y + j.lift w)) v) (l.m t (j.place y w))

lemma scale_pos : 0 < j.scale := by payfund []
lemma dust_pos (p) : 0 < dust p := by payfund []
lemma dust_le : dust p ≤ j.scale := by payfund []

variable [ImpulseTheory]

lemma near_eq : j.near = kconv j.K (l.m t) ∘ l.Φ t := by
  unfold K
  rw [← TailBS.tail_eq (dust_pos p) j.scale_pos (l.C1 j.snap.time)]
  rfl

private lemma smooth : ContDiff ℝ ∞ (kconv j.K (l.m t)) :=
  (kernel_bound.fderiv_tail_conv (l.C1 j.snap.time).continuous
    (.inl j.scale_pos) (dust_pos p)).1

private lemma kernel_far {z} (hz : j.scale < ‖z‖) : j.K z = 0 := by
  rw [K, kernelTail, Pi.sub_apply,
    kernel_bound.far j.scale_pos (by linarith [j.scale_pos]),
    kernel_bound.far (dust_pos p) (by linarith [j.dust_le, j.scale_pos]), sub_self]

private lemma kernel_farD {z} (hz : j.scale < ‖z‖) : fderiv ℝ j.K z = 0 := by
  have he : j.K =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt (lt_mem_nhds hz)] with x hx
    exact j.kernel_far hx
  rw [he.fderiv_eq]; simp

variable {j}

lemma Inside.velocity (h : j.Inside y) :
    IntegrableOn (fun w => j.atom w y) j.core ∧
    j.near y = ∫ w in j.core, j.atom w y := by
  rw [j.near_eq, Function.comp_apply, kconv]
  let f (z) := j.K (l.Φ t y - z) (l.m t z)
  have hs (z) (hz : j.scale < ‖l.Φ t y - z‖) : f z = 0 := by unfold f; rw [j.kernel_far hz]; rfl
  have hc : Continuous f := ((kernel_bound.tail_smooth _ _).continuous.comp
    (continuous_const.sub continuous_id)).clm_apply (l.C1 j.snap.time).continuous
  refine h.cv (hc.integrable_of_hasCompactSupport ?_) hs (fun _ _ => rfl)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (l.Φ t y) j.scale) ?_
  intro z hz
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact le_of_not_gt fun hg => hz (hs _ hg)

lemma Inside.derivative (h : j.Inside y) (v) :
    IntegrableOn (fun w => j.atomD v w y) j.core ∧
    fderiv ℝ j.near y v = ∫ w in j.core, j.atomD v w y := by
  obtain ⟨g, hg, he⟩ := h.column v
  let f := lerayComm j.K (l.m t) (cartanTerm (l.m t) g) g
    (l.Φ t y) (l.J t y v)
  have hder : Integrable f ∧ fderiv ℝ (kconv j.K (l.m t)) (l.Φ t y) (l.J t y v)
      = ∫ z, f z :=
    fderiv_tail_cartan (l.C1 j.snap.time) (hg.of_le (by simp))
      (.inl j.scale_pos) (dust_pos p) _ _
  rw [j.near_eq, (((j.smooth.differentiable (by simp) _).hasFDerivAt).comp
    y (l.has_Φ t h.center)).fderiv, ContinuousLinearMap.comp_apply, hder.2]
  refine h.cv hder.1 ?_ ?_
  · intro z hz
    unfold f lerayComm
    rw [j.kernel_far hz, j.kernel_farD hz]; simp
  · intro w hw
    unfold f lerayComm
    rw [cartan, divg_trace, (he w hw).1, (he w hw).2, place,
      l.restore_cross t (h (j.core_disk hw)), atomD, sub_apply]; rfl

end Now
end Scene

/-! ### Quoting the physical kernel -/

class Purse (p : TierBudgets) : Prop where
  kernel : newtonC ≤ p.tierBudget 0
  shell : shellC 3 ≤ p.tierBudget 0
  tail : TailBS.C ≤ p.tierBudget 0
  trace : ‖mtraceCLM (n := 3) ℝ‖ ≤ p.tierBudget 0

lemma purses : ∀ᶠ p in funded, Purse p := by
  filter_upwards [pennies newtonC, pennies (shellC 3), pennies TailBS.C,
    pennies ‖mtraceCLM (n := 3) ℝ‖] with p a b c d
  exact ⟨a, b, c, d⟩

def width (p : TierBudgets) (w : R3) := max ‖w‖ (dust p)

@[scoped trop_rule]
lemma width_bounds (p) (w : R3) : Tropical.Trop.Trigger (width p w)
    (‖w‖ ≤ width p w ∧ dust p ≤ width p w) :=
  ⟨le_max_left .., le_max_right ..⟩

namespace Scene.Now
variable {l : Scene p} {t : ℝ} {X y w : R3} {n : Panel p} {j : l.Now n t}

namespace Inside

variable (h : j.Inside y)
include h

private lemma width_le (hw : w ∈ j.disk) :
    width p w / p.tierBudget 102100 ≤ max ‖j.gap w y‖ (dust p / 4) := by
  rw [div_le_iff₀ (p.pos _)]
  refine max_le ?_ ?_
  · payfund [h.separated hw, le_max_left ‖j.gap w y‖ (dust p / 4)]
  · payfund [le_max_right ‖j.gap w y‖ (dust p / 4)]

private lemma kernel_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : w ∈ j.disk) {f : R3 → E} {A}
    (hf : ∀ k, JetBoundAt k 2 (width p w / p.tierBudget 103000) f (j.gap w y) A) :
    j.Shot (p.tierBudget 103500)⁻¹ (fun z => f (j.gap w z)) y A := by
  intro k
  let g (u) := j.gap w (y + j.lift u)
  have hg := h.shot_gap hw k
  refine JetBoundAt.comp' (f := g) (s := width p w / p.tierBudget 103000)
    (by simpa [g] using hf k) hg.smooth ?_
  have hz : jetSeminorm k 2 (geo p)⁻¹ g 0 ≤ _ := hg.hle
  rw [show (p.tierBudget 103500)⁻¹ = (geo p / p.tierBudget 103500) * (geo p)⁻¹ by payfund []]
  refine (jetSeminorm_shrink (by payfund []) (by payfund [])).trans ?_
  payfund [hz, jetSeminorm_nonneg (k := k) (σ := 2) (r := (geo p)⁻¹) (f := g) (x := 0)]

variable [Purse p] [KernelTheory]

private lemma kernel_at (hw : w ∈ j.disk) (k) :
    JetBoundAt k 2 (width p w / p.tierBudget 102500) j.K (j.gap w y)
      (p.tierBudget 103000 / width p w ^ 3) := by
  refine ((kernel_bound.tail_jetNorm (.inr j.dust_le) _ _).shrink ?_).weaken ?_ <;>
    payfund [h.width_le hw, Purse.kernel (p := p), newtonC_pos]

lemma shot_K (hw : w ∈ j.disk) :
    j.Shot (p.tierBudget 103500)⁻¹ (fun z => j.K (j.gap w z)) y
      (p.tierBudget 103000 / width p w ^ 3) :=
  h.kernel_comp hw (fun k => (h.kernel_at hw k).shrink (by payfund []))

lemma shot_DK (hw : w ∈ j.disk) :
    j.Shot (p.tierBudget 103500)⁻¹ (fun z => fderiv ℝ j.K (j.gap w z)) y
      (p.tierBudget 103500 / width p w ^ 4) := by
  refine h.kernel_comp hw fun k => ?_
  have hk := (h.kernel_at hw (k + 1)).fderiv_quarter (by payfund [])
  exact (hk.shrink (by payfund [])).weaken (by payfund [])

end Inside

variable (j) [Purse p] [KernelTheory]

lemma integral_price {A} (hA : 0 ≤ A) :
    IntegrableOn (fun w => A / width p w ^ 3) j.core ∧
    ∫ w in j.core, A / width p w ^ 3 ≤ p.tierBudget 156000 * A := by
  have hd : dust p ≤ j.coreSize := by payfund []
  unfold core width
  simp_rw [← dist_zero_left, div_eq_mul_inv]
  refine ⟨(RieszTheory.integrable_max_dist (dust_pos p) _ _).const_mul A, ?_⟩
  rw [integral_const_mul, RieszTheory.integral_max_dist (dust_pos p) hd]
  have hu : Real.log (j.coreSize / dust p) ≤ p.tierBudget 155500 := by
    rw [Real.log_le_iff_le_exp (by payfund []), ← p.bond_eq]
    payfund []
  have hl := Real.log_nonneg ((one_le_div (dust_pos p)).mpr hd)
  payfund [hA, hu, hl, Purse.shell (p := p), shellC_pos (d := 3)]

/-- Absolute integration at fixed offset, with logarithmic loss. -/
lemma via_atoms {g : R3 → R3} {f : R3 → R3 → R3} {A} (hA : 0 ≤ A)
    (hf : ∀ y ∈ n.face X,
      IntegrableOn (fun w => f w y) j.core ∧ g y = ∫ w in j.core, f w y)
    (hq : ∀ w ∈ j.disk, n.Quote X (f w) (A / width p w ^ 3)) :
    n.Quote X g (p.tierBudget 156000 * A) := by
  obtain ⟨hi, hb⟩ := j.integral_price hA
  refine ((Panel.Quote.integral (fun y hy => (hf y hy).1) hi ?_).mono hb).congr
    (fun y hy => (hf y hy).2)
  filter_upwards [ae_restrict_mem j.core_meas] with w hw
  exact hq w (j.core_disk hw)

end Scene.Now

namespace Panel.Quote
variable {n : Panel p} {X : R3} {f : R3 → Mat 3 3} {A : ℝ}

lemma trace [Purse p] (h : n.Quote X f A) :
    n.Quote X (fun y => mtrace (f y)) (p.tierBudget 0 * A) :=
  h.map_le (mtraceCLM ℝ) Purse.trace

lemma columns (h : ∀ v : R3, ‖v‖ = 1 → n.Quote X (fun y => f y v) A) :
    n.Quote X f (3 * A) := by
  have he (i) : n.Quote X (fun y => outer (f y (unitVec i)) (unitVec i)) A :=
    ((h _ (norm_unitVec _)).bil (n.const X (unitVec i)) (outerCLM ℝ) norm_outerCLM_le).mono
      (by simp)
  exact (three he).congr fun _ _ => (sum_outer _).symm

end Panel.Quote

/-! ## Assembling the pressure estimate

Inner part from above by gauge algebra (on a probe, i.e. relative to
a particular center). Outer part by subtraction.

* `Probe.near`, `Probe.fderiv`: the price of the inner velocity.
* `shot_far`, `dusty`: crude far and dust bounds.
* `speed`: combined; uses the probe hypotheses in a small neighborhood
  to pay for an enlarged plot.
-/

namespace Scene
variable {l : Scene p} {t : ℝ} {X y : R3} {n : Panel p}

def PairPrice (l : Scene p) (n : Panel p) (t : ℝ) (X : R3) (H : ℝ) :=
  ∀ b, n.Quote X (l.Z b t) H

def SpeedPrice (l : Scene p) (n : Panel p) (t : ℝ) (X : R3) (T : ℝ) :=
  n.Quote X (l.selfVec t) T ∧ n.Quote X (fderiv ℝ (l.selfVec t)) T

/-- Unit of velocity. -/
def toll (p : TierBudgets) (H : ℝ) := p.E ^ (-27 : ℝ) * H / p.V
attribute [scoped trop_rule] toll.eq_1

namespace Now
variable (j : l.Now n t) {H : ℝ}

structure Probe (X : R3) (H : ℝ) : Prop where
  positive : 1 ≤ H
  region {y : R3} (hy : ‖y - X‖ ≤ 6) : j.Inside y
  price {w} (hw : w ∈ j.disk) : l.PairPrice n t (X + j.lift w) H

variable [FeeRule p]

lemma quote_Y (hd : ∀ y, ‖y - X‖ ≤ 6 → y ∈ l.S.dom) :
    n.Quote X (l.Y t) (p.tierBudget 227100 * j.β) :=
  (j.slow (by payfund []) (fun _ hy => j.snap.view.shot_Y l.h_pos (hd _ hy))).mono (by
    change _ * (j.β * _) ≤ _
    payfund [])

include j in
lemma quote_unroll (hd : ∀ y, ‖y - X‖ ≤ 6 → y ∈ l.S.dom) :
    n.Quote X (l.unroll t) (p.tierBudget 227200 * toll p 1) := by
  refine (((((j.quote_Y hd).csmul p.V).transp).csmul (p.a * l.s.h ^ 3)).mono
    (by payfund [])).congr ?_
  intro y _
  change _ = _ • transp (p.V • p.V⁻¹ • (l.J t y).inverse)
  rw [smul_smul, mul_inv_cancel₀ (by payfund []), one_smul]; rfl

lemma quote_shear {v : R3} (hv : ‖v‖ = 1) (hd : ∀ y, ‖y - X‖ ≤ 6 → y ∈ l.S.dom) :
    n.Quote X (j.shear v) (p.tierBudget 227100) := by
  have hs (y) (hy : ‖y - X‖ ≤ 6) :
      j.Shot (geo p)⁻¹ (fun x => l.J t x v) y (p.tierBudget 170100) :=
    fun k => ((j.shot_J (hd y hy) k).clm_apply (JetBoundAt.const v)).weaken (by rw [hv, mul_one])
  exact ((j.slow (by payfund []) (fun y hy => (hs y hy).dev_shot l.h_pos j.ord (by payfund []))).mat
    (j.slow (by payfund []) (fun _ hy => j.shot_inv_R (hd _ hy)))).mono (by payfund [])

namespace Probe
variable {j} (e : j.Probe X H) {w : R3}
include e

omit [FeeRule p] in
lemma source (hw : w ∈ j.disk) (y) (hy : ‖y - (X + j.lift w)‖ ≤ 6) :
    y ∈ l.S.dom := by
  have hy' : ‖y - j.lift w - X‖ ≤ 6 := by rwa [sub_sub, add_comm]
  simpa using e.region hy' hw

omit [FeeRule p] in
lemma inside (y) (hy : y ∈ n.face X) : j.Inside y :=
  e.region ((n.face_norm hy).trans (by norm_num))

lemma quote_m (hw : w ∈ j.disk) :
    n.Quote X (fun y => l.m t (j.place y w)) (p.tierBudget 227200 * toll p H) := by
  refine ((((j.quote_unroll (e.source hw)).app (e.price hw false)).shift).mono
    (by payfund [e.positive])).congr ?_
  intro y hy
  exact l.restore_m t (e.inside y hy hw)

variable [Purse p]

lemma quote_truss {v : R3} (hv : ‖v‖ = 1) (hw : w ∈ j.disk) :
    n.Quote X (fun y => j.truss v (y + j.lift w)) (p.tierBudget 227300 * toll p H) := by
  have hs := (j.quote_shear hv (e.source hw)).shift
  have hc := ((j.quote_unroll (e.source hw)).app ((e.price hw true).cross (n.const _ v))).shift
  have hm := e.quote_m hw
  exact ((hc.sub (hs.transp.app hm)).add (hs.trace.smul hm)).mono
    (by payfund [e.positive, hv])

variable [ImpulseTheory]

lemma atom (hw : w ∈ j.disk) :
    n.Quote X (j.atom w) (p.tierBudget 227500 * toll p H / width p w ^ 3) := by
  have hk := j.slow (by payfund []) (fun _ hy => (e.region hy).shot_K hw)
  exact (hk.app (e.quote_m hw)).mono (by payfund [e.positive])

lemma atomD {v : R3} (hv : ‖v‖ = 1) (hw : w ∈ j.disk) :
    n.Quote X (j.atomD v w) (p.tierBudget 227500 * toll p H / width p w ^ 3) := by
  have hk := j.slow (by payfund []) (fun _ hy => (e.region hy).shot_K hw)
  have hd := j.slow (by payfund []) (fun _ hy => (e.region hy).shot_DK hw)
  have hg := j.slow (by payfund []) (fun _ hy => (e.region hy).shot_gap_J hw)
  exact ((hk.app (e.quote_truss hv hw)).add
    ((hd.app (hg.eval v)).app (e.quote_m hw))).mono (by payfund [hv, e.positive])

lemma near :
    n.Quote X j.near (p.tierBudget 227600 * toll p H) :=
  (j.via_atoms (by payfund [e.positive])
    (fun y hy => (e.inside y hy).velocity) (fun _ => e.atom)).mono
    (by payfund [e.positive])

lemma fderiv :
    n.Quote X (fderiv ℝ j.near) (p.tierBudget 227600 * toll p H) :=
  (Panel.Quote.columns fun v hv => j.via_atoms (by payfund [e.positive])
    (fun y hy => (e.inside y hy).derivative v) (fun _ => e.atomD hv)).mono
    (by payfund [e.positive])

end Probe
end Now

lemma crude_m (l : Scene p) (ht : t ∈ l.I) (x) :
    JetBoundAt 3 1 1 (l.m t) x (p.tierBudget 299000) :=
  ((SpatiallyPeriodic.bc (k := 3) (l.valid.reg.slice t ht) l.L_pos).bound x trivial).weaken
    (l.valid.crude ht)

lemma crude_curl (l : Scene p) (ht : t ∈ l.I) (x) :
    JetBoundAt 2 1 1 (curl (l.m t)) x (p.tierBudget 299100) :=
  ((l.crude_m ht x).curl zero_lt_one).weaken (by unfold pdCost; norm_num; payfund [])

namespace Now
variable (j : l.Now n t)

def far := l.pull t l.L - l.pull t j.scale

variable [KernelTheory] [Purse p]

lemma shot_far (hy : y ∈ l.S.dom) :
    j.Shot (16 * j.beam) j.far y (p.tierBudget 299500) := by
  have hL : j.scale ≤ l.L := by payfund [l.valid.L.1, l.valid.L.2]
  have hC := Purse.tail (p := p)
  have hlog := Real.log_nonneg ((one_le_div j.scale_pos).mpr hL)
  refine (j.snap.view.shot_comp l.regular hy (u := 16 * j.beam)
    (by payfund []) (by payfund []) (by payfund [hC, TailBS.one_le])
    (TailBS.jetNorm j.scale_pos hL (l.C1 j.snap.time)
      (fun x _ => (l.crude_m j.snap.time x).norm_le))).mono le_rfl ?_
  have hb : Real.log (l.L / j.scale) ≤ p.tierBudget 299100 :=
    (Real.log_le_sub_one_of_pos (by payfund [l.valid.L.1, l.valid.L.2])).trans
      ((sub_le_self _ zero_le_one).trans (by payfund [l.valid.L.1, l.valid.L.2]))
  payfund [hC, TailBS.one_le, hlog, hb]

include j in
lemma dusty (hy : y ∈ l.S.dom) :
    ‖l.pull t (dust p) y‖ ≤ (p.bond 155300)⁻¹ ∧
    ‖fderiv ℝ (l.pull t (dust p)) y‖ ≤ (p.bond 155300)⁻¹ := by
  have hd := dust_pos p
  have ht := j.snap.time
  have hd' := (contDiff_biotSavart (k := 1) (l.curl_C1 ht) (.inl hd)).differentiable
    (by simp) (l.Φ t y)
  have hc (x) : ‖fderiv ℝ (curl (l.m t)) x‖ ≤ p.tierBudget 299100 :=
    ((l.crude_curl ht x).fderiv_le zero_lt_one (by decide)).trans (by simp)
  obtain ⟨hv, hf⟩ := TailBS.near_C1 (x := l.Φ t y) hd (l.curl_C1 ht)
    (fun x _ => ⟨(l.crude_curl ht x).norm_le, hc x⟩)
  unfold pull
  rw [(hd'.hasFDerivAt.comp y (l.has_Φ t hy)).fderiv]
  have hC := Purse.tail (p := p)
  refine ⟨hv.trans (by payfund [hC, TailBS.one_le]), (ContinuousLinearMap.opNorm_comp_le
    _ _).trans ?_⟩
  payfund [hf, hC, TailBS.one_le, (j.shot_J hy).norm_le]

end Now

/-! ### Subtract and combine -/

namespace Now
variable (j : l.Now n t) [FeeRule p] {H : ℝ}

lemma combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {whole tiny inner outer : R3 → E} (hH : 1 ≤ H)
    (h : ∀ y, ‖y - X‖ ≤ 6 →
      whole y = tiny y + inner y + outer y ∧
      ‖whole y‖ ≤ p.tierBudget 227600 * toll p H ∧
      ‖tiny y‖ ≤ (p.bond 155300)⁻¹ ∧
      n.Quote y inner (p.tierBudget 227600 * toll p H) ∧
      j.Shot (2 * j.beam) outer y (p.tierBudget 299600)) :
    n.Quote X whole (p.tierBudget 227900 * toll p H) := by
  have ht {y} (hy : y ∈ n.face X) : ‖y - X‖ ≤ 6 :=
    (n.face_norm hy).trans (by norm_num)
  have hm : n.Quote X tiny (toll p H) :=
    Panel.negligible (by payfund [hH]) (fun y hy =>
      (h y (ht hy)).2.2.1.trans (by payfund [hH]))
  have hi := (h X (by simp)).2.2.2.1
  have ho (y) (hy : ‖y - X‖ ≤ 6) : ‖outer y‖ ≤ p.tierBudget 227700 * toll p H := by
    obtain ⟨he, hw, ht, hi, _⟩ := h y hy
    rw [← sub_eq_of_eq_add' he]
    payfund [hw, ht, hi.norm_le, hH]
  have hg : n.Quote X outer (p.tierBudget 227000 * (p.tierBudget 227700 * toll p H)) := by
    exact j.slow_sup le_rfl fun _ _ hy =>
      ⟨ho _ hy, (h _ hy).2.2.2.2.mono le_rfl (by payfund [hH])⟩
  exact (((hm.add hi).add hg).mono (by payfund [hH])).congr
    (fun y hy => (h y (ht hy)).1)

variable [ImpulseTheory] [Purse p]

omit [FeeRule p] [Purse p] [ImpulseTheory] in
private lemma prior (ht : t ∈ l.I) (hl : l.load = false)
    (hH : p.D ^ (-0.1 : ℝ) ≤ H) (hy : y ∈ l.S.dom) :
    ‖l.pull t l.L y‖ ≤ p.tierBudget 227600 * toll p H ∧
    ‖fderiv ℝ (l.pull t l.L) y‖ ≤ p.tierBudget 227600 * toll p H := by
  have h := l.valid.speed ht hy
  dsimp only at h
  rw [hl, temp] at h
  have hs := h.trans (show p.D ^ (-0.08 : ℝ) * _ * _ / _ ≤ p.tierBudget 227600 * toll p H from
    by payfund [hH])
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hs,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hs⟩

omit [FeeRule p] [ImpulseTheory] [Purse p] in
private lemma split : l.pull t l.L = l.pull t (dust p) + j.near + j.far := by
  rw [near, far]; abel

omit [FeeRule p] [Purse p] in
private lemma split_der (hy : y ∈ l.S.dom) :
    fderiv ℝ (l.pull t l.L) y = fderiv ℝ (l.pull t (dust p)) y +
      fderiv ℝ j.near y + fderiv ℝ j.far y := by
  have ha := l.diff_pull j.snap.time hy (dust_pos p)
  have hb := l.diff_pull j.snap.time hy j.scale_pos
  have hc := l.diff_pull j.snap.time hy l.L_pos
  rw [near, far, fderiv_sub hb ha, fderiv_sub hc hb]; abel

lemma speed (hl : l.load = false) (hH : p.D ^ (-0.1 : ℝ) ≤ H)
    (hp : ∀ y, ‖y - X‖ ≤ 6 → j.Probe y H) :
    l.SpeedPrice n t X (p.tierBudget 228000 * p.E ^ (-27 : ℝ) * H) := by
  have hd y hy := ((hp y hy).inside y (n.center y)).center
  have h1 : 1 ≤ H := by payfund [hH]
  have hw := j.combine h1 (fun y hy =>
    ⟨congrFun j.split y, (prior j.snap.time hl hH (hd y hy)).1,
      (j.dusty (hd y hy)).1, (hp y hy).near, (j.shot_far (hd y hy)).mono
        (by payfund []) (by payfund [])⟩)
  have hv := j.combine h1 (fun y hy =>
    ⟨j.split_der (hd y hy), (prior j.snap.time hl hH (hd y hy)).2,
      (j.dusty (hd y hy)).2, (hp y hy).fderiv, ((j.shot_far (hd y hy)).fderiv
        l.h_pos j.ord (by payfund [])).mono (by payfund []) (by payfund [j.norm_low])⟩)
  refine ⟨(hw.csmul p.V).mono (by payfund [h1]),
    ((hv.csmul p.V).mono (by payfund [h1])).congr ?_⟩
  intro y _
  change fderiv ℝ (p.V • l.pull t l.L) y = _
  rw [fderiv_const_smul_field]
  rfl

end Now

/-- Put the local probe estimates to work over the whole reach. -/
theorem pressure [FeeRule p] [Purse p] [ImpulseTheory]
    (hl : l.load = false) (ht : t ∈ l.I) (hw : permits l.o n.wide l.a l.b t)
    {H} (hH : p.D ^ (-0.1 : ℝ) ≤ H)
    (hp : ∀ y, ‖y - X‖ ≤ 12 → ∀ v, Jump p l.o v →
      y + v ∈ l.S.dom ∧ l.PairPrice n t (y + v) H) :
    l.SpeedPrice n t X (p.tierBudget 228000 * p.E ^ (-27 : ℝ) * H) := by
  obtain ⟨j⟩ := l.now n ht hw
  refine j.speed hl hH (fun y hy => ⟨by payfund [hH], ?_, ?_⟩)
  · intro z hz w hw
    exact (hp z ((norm_sub_le_norm_sub_add_norm_sub z y X).trans
      ((add_le_add hz hy).trans (by norm_num))) _ (j.jump hw)).1
  · intro w hw
    exact (hp y (hy.trans (by norm_num)) _ (j.jump hw)).2

end Scene

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
