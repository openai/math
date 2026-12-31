module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.GateAPI
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Lyap

/-!
# Finite-time Lyapunov metric

For an evolution in a finite dimensional fiber `E`, consider an
observation in Euclidean coordinates: a linear map from the current
fiber to the observation at any future time. Assume we have a
uniform observation contraction after a fixed positive time T.

Integrate the pullback Euclidean metric from observations, **only**
over this time window. It inherits smoothness without any bunching
or control of long-time derivatives of the flow. The quadratic form
is positive if the instantaneous observation is injective. Its
derivative along evolution sees only the endpoints and so is strictly
negative definite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Redshift

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Gramian

open _root_.Set Function SmoothBranching.Gate
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private def euclidean : Fiber (V n) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

open ContinuousLinearMap in
private def pullback (H : E →L[ℝ] V n) : Fiber E :=
  ((compL ℝ E (V n) ℝ).flip H).comp (euclidean.comp H)

private lemma pb_cd : ContDiff ℝ 1 (pullback (E := E) (n := n)) :=
  ((ContinuousLinearMap.compL ℝ E (V n) ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

def metric (s T : ℝ) (H : ℝ → E →L[ℝ] V n) : Fiber E :=
  ∫ t in s..(s + T), pullback (H t)

variable {H : ℝ → E →L[ℝ] V n} {s T : ℝ}

lemma metric_apply (hc : Continuous H) (s T : ℝ) (v w : E) :
    metric s T H v w = ∫ t in s..(s + T), H t v ⬝ᵥ H t w := by
  have cp : Continuous (fun t => pullback (H t)) := pb_cd.continuous.comp hc
  rw [metric, ContinuousLinearMap.intervalIntegral_apply (cp.intervalIntegrable ..),
    ContinuousLinearMap.intervalIntegral_apply
      ((cp.clm_apply continuous_const).intervalIntegrable ..)]
  rfl

private lemma dot_nonneg (v : V n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dot_pos {v : V n} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_nonneg v) (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))

lemma symm (hc : Continuous H) (s T : ℝ) (v w : E) :
    metric s T H v w = metric s T H w v := by
  rw [metric_apply hc, metric_apply hc]
  exact intervalIntegral.integral_congr (fun _ _ => dotProduct_comm ..)

lemma pos (hc : Continuous H) (ht : 0 < T) (hi : Injective (H s)) :
    PosFiber (metric s T H) := by
  refine ⟨symm hc s T, fun v hv => ?_⟩
  rw [metric_apply hc]
  have hp := lt_add_of_pos_right s ht
  have cp := hc.clm_apply (continuous_const (y := v))
  refine intervalIntegral.integral_pos hp (cp.dotProduct cp).continuousOn
    (fun _ _ => dot_nonneg _) ⟨s, left_mem_Icc.mpr hp.le, dot_pos ?_⟩
  rwa [Ne, ← (H s).map_zero, hi.eq_iff]

lemma cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {b : X → ℝ}
    {F : X → ℝ → E →L[ℝ] V n}
    (hb : ContDiffAt ℝ 1 b x) (hc : ∀ t, ContDiffAt ℝ 1 (uncurry F) (x, t)) :
    ContDiffAt ℝ 1 (fun y => metric (b y) T (F y)) x :=
  hb.integral (r₀ := pullback ∘ uncurry F) (hb.add contDiffAt_const)
    (fun _ _ => pb_cd.contDiffAt.comp _ (hc _)) (by decide)

private lemma endpoint {f : ℝ → ℝ} (hc : Continuous f) (s T : ℝ) :
    HasDerivAt (fun t => ∫ u in t..(t+T), f u) (f (s+T) - f s) s := by
  have h := intervalIntegral.integral_hasFDerivAt (hc.intervalIntegrable s (s+T))
    (hc.stronglyMeasurableAtFilter ..) (hc.stronglyMeasurableAtFilter ..)
    hc.continuousAt hc.continuousAt
  exact (h.comp_hasDerivAt (f := fun t => (t, t+T)) s ((hasDerivAt_id' s).prodMk
    ((hasDerivAt_id' s).add_const T))).congr_deriv (by simp)

lemma lyap {F : ℝ → ℝ → E →L[ℝ] V n} (hc : ∀ t, Continuous (F t))
    {B : ℝ → Fiber E} {dB : Fiber E}
    (hb : ∀ t, B t = metric t T (F t)) (db : HasDerivAt B dB s)
    {v : E} {w : ℝ → E} {w' : E}
    (hv : w s = v) (hw : HasDerivAt w w' s)
    (shift : ∀ t u, F t u (w t) = F s u v)
    (h : F s (s+T) v ⬝ᵥ F s (s+T) v < F s s v ⬝ᵥ F s s v) :
    dB v v + 2 * B s v w' < 0 := by
  have hd := (db.clm_apply hw).clm_apply hw
  have cv := (hc s).clm_apply (continuous_const (y := v))
  have de := endpoint (cv.dotProduct cv) s T
  have eq (t) : B t (w t) (w t) =
      ∫ u in t..(t+T), F s u v ⬝ᵥ F s u v := by
    rw [hb, metric_apply (hc t)]
    simp only [shift]
  rw [funext eq, hv] at hd
  have hd' := hd.unique de
  have he : B s w' v = B s v w' := by rw [hb]; exact symm (hc s) ..
  rw [add_apply, he] at hd'
  linarith only [hd', h]

open _root_.Filter Topology in
lemma small_matrix (n : ℕ) :
    ∃ ε > 0, ∀ A : Mat n n, ‖A‖ < ε → ∀ v : V n, v ≠ 0 →
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) < v ⬝ᵥ v := by
  have h : ∀ᶠ A : Mat n n in 𝓝 0, ∀ v ∈ Metric.sphere 0 1,
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) < v ⬝ᵥ v := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    have hc : Continuous (fun p : Mat n n × V n => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    apply (isOpen_lt (hc.dotProduct hc) (continuous_snd.dotProduct continuous_snd)).mem_nhds
    simpa using dot_pos hv'
  obtain ⟨ε, hp, he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε, hp, fun A hA v hv => ?_⟩
  have hn := norm_pos_iff.mpr hv
  have hs := inv_pos.mpr hn
  have hl := he (show A ∈ Metric.ball 0 ε by rwa [Metric.mem_ball, dist_zero_right]) (‖v‖⁻¹ • v)
    (by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le,
      inv_mul_cancel₀ hn.ne'])
  simpa only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_lt_mul_iff_right₀ hs] using hl

lemma shift_metric {H' : ℝ → E →L[ℝ] V n} {P : ℝ} (h : ∀ t, H' (t+P) = H t) :
    metric (s+P) T H' = metric s T H := by
  rw [metric, metric, add_right_comm s P, ← intervalIntegral.integral_comp_add_right]
  simp only [h]

end Gramian
end

/-!
# Rays on the stationary E edge

Given an edge and a bound on its frequency multiplier, prepare the
inputs for attenuation of both fibre field observations and
commuted-wave energies. No closed-orbit hypothesis is used.

Labels `x` are arbitrary spacetime points projected radially to the
edge. This makes the data already transverse-smooth off-axis; later
we will extend a Lyapunov metric from here by cutoff. Two normalizations
of the conormal are useful. The unit one `k` is attached to points
and periodic; the Hamilton one `ξ` is used along finite-time flow
segments and controlled using `M` (inverse frequency multiplier).
-/

section

open _root_.Set Function _root_.Filter SmoothBranching.Gate SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.World
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.EAlg SmoothBranching.EAlg.Reduced SmoothBranching.WJ in
structure Lab where
  h : Sheet
  g : Met
  P : ℝ
  edge : h.Edge g rim stop
  per : h.Periodic g P
  cd_g : ContDiff ℝ 2 g
  slice (x) : Sliced (g x)
  S : V 4 → PDE.Ein.Settings
  cd_S : ContDiff ℝ 2 S
  per_S : Periodic S (tx P 0)
  d : V 4 → Energies
  cd_d : ContDiff ℝ 1 d
  per_d : Periodic d (tx P 0)
  damp (x) (hx : h.gap x = 0) :
    Damped (S x) (ten (g x))
      (Einstein.constraint (SmoothBranching.Gate.Auxiliary.stationSample g S x)) (j1 d x)
  C : ℝ
  ν : ℝ
  mild : ν ≤ 1
  freq (s : ℝ) (u : V 3) (t : ℝ) :
    |Real.log (h.m g s u t)| ≤ C + ν * |t - s|

namespace Lab

attribute [local instance] Geometry.Sheet.makeRay

variable (l : Lab)

lemma valid : l.h.Valid l.g := l.edge.toValid

lemma per_g : Periodic l.g (tx l.P 0) := congrFun l.per.metric

lemma bounds {x} (hx : l.h.gap x = 0) : rad (sp x) ∈ Ioo rim stop := by
  rw [sub_eq_zero.mp hx]
  exact l.edge.bounds ..

lemma sp_ne {x} (hx : l.h.gap x = 0) : sp x ≠ 0 :=
  rad_pos_iff.mp (rim_pos.trans (l.bounds hx).1)

private def ang (x : V 4) := angle (sp x)

def proj (x : V 4) := l.h.pt (x 0) (ang x)
def phase (x : V 4) := l.h.phase (x 0) (ang x)
def face (x : V 4) := l.h.facing (x 0) (ang x)
def k (x : V 4) := -l.h.cov l.g (x 0) (ang x)

def γ (x : V 4) := event l.g (x 0) (l.phase x)
def ξ (x : V 4) (t) := -cov l.g t (ray l.g (x 0) (l.phase x) t)
def M (x : V 4) := l.h.m l.g (x 0) (ang x)

def a (x : V 4) : ℝ := deriv (l.M x) (x 0)

lemma gap_proj (x : V 4) : l.h.gap (l.proj x) = 0 := l.valid.gap_pt ..

lemma proj_eq {x} (hx : l.h.gap x = 0) : l.proj x = x :=
  (Sheet.pt_of_gap (by rwa [tx_sp])).trans (tx_sp x)

lemma lives (x : V 4) (t) : Lives l.g (x 0) (l.phase x) t := l.valid.lives ..

lemma ham (x) :
    Gate.Hamilton 0 (fun y => (l.g y)⁻¹) (grad fun y => (l.g y)⁻¹) (l.γ x) (l.ξ x) 0 :=
  Gate.hamilton_event (l.lives x) (by ext; simp [Bichar.shift]) (fun t => by rw [add_zero])

lemma γ_time (x) (t) : l.γ x t 0 = t := rfl

lemma γ_ang (x) (t) : ang (l.γ x t) = l.h.step l.g (x 0) (ang x) t := by
  rw [ang, γ, event, sp_tx]; rfl

lemma γ_pt (x) (t) : l.γ x t = l.h.pt t (l.h.step l.g (x 0) (ang x) t) := by
  rw [Sheet.pt, ← l.valid.invariant]; rfl

lemma gap_γ (x) (t) : l.h.gap (l.γ x t) = 0 := by
  rw [γ_pt]; exact l.valid.gap_pt ..

lemma γ_comp (x) (t u) : l.γ (l.γ x t) u = l.γ x u := by
  rw [γ_pt, γ_time, γ_ang, l.valid.raw.step_comp, ← γ_pt]

lemma γ_self (x) : l.γ x (x 0) = l.proj x := by
  rw [γ_pt, l.valid.raw.step_self, ang, angle_angle]; rfl

lemma k_proj (x : V 4) : l.k (l.proj x) = l.k x := by
  rw [← γ_self, k, γ_ang, γ_time, l.valid.raw.step_self, ang, angle_angle]; rfl

lemma M_pos (x) (t) : 0 < l.M x t := l.valid.raw.m_pos ..

lemma M_self (x) : l.M x (x 0) = 1 := l.valid.raw.m_self ..

lemma M_comp (x) (t u) : l.M x u = l.M x t * l.M (l.γ x t) u := by
  simp only [M, γ_time, γ_ang]
  exact l.valid.raw.m_comp ..

lemma log_M (x) (t) : |Real.log (l.M x t)| ≤ l.C + l.ν * |t - x 0| := l.freq ..

private lemma M_eq (x) (t) : l.M x t = (rad (ray l.g (x 0) (l.phase x) t).2)⁻¹ := by
  rw [M, Sheet.m, Bichar.mult, Sheet.phase_snd, l.valid.unit, one_div]; rfl

lemma rad_ξ (x) (t) : rad (sp (l.ξ x t)) = (l.M x t)⁻¹ := by
  rw [ξ, sp_neg, rad_neg, cov, sp_wav, M_eq, inv_inv]

lemma k_γ (x) (t) : l.k (l.γ x t) = l.M x t • l.ξ x t := by
  rw [k, γ_time, γ_ang, Sheet.cov, ← l.valid.invariant]
  change -wav (l.g (l.γ x t)) (_ • _) = _
  rw [← phase, ← l.M_eq, wav_smul _ _ (l.M_pos _ _).le, ← smul_neg]
  rfl

lemma ξ_self (x) : l.ξ x (x 0) = l.k x := by
  rw [← k_proj, ← γ_self, k_γ, M_self, one_smul]

lemma rad_ξ_mild (x) (s t) :
    rad (sp (l.ξ x t)) ≤ Real.exp l.C * Real.exp |t - s| * rad (sp (l.ξ x s)) := by
  rw [rad_ξ, rad_ξ, M_comp l x s t, mul_inv_rev, ← Real.exp_add]
  gcongr
  · exact inv_nonneg.mpr (l.M_pos _ _).le
  rw [← Real.log_le_iff_le_exp (inv_pos.mpr (l.M_pos _ _)), Real.log_inv]
  exact (neg_le_abs _).trans ((l.log_M _ _).trans
    (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) l.mild)))

/-! ## Smoothness and periodicity -/

private lemma Extensions.ContDiffAt.viaAt
    {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {k : ℕ∞ω} {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (hy : f x = y) :
    ContDiffAt ℝ k (fun z => g (f z)) x :=
  ContDiffAt.comp x (hy ▸ hg) hf

lemma cd_time (x : V 4) : ContDiffAt ℝ 1 (fun y : V 4 => y 0) x :=
  (contDiff_apply ..).contDiffAt

variable {x : V 4}

private lemma cd_ang (hx : sp x ≠ 0) : ContDiffAt ℝ 1 ang x :=
  (contDiffAt_angle hx).comp x contDiffAt_id.sp

open Lab.Extensions

lemma cd_phase (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.phase x :=
  (l.valid.raw.reg_one.phase (x 0) (rad_angle _)).viaAt
    ((cd_time x).prodMk (cd_ang hx)) rfl

lemma cd_proj (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.proj x :=
  (cd_time x).tx (l.cd_phase hx).fst

lemma cd_k (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.k x :=
  ((cd_wav (l.slice _) (l.valid.p_ne _ _)).viaAt
    (((l.cd_g.of_le (by decide)).contDiffAt.comp x (l.cd_proj hx)).prodMk
      (l.cd_phase hx).snd) rfl).neg

lemma cd_face (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.face x := by
  have h : l.face = fun y => (l.phase y).2 ⬝ᵥ ang y := by
    funext y; rw [face, Sheet.facing, ang, angle_angle]; rfl
  rw [h]; exact (l.cd_phase hx).snd.dotProduct (cd_ang hx)

private lemma cd_inputs (hx : sp x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 1 (fun y : V 4 × ℝ => (y.1 0, l.phase y.1, y.2)) (x,t) :=
  ((cd_time x).viaAt (x := (x,t)) contDiffAt_fst rfl).prodMk
    (((l.cd_phase hx).viaAt (x := (x,t)) contDiffAt_fst rfl).prodMk contDiffAt_snd)

lemma cd_γ (hx : sp x ≠ 0) (t) : ContDiffAt ℝ 1 (uncurry l.γ) (x,t) :=
  contDiffAt_snd.tx ((l.lives x t).cd1.viaAt (l.cd_inputs hx t) rfl).fst

lemma cd_M (hx : sp x ≠ 0) (t) : ContDiffAt ℝ 1 (uncurry l.M) (x,t) :=
  (l.lives x t).mult_cd1.viaAt (l.cd_inputs hx t) rfl

lemma cd_M_right (x) : ContDiff ℝ 1 (l.M x) :=
  contDiff_iff_contDiffAt.mpr fun t => (l.lives x t).mult_cd1.viaAt (x := t)
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)) rfl

lemma dM (x) : HasDerivAt (l.M x) (l.a x) (x 0) :=
  ((l.cd_M_right x).differentiable one_ne_zero _).hasDerivAt

lemma time_shift (x : V 4) : (x + tx l.P 0 : V 4) 0 = x 0 + l.P := rfl

private lemma ang_shift (x : V 4) : ang (x + tx l.P 0) = ang x := by simp [ang, sp_add]

lemma γ_shift (x) (t) : l.γ (x + tx l.P 0) (t + l.P) = l.γ x t + tx l.P 0 := by
  rw [γ_pt, γ_pt l x, time_shift, ang_shift, l.valid.raw.step_period l.per,
    ← Sheet.shift_pt, l.per.sheet]

lemma M_shift (x) (t) : l.M (x + tx l.P 0) (t + l.P) = l.M x t := by
  rw [M, time_shift, ang_shift]
  exact l.valid.raw.m_period l.per ..

lemma k_shift (x) : l.k (x + tx l.P 0) = l.k x := by
  rw [k, time_shift, ang_shift, ← Sheet.shift_cov, l.per.sheet, l.per.metric]; rfl

lemma proj_shift (x) : l.proj (x + tx l.P 0) = l.proj x + tx l.P 0 := by
  rw [proj, time_shift, ang_shift, ← Sheet.shift_pt, l.per.sheet]; rfl

lemma face_shift (x) : l.face (x + tx l.P 0) = l.face x := by
  rw [face, time_shift, ang_shift, Sheet.facing, Sheet.p, l.per.state_period]; rfl

lemma gap_shift (x) : l.h.gap (x + tx l.P 0) = l.h.gap x := by
  exact (congrFun (l.h.shift_gap l.P) x).symm.trans (by rw [l.per.sheet])

lemma compact_image {E : Type} [TopologicalSpace E] {F : V 4 → E}
    (hc : Continuous F) (hp : Periodic F (tx l.P 0)) :
    IsCompact (F '' {x | l.h.gap x = 0}) := by
  let K := Icc 0 l.P ×ˢ {u : V 3 | rad u = 1}
  let f (q : ℝ × V 3) := F (l.h.pt q.1 q.2)
  have cf : ContinuousOn f K := fun q hq => (hc.continuousAt.comp
    (continuousAt_fst.tx (l.valid.raw.reg_one.phase q.1 hq.2).continuousAt.fst)).continuousWithinAt
  have eq : F '' {x | l.h.gap x = 0} = f '' K := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hf : Periodic (fun t => f (t, ang x)) l.P := fun t => by
        dsimp only [f]
        rw [← Sheet.shift_pt, l.per.sheet]
        exact hp _
      obtain ⟨t, ht, he⟩ := (hf.image_Icc l.per.pos 0).symm.subset (mem_range_self (x 0))
      exact ⟨(t, ang x), ⟨by simpa using ht, rad_angle _⟩,
        he.trans (congrArg F (l.proj_eq hx))⟩
    · rintro _ ⟨q, _, rfl⟩
      exact ⟨_, l.valid.gap_pt .., rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod (isCompact_rad_eq 1)).image_of_continuousOn cf

end Lab
end

/-!
# The attenuated cocycle and a fibre metric across the edge

In EAlg variables we use the sharp finite-segment transport bound.
The compact-range and mild-frequency hypotheses hold along the edge;
this gives contraction after a *fixed* large observation interval.
We observe in these variables while constructing the Lyapunov metric
in Gate variables. A conjugacy in Transport identifies exactly the
generator for the metric wave, without periodic-ray hypotheses.
-/

namespace Lab
open Lab.Extensions SmoothBranching.Micro.Extensions

open _root_.Matrix SmoothBranching.WJ _root_.Set _root_.Filter Function
open SmoothBranching.EAlg SmoothBranching.EAlg.Reduced
open SmoothBranching.Gate hiding Jet1
open SmoothBranching.Gate.Einstein hiding Param rhs
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable (l : Lab)

def orbit (x : V 4) : Hinge.Orbit where
  P := 0
  g := l.g
  S := l.S
  e := l.d
  γ := l.γ x
  ξ := l.ξ x
  r := 0
  mild := by norm_num
  pg _ := by simp
  pS _ := by simp
  pe _ := by simp
  reg t := ⟨l.cd_g.contDiffAt, .of_forall l.slice,
    (l.cd_S.of_le (by decide)).contDiffAt, l.cd_d.contDiffAt, l.damp _ (l.gap_γ x t)⟩
  ham := l.ham x

private def U := encode ∘ l.g

private lemma good (x) : Good (l.U x) := good_encode (l.slice x)

private lemma cd_U (x) : ContDiffAt ℝ 2 l.U x :=
  encode_cd l.cd_g.contDiffAt (sliced_entry (l.slice x)).ne'

private def z (x : V 4) : Param × Jet1 (Ten ℝ) := ((j1 l.S x, ((tx 2 0, 0), 0)), j1 l.U x)

private lemma cd_z (x) : ContDiffAt ℝ 1 l.z x :=
  ((j1_cd l.cd_S.contDiffAt (by decide)).prodMk contDiffAt_const).prodMk
    (j1_cd (l.cd_U x) (by decide))

private lemma z_shift (x) : l.z (x + tx l.P 0) = l.z x := by
  have hu : Periodic l.U (tx l.P 0) := l.per_g.comp _
  simp only [z, Hinge.Orbit.per_j l.per_S x, Hinge.Orbit.per_j hu x]

private lemma compact_z :
    RayCompact ((fun x => (l.z x, j1 l.d x)) '' {x | l.h.gap x = 0}) := by
  constructor
  · refine l.compact_image (continuous_iff_continuousAt.mpr fun x => ?_)
      (fun x => Prod.ext (l.z_shift x) (Hinge.Orbit.per_j l.per_d x))
    exact (l.cd_z x).continuousAt.prodMk
      (j1_cd (m := 0) l.cd_d.contDiffAt (by decide)).continuousAt
  · rintro _ _ ⟨x, hx, eq⟩
    cases eq
    have h : rayDamped (l.z (l.γ x (x 0))) (j1 l.d (l.γ x (x 0))) := (l.orbit x).damp _
    rwa [l.γ_self, l.proj_eq hx] at h

/-! ## The cocycle in observation variables -/

private def R (y : V 4) : Mat 10 10 := rayGen (l.z y) (l.k y)

private lemma null_γ (x) (t) : RayNull (l.U (l.γ x t)) (l.k (l.γ x t)) := by
  rw [l.k_γ]
  exact ((l.orbit x).null t).smul (l.M_pos x t).ne'

private lemma R_γ (x) (t) :
    l.R (l.γ x t) = rayGen (l.z (l.γ x t)) (l.ξ x t) := by
  rw [R, l.k_γ, rayGen_smul _ (l.M_pos x t).ne']

private lemma cd_R (x) (t) : ContDiffAt ℝ 1 l.R (l.γ x t) :=
  rayGen_cd (l.cd_z _) (l.cd_k (l.sp_ne (l.gap_γ x t)))
    (l.good _) (l.null_γ x t).q

private lemma R_shift (x) : l.R (x + tx l.P 0) = l.R x := by rw [R, z_shift, k_shift]; rfl

private lemma cR (x) : Continuous (l.R ∘ l.γ x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (l.cd_R x t).continuousAt.comp (l.ham x).smooth.continuous.continuousAt

private lemma amp_deriv {f : ℝ → Mat 10 10} (h : Continuous f) (s t) :
    HasDerivAt (Micro.ampAlong f s) (f t * Micro.ampAlong f s t) t :=
  hasDerivWithinAt_univ.mp (Micro.ampAlong_hasDerivWithinAt
    isPreconnected_univ h.continuousOn (mem_univ _) (mem_univ _))

private lemma amp_shift {f g : ℝ → Mat 10 10} (hf : Continuous f) (hg : Continuous g)
    {P : ℝ} (eq : ∀ r, g (r+P) = f r) (s t) :
    Micro.ampAlong g (s+P) (t+P) = Micro.ampAlong f s t := by
  symm
  refine Micro.ampAlong_eq isPreconnected_univ hf.continuousOn
    (g := fun r => Micro.ampAlong g (s+P) (r+P)) ?_
    (mem_univ s) (Micro.ampAlong_self ..) (mem_univ t)
  intro r _
  rw [← eq r]
  exact ((amp_deriv hg (s+P) (r+P)).comp_add_const r P).hasDerivWithinAt

variable (ℓ : ℝ)

private def A (x : V 4) (t) :=
  Real.exp (-ℓ * Real.log (l.M x t)) • Micro.ampAlong (l.R ∘ l.γ x) (x 0) t

private lemma A_self (x) : l.A ℓ x (x 0) = 1 := by
  simp [A, l.M_self, Micro.ampAlong_self]

private lemma A_shift (x) (t) : l.A ℓ (x + tx l.P 0) (t + l.P) = l.A ℓ x t := by
  rw [A, A, M_shift, time_shift, amp_shift (l.cR x) (l.cR _)
    (fun r => by simp only [Function.comp_apply, l.γ_shift, l.R_shift])]

private lemma A_comp (x) (t u) :
    l.A ℓ (l.γ x t) u * l.A ℓ x t = l.A ℓ x u := by
  have eq : l.γ (l.γ x t) = l.γ x := funext (l.γ_comp x t)
  rw [A, A, A, γ_time, eq, Matrix.smul_mul, Matrix.mul_smul,
    Micro.ampAlong_cocycle isPreconnected_univ (l.cR x).continuousOn
      (mem_univ _) (mem_univ _) (mem_univ _),
    l.M_comp x t u, Real.log_mul (l.M_pos _ _).ne' (l.M_pos _ _).ne', mul_add, Real.exp_add,
    mul_smul]
  exact smul_comm ..

private lemma cd_A {x} (hx : sp x ≠ 0) (t) :
    ContDiffAt ℝ 1 (uncurry (l.A ℓ)) (x,t) := by
  unfold uncurry A
  refine ((contDiffAt_const.mul ((l.cd_M hx t).log (l.M_pos _ _).ne')).exp).smul ?_
  refine Micro.contDiffAt_ampAlong (x := (x,t)) (k := 1) (b := fun y => l.R ∘ l.γ y.1)
    le_rfl (by decide) ((cd_time x).viaAt (x := (x,t)) contDiffAt_fst rfl) contDiffAt_snd
    ?_
  intro r _
  exact (l.cd_R x r).viaAt ((l.cd_γ hx r).viaAt (x := ((x,t),r))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl) rfl

private lemma dA {x} (hx : l.h.gap x = 0) :
    HasDerivAt (l.A ℓ x) (l.R x + (-(ℓ * l.a x)) • (1 : Mat 10 10)) (x 0) := by
  refine ((((l.dM x).log (l.M_pos _ _).ne').const_mul (-ℓ)).exp.smul
    (amp_deriv (l.cR x) _ _)).congr_deriv ?_
  simp [l.M_self, l.γ_self, l.proj_eq hx, Micro.ampAlong_self]

/-! ## Uniform terminal contraction -/

private lemma sharp [NFAPI] [TransportAPI] :
    ∃ D : ℝ, ∀ (x : V 4) (t : ℝ), x 0 ≤ t →
      Real.exp (t - x 0) * ‖Micro.ampAlong (l.R ∘ l.γ x) (x 0) t‖ ≤ D := by
  obtain ⟨D, _, h⟩ := arc_bounds l.compact_z (Real.exp l.C)
  refine ⟨D, fun x t ht => ?_⟩
  have b := h (z := l.z ∘ l.γ x) (e := j1 l.d ∘ l.γ x) (ζ := l.ξ x)
    (s := x 0) (t := t)
    (fun u _ => ⟨(l.orbit x).arc u, _, l.gap_γ x u, rfl⟩)
    (fun _ _ _ _ => l.rad_ξ_mild x _ _)
  have hb := b.sharp.bound (sub_nonneg.mpr ht)
  rw [neg_neg, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [show l.R ∘ l.γ x = _ from funext (l.R_γ x)]
  exact hb

private lemma terminal [NFAPI] [TransportAPI] (hℓ : 0 ≤ ℓ) (hν : ℓ * l.ν < 1)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ T > 0, ∀ x, ‖l.A ℓ x (x 0 + T)‖ < ε := by
  obtain ⟨D, hD⟩ := l.sharp
  have he : Tendsto (fun T => Real.exp (T - ℓ * (l.C + l.ν * T)) * ε) atTop atTop := by
    apply Tendsto.atTop_mul_const hp
    apply Real.tendsto_exp_atTop.comp
    have h := tendsto_id.atTop_mul_const (sub_pos.mpr hν)
    exact (tendsto_atTop_add_const_right _ (-(ℓ*l.C)) h).congr
      (fun T => by dsimp; ring)
  obtain ⟨T, hT, bound⟩ :=
    ((eventually_gt_atTop 0).and (he.eventually (eventually_gt_atTop D))).exists
  refine ⟨T, hT, fun x => ?_⟩
  have h := (hD x (x 0 + T) (by linarith)).trans_lt bound
  rw [add_sub_cancel_left, Real.exp_sub, div_mul_eq_mul_div,
    mul_div_assoc, mul_lt_mul_iff_right₀ (Real.exp_pos _),
    lt_div_iff₀' (Real.exp_pos _)] at h
  rw [A, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, ← mul_neg]
  apply lt_of_le_of_lt _ h
  have hf := (neg_le_abs _).trans (l.log_M x (x 0 + T))
  rw [add_sub_cancel_left, abs_of_pos hT] at hf
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf hℓ))
    (norm_nonneg _)

/-! ## Change of fibre -/

private def J (x) := Hinge.jac Hinge.L (l.U x)

private lemma J_shift (x) : l.J (x + tx l.P 0) = l.J x :=
  congrArg (fun m => Hinge.jac Hinge.L (encode m)) (l.per_g x)

private lemma cd_J (x) : ContDiffAt ℝ 1 l.J x := by
  refine ContDiffAt.comp _ (g := Hinge.jac Hinge.L) ?_
    ((l.cd_U x).of_le (by decide))
  exact (((den_cd contDiffAt_id (l.good x)).div
    ((contDiffAt_const.mul (size_cd contDiffAt_id)).exp) (Hinge.dpos _).ne').sqrt
    (Hinge.cpos (l.good x)).ne').smul ((Hinge.cd _).fderiv_right (by decide))

def p := metricCoeff ∘ SmoothBranching.Gate.Auxiliary.stationSample l.g l.S

variable [NFAPI]

private lemma J_inv (x) : (l.J x).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (l.J x) (Hinge.bridge_m.jac_bij (l.good x))).toContinuousLinearEquiv,
    rfl⟩

private lemma evolution {x} (hx : l.h.gap x = 0) (v) :
    HasDerivAt (fun t => l.J (l.γ x t) (l.A ℓ x t *ᵥ v))
      (gen (l.p x) (l.k x) (l.a x) ℓ (l.J x v)) (x 0) := by
  have init : l.γ x (x 0) = x := (l.γ_self x).trans (l.proj_eq hx)
  have null := l.null_γ x (x 0)
  have dj : HasDerivAt (fun t => l.J (l.γ x t))
      (fderiv ℝ (Hinge.jac Hinge.L) (l.U (l.γ x (x 0)))
        (rayDU (l.z (l.γ x (x 0))) (l.ξ x (x 0)))) (x 0) :=
    (Hinge.bridge_m.diff (l.good _)).hasFDerivAt.comp_hasDerivAt _
      (f := fun t => l.U (l.γ x t)) ((l.orbit x).arc (x 0)).du
  have st : SmoothBranching.Gate.Auxiliary.stationSample l.g l.S (l.γ x (x 0)) = Hinge.slide (l.z (l.γ x (x 0))) :=
    (l.orbit x).st_eq _
  rw [init] at null dj st
  refine (dj.clm_apply ((l.dA ℓ hx).cmat_vec (hasDerivAt_const _ v))).congr_deriv ?_
  rw [ξ_self, init, A_self, one_mulVec, mulVec_zero, add_zero, add_mulVec,
    smul_mulVec, one_mulVec, p, Function.comp_apply, st]
  exact (Hinge.bridge_m.gen_eq (l.z x) null rfl ..).symm

private def F (x : V 4) (t) :=
  (Micro.cmatVecL (l.A ℓ x t)).comp (l.J x).inverse

private lemma cd_F {x} (hx : sp x ≠ 0) (t) :
    ContDiffAt ℝ 1 (uncurry (l.F ℓ)) (x,t) :=
  ((Micro.cmatVecL (ι := Fin 10) (κ := Fin 10) (𝕜 := ℝ)).contDiff.contDiffAt.comp _ (l.cd_A ℓ hx t)).clm_comp
    (((l.J_inv x).contDiffAt_map_inverse.comp _ (l.cd_J x)).viaAt (x := (x,t)) contDiffAt_fst rfl)

private lemma cF {x} (hx : sp x ≠ 0) : Continuous (l.F ℓ x) :=
  continuous_iff_continuousAt.mpr fun t => (l.cd_F ℓ hx t).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

private lemma F_J (x) (t) (v) :
    l.F ℓ x t (l.J x v) = l.A ℓ x t *ᵥ v := by
  change _ *ᵥ (l.J x).inverse (l.J x v) = _
  rw [(l.J_inv x).inverse_apply_self]

private lemma F_initial (x) : Injective (l.F ℓ x (x 0)) := by
  have eq : l.F ℓ x (x 0) = (l.J x).inverse := ContinuousLinearMap.ext fun v => by
    change l.A ℓ x (x 0) *ᵥ (l.J x).inverse v = _
    rw [A_self, one_mulVec]
  rw [eq]
  exact (l.J_inv x).inverse.injective

structure GoodFiber (B : V 4 → Fiber Einstein.Sym) : Prop where
  per : Periodic B (tx l.P 0)
  cd {x} : sp x ≠ 0 → ContDiffAt ℝ 1 B x
  pos {x} : sp x ≠ 0 → PosFiber (B x)
  lyap {x} : l.h.gap x = 0 → ∀ {b}, HasDerivAt (B ∘ l.γ x) b (x 0) →
    ∀ v, v ≠ 0 → b v v + 2 * B x v (gen (l.p x) (l.k x) (l.a x) ℓ v) < 0

lemma goodFiber [TransportAPI] (hℓ : 0 ≤ ℓ) (hν : ℓ * l.ν < 1) :
    ∃ B, l.GoodFiber ℓ B := by
  obtain ⟨ε, hε, small⟩ := Gramian.small_matrix 10
  obtain ⟨T, hT, terminal⟩ := l.terminal ℓ hℓ hν hε
  let B (x : V 4) := Gramian.metric (x 0) T (l.F ℓ x)
  refine ⟨B, fun x => Gramian.shift_metric (fun t => ?_),
    fun hx => Gramian.cd (cd_time _) (l.cd_F ℓ hx),
    fun hx => Gramian.pos (l.cF ℓ hx) hT (l.F_initial ℓ _),
    ?_⟩
  · rw [F, F, show tx l.P 0 0 = l.P from rfl, A_shift, J_shift]
  intro x hx b db v hv
  obtain ⟨v, rfl⟩ := (l.J_inv x).surjective v
  have init : l.γ x (x 0) = x := (l.γ_self x).trans (l.proj_eq hx)
  have init' : (B ∘ l.γ x) (x 0) = B x := congrArg B init
  rw [← init']
  refine Gramian.lyap (T := T) (F := l.F ℓ ∘ l.γ x)
    (fun t => l.cF ℓ (l.sp_ne (l.gap_γ x t))) (fun _ => rfl) db ?_
    (l.evolution ℓ hx v) (fun t u => ?_) ?_
  · rw [init, A_self, one_mulVec]
  · simp only [Function.comp_apply, init, l.F_J, mulVec_mulVec, l.A_comp]
  · simp only [Function.comp_apply, init, l.F_J, A_self, one_mulVec]
    exact small _ (terminal x) v (fun e => hv (by rw [e, map_zero]))

end Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Redshift
