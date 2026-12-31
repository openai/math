module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Driver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Elastic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.AmbientBunch

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationRate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.RateGauge
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Secant transport and bunching

We record the integration formula (and convergence) for scalar
transport along a sphere field. Differences in the support-speed
equation solve such transport by linearization along a secant.
This gives uniqueness as well as the starting point for a first-jet
estimate.

Specifically, apply this to the scaled split (`Seed.gap`); we get
a transport formula from seam zero to arbitrary times with good
control on all coefficients up to first derivatives.

We also derive stationary bunching and gauge consequences for the
drive and for this transport formula at parameter zero. See Ak3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set _root_.Filter Graph
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory

lemma nz {x : Ang} (h : rad x = 1) : x ≠ 0 := rad_pos_iff.mp (h.symm ▸ zero_lt_one)

namespace Transport

variable (B : Q → Ang) (a e : Q → ℝ)

/-- Foot, angular flow back to time zero (after projecting input). -/
def foot (q : Q) : Ang := (odeC B).flow q.1 (angle q.2) 0

def multiplier (q : Q) : ℝ := gain B a 0 q.1 (angle q.2)

def offset (q : Q) : ℝ :=
  ∫ s in (0 : ℝ)..q.1,
    gain B a s q.1 (angle q.2) * e (s, (odeC B).flow q.1 (angle q.2) s)

lemma offset_zero : offset B a 0 = 0 := by
  funext q
  simp only [offset, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero]

variable {B a e} {I : Set ℝ}

lemma rad_foot (h : SphereField.Good B 1 I) {q : Q} (ht : q.1 ∈ I) :
    rad (foot B q) = 1 :=
  h.rad_flow ht h.zero_mem (rad_angle q.2)

/-- Integration along a finite characteristic for a classical solution. -/
lemma formula {w : Q → ℝ} (h : SphereField.Good B 1 I)
    (ha : ∀ q : Q, q.1 ∈ I → rad q.2 = 1 → ContDiffAt ℝ 1 a q)
    (he : ∀ q : Q, q.1 ∈ I → rad q.2 = 1 → ContinuousAt e q)
    (hw : ∀ q : Q, q.1 ∈ I → rad q.2 = 1 → DifferentiableAt ℝ w q ∧
      fderiv ℝ w q (1, B q) = a q * w q + e q) (q : Q) (ht : q.1 ∈ I) :
    w (Aj.proj q) = multiplier B a q * w (0, foot B q) + offset B a e q := by
  let path (s) : Q := (s, (odeC B).flow q.1 (angle q.2) s)
  let g (s) := gain B a s q.1 (angle q.2)
  have hp {s} (hs : s ∈ I) : rad (path s).2 = 1 :=
    h.rad_flow ht hs (rad_angle q.2)
  have hl {s} (hs : s ∈ I) := h.lives ht hs (rad_angle q.2)
  have dp {s} (hs : s ∈ I) : HasDerivAt path (1, B (path s)) s :=
    (hasDerivAt_id' _).prodMk ((odeC_good B).hasDerivAt (hl hs))
  have ca {s} (hs : s ∈ I) : ContinuousAt (a ∘ path) s :=
    (ha (path s) hs (hp hs)).continuousAt.comp (dp hs).continuousAt
  have dg {s} (hs : s ∈ I) : HasDerivAt g (g s * -a (path s)) s := by
    have near : ∀ᶠ t in 𝓝 s, ContinuousAt (a ∘ path) t := by
      filter_upwards [(dp hs).continuousAt.eventually
        ((ha (path s) hs (hp hs)).eventually (by decide)),
        ((odeC_good B).isOpen_life _ _).mem_nhds (hl hs)] with t c l
      exact c.continuousAt.comp
        (continuousAt_id.prodMk ((odeC_good B).hasDerivAt l).continuousAt)
    obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp near
    have cu : ContinuousOn (a ∘ path) U :=
      fun _ hu => (show ContinuousAt _ _ from sub hu).continuousWithinAt
    have ci : ContinuousOn (a ∘ path) (uIcc s q.1) := fun _ hu =>
      (ca (h.interval.ordConnected.uIcc_subset hs ht hu)).continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_left ci.intervalIntegrable
      (cu.stronglyMeasurableAtFilter op _ mem) (ca hs)).exp
  have inc := h.interval.ordConnected.uIcc_subset h.zero_mem ht
  have de (s) (hs : s ∈ uIcc 0 q.1) :
      HasDerivAt (fun u => g u * w (path u)) (g s * e (path s)) s := by
    have hi := inc hs
    obtain ⟨dw, eq⟩ := hw (path s) hi (hp hi)
    have dw' := dw.hasFDerivAt.comp_hasDerivAt s (dp hi)
    rw [eq] at dw'
    have prod := (dg hi).mul dw'
    rw [Function.comp_apply, show g s * -a (path s) * w (path s) +
      g s * (a (path s) * w (path s) + e (path s)) = g s * e (path s) by rarith] at prod
    exact prod
  have ce : ContinuousOn (fun s => g s * e (path s)) (uIcc 0 q.1) := by
    intro s hs
    have hi := inc hs
    exact ((dg hi).continuousAt.mul
      ((he (path s) hi (hp hi)).comp (dp hi).continuousAt)).continuousWithinAt
  have eq : offset B a e q = g q.1 * w (path q.1) - g 0 * w (path 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt de ce.intervalIntegrable
  rw [eq, show g q.1 = 1 from gain_self .., one_mul,
    show path q.1 = Aj.proj q from Prod.ext rfl (Evolution.flow_self ..)]
  exact (add_sub_cancel _ _).symm

/-! Stability, here only at one derivative. -/

variable {ι : Type} {l : Filter ι} {v : ι → Q → Ang} {c f : ι → Q → ℝ}
variable (h : SphereField.Good B 1 univ) (hv : TendsCOn 1 l v B shell)

include h hv

lemma tends_flow {p : ℝ × Ang × ℝ} (hp : rad p.2.1 = 1) :
    TendsCAt 1 l (fun i => (odeC (v i)).flowMap) (odeC B).flowMap p := by
  have arc (t) := hv (t, (odeC B).flow p.1 p.2.1 t)
    (h.rad_flow (mem_univ _) (mem_univ _) hp)
  exact ((odeC_good B).tendsCAt_flowMap (D' := fun i => {q | ContDiffAt ℝ 1 (v i) q})
    (h.lives (mem_univ p.1) (mem_univ p.2.2) hp) (.of_forall fun _ => odeC_good _)
    le_rfl (by decide) (fun _ _ => (arc _).eventually_contDiffAt le_rfl (by decide))
    (fun _ _ => arc _)).1

lemma tends_foot : TendsCOn 1 l (fun i => foot (v i)) (foot B) shell := by
  intro q hq
  exact (tendsCAt_fst.prodMk
    ((tendsCAt_snd.post (contDiffAt_angle (nz hq))).prodMk (tendsCAt_fixed (c := (0 : ℝ))))).andThen
    (tends_flow h hv (p := (q.1, angle q.2, 0)) (rad_angle q.2))

variable (hc : TendsCOn 1 l c a shell)
include hc

lemma tends_gain {p : ℝ × Q} (hp : rad p.2.2 = 1) :
    TendsCAt 1 l (fun i r => gain (v i) (c i) r.1 r.2.1 r.2.2)
      (fun r => gain B a r.1 r.2.1 r.2.2) p := by
  let k (b : Q → Ang) (d : Q → ℝ) (r : (ℝ × Q) × ℝ) :=
    d (r.2, (odeC b).flowMap (r.1.2.1, r.1.2.2, r.2))
  refine (TendsCAt.integral (r := fun i => k (v i) (c i)) (r₀ := k B a) (x := p)
    tendsCAt_fst tendsCAt_snd.fst ?_ (by decide)).post Real.contDiff_exp.contDiffAt
  intro t _
  refine ((tendsCAt_snd (p := (p, t))).prodMk
    ((tendsCAt_fst.snd.fst.prodMk (tendsCAt_fst.snd.snd.prodMk tendsCAt_snd)).andThen
      (tends_flow h hv (p := (p.2.1, p.2.2, t)) hp))).andThen
      (hc _ ?_)
  exact h.rad_flow (mem_univ _) (mem_univ _) hp

lemma tends_multiplier :
    TendsCOn 1 l (fun i => multiplier (v i) (c i)) (multiplier B a) shell := by
  intro q hq
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk (Aj.cd_proj hq).tendsCAt).andThen
    (tends_gain h hv hc (p := (0, Aj.proj q)) (Aj.proj_mem _))

lemma tends_offset (hf : TendsCOn 1 l f e shell) :
    TendsCOn 1 l (fun i => offset (v i) (c i) (f i)) (offset B a e) shell := by
  let k (b : Q → Ang) (d g : Q → ℝ) (r : Q × ℝ) :=
    gain b d r.2 r.1.1 (angle r.1.2) * g (r.2, (odeC b).flow r.1.1 (angle r.1.2) r.2)
  intro q hq
  refine TendsCAt.integral (r := fun i => k (v i) (c i) (f i)) (r₀ := k B a e)
    (tendsCAt_fixed (c := (0 : ℝ))) tendsCAt_fst ?_ (by decide)
  intro s _
  have proj := tendsCAt_fst.post (l := l) (n := 1) (x := (q, s)) (Aj.cd_proj hq)
  exact ((tendsCAt_snd.prodMk proj).andThen
    (tends_gain h hv hc (p := (s, Aj.proj q)) (Aj.proj_mem _))).mul
    ((tendsCAt_snd.prodMk ((proj.fst.prodMk (proj.snd.prodMk tendsCAt_snd)).andThen
      (tends_flow h hv (p := (q.1, angle q.2, s)) (rad_angle q.2)))).andThen
      (hf _ (h.rad_flow (mem_univ _) (mem_univ _) (rad_angle q.2))))

end Transport

namespace Secant

open Graph.Elastic

variable (g : MetricFn) (f h : Q → ℝ)

/-- Segment, on jets, from h to f. -/
def point (q : Q) (s : ℝ) : Jet := (q, pair h q + s • (pair f q - pair h q))

def avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Jet → E) (q : Q) :=
  ∫ s in (0 : ℝ)..1, k (point f h q s)

def velocity : Q → Ang := HJ.Ambient.B (avg f h (angular g))
def coeff : Q → ℝ := avg f h (alpha g)

private lemma avg_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : Jet → E) :
    avg f f k = fun q => k (q, pair f q) := by
  funext q
  simp only [avg, point, sub_self, smul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]

lemma velocity_self :
    velocity g f f = HJ.Ambient.B (fun q => angular g (q, pair f q)) :=
  congrArg _ (avg_self ..)

lemma coeff_self : coeff g f f = fun q => alpha g (q, pair f q) :=
  avg_self ..

variable {f h} {q : Q}

private lemma point_pos (fp : 0 < f q) (hp : 0 < h q)
    (s : ℝ) (hs : s ∈ uIcc 0 1) : 0 < (point f h q s).2.1 :=
  (convex_Ioi (0 : ℝ)).add_smul_sub_mem hp fp (by rwa [uIcc_of_le zero_le_one] at hs)

private lemma point_deriv (s : ℝ) :
    HasDerivAt (point f h q) (0, pair f q - pair h q) s :=
  (hasDerivAt_const _ _).prodMk (by
    simpa only [one_smul] using
      (((hasDerivAt_id' s).smul_const (pair f q - pair h q)).const_add (pair h q)))

section

variable {ι : Type} {l : Filter ι} {F H : ι → Q → ℝ}
  (hf : TendsCAt 2 l F f q) (hh : TendsCAt 2 l H h q)

include hf hh

private lemma avg_tends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : Jet → E} (dk : ∀ s ∈ uIcc 0 1, ContDiffAt ℝ 1 k (point f h q s)) :
    TendsCAt 1 l (fun i => avg (F i) (H i) k) (avg f h k) q := by
  let integrand (f h : Q → ℝ) (p : Q × ℝ) := k (point f h p.1 p.2)
  refine TendsCAt.integral (r := fun i => integrand (F i) (H i)) (r₀ := integrand f h)
    (tendsCAt_fixed (c := (0 : ℝ))) (tendsCAt_fixed (c := (1 : ℝ))) ?_ (by decide)
  intro s hs
  have ef := (tendsCAt_fst (p := (q, s))).andThen (pair_tends (k := 1) hf)
  have eh := (tendsCAt_fst (p := (q, s))).andThen (pair_tends (k := 1) hh)
  exact (tendsCAt_fst.prodMk (eh.add (tendsCAt_snd.smul (ef.sub eh)))).post (dk s hs)

variable [SpeedAPI] {g : MetricFn} (gg : ContDiff ℝ 2 g) (gs : ∀ p, Sliced (g p))
  (hq : rad q.2 = 1) (fp : 0 < f q) (hp : 0 < h q)

include gg gs hq fp hp

lemma coeff_tends :
    TendsCAt 1 l (fun i => coeff g (F i) (H i)) (coeff g f h) q :=
  avg_tends hf hh fun s hs =>
    alpha_cd (k' := 2) (by decide) le_rfl (nz hq) (point_pos fp hp s hs)
      gg.contDiffAt (gs _) _

open Graph.HJ.Ambient in
lemma velocity_tends :
    TendsCAt 1 l (fun i => velocity g (F i) (H i)) (velocity g f h) q := by
  have ta : TendsCAt 1 l (fun i => avg (F i) (H i) (angular g)) (avg f h (angular g))
      (q.1, dir q.2) := by
    rw [dir_eq hq]
    exact avg_tends hf hh fun s hs => angular_cd (by decide) (nz hq) (point_pos fp hp s hs)
      (gg.contDiffAt.of_le (by decide)) (gs _) _
  have td : TendsCAt 1 l (fun _ p => (p.1, dir p.2)) (fun p => (p.1, dir p.2)) q :=
    tendsCAt_fst.prodMk (tendsCAt_snd.post (contDiffAt_dir (nz hq)))
  exact ((tendsCAt_snd.post (contDiff_chi.contDiffAt.of_le (by decide))).smul
    (td.andThen ta)).add (tendsCAt_snd.post (contDiff_beta.contDiffAt.of_le (by decide)))

end

section

variable [SpeedAPI] {g} (gg : ContDiff ℝ 2 g) (gs : ∀ p, Sliced (g p))
  (hq : rad q.2 = 1) (fp : 0 < f q) (hp : 0 < h q)

include gg gs hq fp hp

private lemma angular_cont :
    ContinuousOn (fun s => angular g (point f h q s)) (uIcc 0 1) := by
  intro s hs
  have c : ContinuousAt (angular g) (point f h q s) :=
    (angular_cd (by decide) (nz hq) (point_pos fp hp s hs) gg.contDiffAt (gs _) _).continuousAt
  exact (c.comp (point_deriv s).continuousAt).continuousWithinAt

lemma tangent : q.2 ⬝ᵥ velocity g f h q = 0 := by
  have e : velocity g f h q = avg f h (angular g) q := HJ.Ambient.B_eq hq
  rw [e, avg]
  let L : Ang →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun x => q.2 ⬝ᵥ x, dotProduct_add _⟩,
      fun m => dotProduct_smul m _⟩
  change L _ = 0
  have hz (s) : L (angular g (point f h q s)) = 0 := by
    have h' : angle q.2 ⬝ᵥ angular g (point f h q s) = 0 := angular_tangent g (point f h q s)
    rwa [angle_eq hq] at h'
  rw [← L.intervalIntegral_comp_comm (angular_cont gg gs hq fp hp).intervalIntegrable]
  simp only [hz, intervalIntegral.integral_zero]

lemma residual :
    Aj.res (speed g) f q - Aj.res (speed g) h q =
      (fderiv ℝ f q - fderiv ℝ h q) (1, velocity g f h q)
        - coeff g f h q * (f q - h q) := by
  let j := fderiv ℝ f q - fderiv ℝ h q
  let r := f q - h q
  let b (s) := angular g (point f h q s)
  let a (s) := alpha g (point f h q s)
  have der (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun t => speed g (point f h q t)) (j (1, b s) - a s * r) s := by
    have hd : DifferentiableAt ℝ (speed g) (point f h q s) :=
      (speed_cd (by decide) (nz hq) (point_pos fp hp s hs) gg.contDiffAt (gs _) _)
        |>.differentiableAt (by decide)
    have eq : fderiv ℝ (speed g) (point f h q s) (0, r, j) = j (1, b s) - a s * r :=
      fderiv_speed (point_pos fp hp s hs) (gs _) hd r j
    rw [← eq]
    exact hd.hasFDerivAt.comp_hasDerivAt _ (point_deriv s)
  have ca : ContinuousOn a (uIcc 0 1) := by
    intro s hs
    have c : ContDiffAt ℝ 1 (alpha g) (point f h q s) :=
      alpha_cd (k' := 2) (by decide) le_rfl (nz hq)
        (point_pos fp hp s hs) gg.contDiffAt (gs _) _
    exact (c.continuousAt.comp (point_deriv s).continuousAt).continuousWithinAt
  have cb : ContinuousOn (fun s => ((1 : ℝ), b s)) (uIcc 0 1) :=
    continuousOn_const.prodMk (angular_cont gg gs hq fp hp)
  have ia : IntervalIntegrable (fun s => a s * r) volume 0 1 :=
    (ca.mul continuousOn_const).intervalIntegrable
  have ib : IntervalIntegrable (fun s => j (1, b s)) volume 0 1 :=
    (j.continuous.comp_continuousOn cb).intervalIntegrable
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der (ib.sub ia)
  have pair : (∫ s in (0 : ℝ)..1, ((1 : ℝ), b s)) = (1, velocity g f h q) := by
    refine Prod.ext ?_ ?_
    · refine ((ContinuousLinearMap.fst ℝ ℝ Ang).intervalIntegral_comp_comm
        cb.intervalIntegrable).symm.trans ?_
      change ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    · exact ((ContinuousLinearMap.snd ℝ ℝ Ang).intervalIntegral_comp_comm
        cb.intervalIntegrable).symm.trans
        (show velocity g f h q = avg f h (angular g) q from HJ.Ambient.B_eq hq).symm
  rw [intervalIntegral.integral_sub ib ia,
    j.intervalIntegral_comp_comm cb.intervalIntegrable, pair,
    intervalIntegral.integral_mul_const] at eq
  simp only [point, one_smul, add_sub_cancel, zero_smul, add_zero] at eq
  exact eq.symm

end

variable [SpeedAPI] {g} (gg : ContDiff ℝ 2 g) (gs : ∀ p, Sliced (g p))
  {I : Set ℝ} (hi : IsPreconnected I) (hz : 0 ∈ I)
  {F H : RadGraph} (hf : F.Reg 2 I) (hh : H.Reg 2 I)

include gg gs hf hh

lemma coeff_cd (q : Q) (ht : q.1 ∈ I) (hq : rad q.2 = 1) :
    ContDiffAt ℝ 1 (coeff g F.r H.r) q :=
  (coeff_tends (l := (⊤ : Filter ℕ)) (hf.cd ht hq).tendsCAt (hh.cd ht hq).tendsCAt
    gg gs hq (hf.pos ht hq) (hh.pos ht hq)).contDiffAt

include hi hz

lemma field : SphereField.Good (velocity g F.r H.r) 1 I where
  cd ht hx := (velocity_tends (l := (⊤ : Filter ℕ)) (hf.cd ht hx).tendsCAt
    (hh.cd ht hx).tendsCAt gg gs hx (hf.pos ht hx) (hh.pos ht hx)).contDiffAt
  tangent ht hx := tangent gg gs hx (hf.pos ht hx) (hh.pos ht hx)
  one_le := le_rfl
  le_infty := by decide
  interval := hi
  zero_mem := hz

/-- Two classical radial graphs with same support speed, agreeing on
the initial sphere, agree on sphere. -/
lemma unique
    (eq : ∀ q : Q, q.1 ∈ I → rad q.2 = 1 →
      speed g (F.jet q) = speed g (H.jet q))
    (ini : ∀ x, rad x = 1 → F.r (0, x) = H.r (0, x))
    (q : Q) (ht : q.1 ∈ I) (hq : rad q.2 = 1) :
    F.r q = H.r q := by
  have hg := field gg gs hi hz hf hh
  have sol := Transport.formula (w := F.r - H.r) (e := 0) hg
    (coeff_cd gg gs hf hh) (fun _ _ _ => continuousAt_const)
  have eqn := sol (fun p hp hw => by
    have df : DifferentiableAt ℝ F.r p := (hf.cd hp hw).differentiableAt (by decide)
    have dh : DifferentiableAt ℝ H.r p := (hh.cd hp hw).differentiableAt (by decide)
    refine ⟨df.sub dh, ?_⟩
    rw [fderiv_sub df dh, Pi.zero_apply, add_zero]
    exact sub_eq_zero.mp ((residual gg gs hw (hf.pos hp hw) (hh.pos hp hw)).symm.trans
      (sub_eq_zero.mpr (eq p hp hw)))) q ht
  rw [Aj.proj_eq hq, Pi.sub_apply, Pi.sub_apply, ini _ (Transport.rad_foot hg ht),
    sub_self, mul_zero, zero_add, Transport.offset_zero] at eqn
  exact sub_eq_zero.mp eqn

end Secant

/-! ## Along the drive -/

lemma bounds_rim {x : ℝ} (h : x ∈ bounds) : World.rim < x :=
  lt_trans (by unfold World.rim; norm_num) h.1

lemma ceiling (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

namespace Drive

/-- Adjusted rate in gauge L. -/
def rate (d : Drive) (u : Knob) (L : Q → ℝ) :=
  Aj.rate (d.B u) (d.a u) L

namespace OK

variable {d : Drive} (h : d.OK)
include h

lemma P_pos : 0 < d.P := h.pin.P_pos

lemma rim (u) {q : Q} (hq : rad q.2 = 1) : World.rim < d.r u q :=
  bounds_rim (h.range u hq)

lemma pos (u) {q : Q} (hq : rad q.2 = 1) : 0 < d.r u q :=
  World.rim_pos.trans (h.rim u hq)

lemma r_cd (u) : ContDiff ℝ (d.k + 10 : ℕ) (d.r u) :=
  contDiff_iff_contDiffAt.mpr fun q => (h.r_tends u q).contDiffAt

lemma g_cd (u) : ContDiff ℝ (d.k + 10 : ℕ) (d.g u) :=
  contDiff_iff_contDiffAt.mpr fun p => (h.g_tends u p).contDiffAt

lemma reg (u) : (d.Γ u).Reg 2 univ :=
  ⟨fun {t x} _ => h.pos u (q := (t, x)),
    fun _ _ => (h.r_cd u).contDiffAt.of_le (by norm_cast; omega)⟩

end OK
end Drive

/-- The Aj gauge at zero, with room for storing the quadratic term. -/
structure Seed (d : Drive) where
  L : Q → ℝ
  D : Q → ℝ

namespace Seed

variable {d : Drive} (s : Seed d)

structure OK : Prop where
  drive : d.OK
  gauge : Aj.Gauge (d.k + 5) d.P (speed (d.g 0)) (d.r 0) (d.B 0) (d.a 0) d.scene.pin s.L s.D

def factor : ℝ := d.c / s.L (0, d.src)

def ht (u : Knob) : ℝ := s.factor * Real.sqrt u

/-- Gap for a positive path parameter, normalized to be near one
at the pin. -/
def gap (u : Knob) (q : Q) : ℝ :=
  (s.ht u)⁻¹ * (d.r 0 q - d.r u q) / s.L q

def v (u : Knob) := s.gap u ∘ Aj.proj

/-- Adjusted secant rate. -/
def vel (d : Drive) (u : Knob) :=
  Secant.velocity (d.g 0) (d.r 0) (d.r u)

def coeff (d : Drive) (u : Knob) :=
  Secant.coeff (d.g 0) (d.r 0) (d.r u)

def rate (u : Knob) := Aj.rate (vel d u) (coeff d u) s.L

def force (u : Knob) (q : Q) : ℝ :=
  (s.ht u)⁻¹ * (speed (d.g u) ((d.Γ u).jet q) - speed (d.g 0) ((d.Γ u).jet q)) / s.L q

def foot (d : Drive) (u : Knob) := Transport.foot (vel d u)
def m (u : Knob) := Transport.multiplier (vel d u) (s.rate u)
def error (u : Knob) := Transport.offset (vel d u) (s.rate u) (s.force u)

lemma vel_zero (d : Drive) : vel d 0 = d.B 0 := Secant.velocity_self ..
lemma coeff_zero (d : Drive) : coeff d 0 = d.a 0 := Secant.coeff_self ..

lemma rate_zero : s.rate 0 = d.rate 0 s.L := by rw [rate, vel_zero, coeff_zero]; rfl

lemma foot_zero (d : Drive) : foot d 0 = Transport.foot (d.B 0) := by rw [foot, vel_zero]

lemma m_zero : s.m 0 = Transport.multiplier (d.B 0) (d.rate 0 s.L) := by
  rw [m, vel_zero, rate_zero]

lemma ht_zero : s.ht 0 = 0 := by simp [ht]

lemma ht_sq (u : Knob) : s.ht u ^ 2 = s.factor ^ 2 * u := by
  rw [ht, mul_pow, Real.sq_sqrt u.2.1]

lemma ht_cont : Continuous s.ht :=
  continuous_const.mul continuous_subtype_val.sqrt

lemma v_eq (u) {q : Q} (hq : rad q.2 = 1) : s.v u q = s.gap u q :=
  congrArg _ (Aj.proj_eq hq)

lemma v_angle (u t x) : s.v u (t, angle x) = s.v u (t, x) :=
  s.v_eq u (q := (t, angle x)) (rad_angle x)

namespace OK

variable {s} (h : s.OK)
include h

lemma factor_pos : 0 < s.factor := div_pos h.drive.c_pos (h.gauge.pos _)

lemma ht_pos {u : Knob} (hu : 0 < u) : 0 < s.ht u :=
  mul_pos h.factor_pos (Real.sqrt_pos.2 hu)

lemma ht_mono : Monotone s.ht :=
  fun _ _ hab => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) h.factor_pos.le

lemma ht_lim : Tendsto s.ht (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨s.ht_zero ▸ s.ht_cont.continuousWithinAt, eventually_mem_nhdsWithin.mono
      fun _ hu => h.ht_pos hu⟩

lemma slow (p) : TendsCAt 3 (𝓝[>] 0) (fun u => (s.ht u)⁻¹ • (d.g u - d.g 0)) 0 p := by
  have ha := (tendsCAt_fixed (c := s.factor⁻¹)).smul (h.drive.slow p)
  simp only [ht, mul_inv, mul_smul]
  simpa only [Pi.zero_apply, smul_zero] using! ha

lemma gap_cd (u) : ContDiff ℝ 1 (s.gap u) :=
  (contDiff_const.mul
    (((h.drive.r_cd 0).sub (h.drive.r_cd u)).of_le (by norm_cast; omega))).div
    (h.gauge.L_cd.of_le (by norm_cast; omega)) (fun q => (h.gauge.pos q).ne')

lemma v_cd (u) {q : Q} (hq : rad q.2 = 1) : ContDiffAt ℝ 1 (s.v u) q :=
  (h.gap_cd u).contDiffAt.comp q (Aj.cd_proj hq)

lemma v_period (u) : Function.Periodic (s.v u) (d.P, 0) := by
  intro q
  change s.gap u (Aj.proj _) = s.gap u _
  have e : Aj.proj (q + (d.P, 0)) = Aj.proj q + (d.P, 0) := by
    apply Prod.ext
    · rfl
    · change angle (_ + 0) = angle _ + 0
      rw [add_zero, add_zero]
  rw [e, gap, gap, h.drive.sheet, h.drive.sheet, h.gauge.L_period]

private lemma cd2 : ContDiff ℝ 2 (d.g 0) :=
  (h.drive.g_cd _).of_le (by norm_cast; omega)

private lemma dL : ContDiff ℝ (1 + 1) s.L :=
  h.gauge.L_cd.of_le (by norm_cast; omega)

variable [SpeedAPI]

lemma split : Tendsto (fun u => s.v u (0, d.src)) (𝓝[>] 0) (𝓝 1) := by
  have hc := h.drive.c_pos.ne'
  rw [← div_self hc]
  refine (h.drive.split.div_const d.c).congr' (.of_forall fun u => ?_)
  dsimp only
  rw [s.v_eq _ (q := (0, d.src)) h.drive.pin.dynamics.rad_src, gap, ht, factor, mul_inv,
    inv_div]
  have hn := (h.gauge.pos (0, d.src)).ne'
  field_simp

lemma field (u) : SphereField.Good (vel d u) 1 univ :=
  Secant.field h.cd2 (h.drive.sliced _) isPreconnected_univ (mem_univ _)
    (h.drive.reg _) (h.drive.reg _)

lemma rad_foot (u q) : rad (foot d u q) = 1 :=
  Transport.rad_foot (h.field _) (mem_univ _)

lemma rate_cd (u) (q : Q) (hq : rad q.2 = 1) :
    ContDiffAt ℝ 1 (s.rate u) q :=
  Aj.cd_rate (Secant.coeff_cd h.cd2 (h.drive.sliced _) (h.drive.reg _) (h.drive.reg _)
    q (mem_univ _) hq) ((h.field u).cd (mem_univ _) hq)
    h.dL.contDiffAt (h.gauge.pos _)

lemma force_ca (u) (q : Q) (hq : rad q.2 = 1) : ContinuousAt (s.force u) q := by
  have j : ContDiffAt ℝ 1 (d.Γ u).jet q :=
    jet_cd (h.drive.r_cd _).contDiffAt (by norm_cast; omega)
  have cs (w) : ContinuousAt (speed (d.g w)) ((d.Γ u).jet q) :=
    (speed_cd (ceiling _) (nz hq) (h.drive.pos u hq) (h.drive.g_cd w).contDiffAt
      (h.drive.sliced _ _) _).continuousAt
  exact (continuousAt_const.mul
    (((cs u).sub (cs 0)).comp j.continuousAt)).div
    (h.dL.continuous.continuousAt) (h.gauge.pos _).ne'

lemma gap_transport (u) (q : Q) (hq : rad q.2 = 1) :
    fderiv ℝ (s.gap u) q (1, vel d u q) = s.rate u q * s.gap u q + s.force u q := by
  have res : speed (d.g 0) ((d.Γ 0).jet q) - speed (d.g 0) ((d.Γ u).jet q) =
      (fderiv ℝ (d.r 0) q - fderiv ℝ (d.r u) q) (1, vel d u q)
        - coeff d u q * (d.r 0 q - d.r u q) :=
    Secant.residual h.cd2 (h.drive.sliced _) hq (h.drive.pos 0 hq) (h.drive.pos u hq)
  have eid : (fun p => s.gap u p * s.L p) =
      (fun p => (s.ht u)⁻¹ * (d.r 0 - d.r u) p) :=
    funext fun p => div_mul_cancel₀ _ (h.gauge.pos p).ne'
  have dr (w) := (h.drive.r_cd w).differentiable (by norm_cast) q
  have de := congrArg (fun f => fderiv ℝ f q (1, vel d u q)) eid
  rw [fderiv_fun_mul ((h.gap_cd u).differentiable (by decide) q)
      (h.dL.differentiable (by decide) q), fderiv_const_mul ((dr 0).sub (dr u)),
      fderiv_sub (dr 0) (dr u)] at de
  simp only [add_apply, smul_apply, smul_eq_mul] at de
  have hn := (h.gauge.pos q).ne'
  rw [h.drive.null _ _ hq] at res
  rw [rate, Aj.rate, force, h.drive.null _ _ hq, res]
  apply mul_right_cancel₀ hn
  rw [add_mul, div_mul_cancel₀ _ hn, sub_mul, sub_mul, div_mul_eq_mul_div,
    div_mul_cancel₀ _ hn]
  have eg : s.gap u q * s.L q = (s.ht u)⁻¹ * (d.r 0 q - d.r u q) := congrFun eid q
  rarith [de, eg * coeff d u q]

lemma formula (u q) :
    s.v u q = s.m u q * s.v u (0, foot d u q) + s.error u q := by
  rw [s.v_eq u (q := (0, foot d u q)) (h.rad_foot u q)]
  exact Transport.formula (h.field u) (fun p _ => h.rate_cd u p)
    (fun p _ => h.force_ca u p) (fun p _ hp =>
      ⟨(h.gap_cd u).differentiable (by decide) _, h.gap_transport _ _ hp⟩)
    q (mem_univ _)

/-! Convergence of the transport formula. -/

omit [SpeedAPI] in
private lemma r_tends (q) : TendsCAt (1 + 1) (𝓝[>] 0) d.r (d.r 0) q :=
  ((h.drive.r_tends 0 q).filter_mono nhdsWithin_le_nhds).of_le (by norm_cast; omega)

private lemma vel_tends :
    TendsCOn 1 (𝓝[>] 0) (vel d) (vel d 0) shell := by
  intro q hq
  have hr := h.r_tends q
  exact Secant.velocity_tends hr.contDiffAt.tendsCAt hr h.cd2 (h.drive.sliced _) hq
    (h.drive.pos _ hq) (h.drive.pos _ hq)

private lemma rate_tends :
    TendsCOn 1 (𝓝[>] 0) s.rate (s.rate 0) shell := by
  intro q hq
  have hr := h.r_tends q
  have hc := Secant.coeff_tends hr.contDiffAt.tendsCAt hr h.cd2 (h.drive.sliced _) hq
    (h.drive.pos _ hq) (h.drive.pos _ hq)
  exact hc.sub (((h.dL.contDiffAt.fderiv_right le_rfl).tendsCAt.clm_apply
    (tendsCAt_fixed.prodMk (h.vel_tends q hq))).div
    ((h.dL.of_le (by decide)).contDiffAt.tendsCAt) (h.gauge.pos _).ne')

private lemma force_tends :
    TendsCOn 1 (𝓝[>] 0) s.force 0 shell := by
  intro q hq
  have hg := ((h.drive.g_tends 0 (Elastic.loc ((d.Γ 0).jet q))).of_le
    (show (1 : ℕ∞ω) ≤ _ by norm_cast; omega)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hr := h.r_tends q
  have he := speed_negligible (c := fun u => (s.ht u)⁻¹) (j := (d.Γ 0).jet q)
    (by decide) (nz hq) (h.drive.pos 0 hq) (h.drive.sliced _ _) hg
    hg.contDiffAt.tendsCAt ((h.slow _).of_le (by decide))
  have conv := ((tendsCAt_id.prodMk (Elastic.pair_tends hr)).andThen he).div
    ((h.dL.of_le (by decide)).contDiffAt.tendsCAt) (h.gauge.pos _).ne'
  simpa only [zero_div] using! conv

lemma foot_tends :
    TendsCOn 1 (𝓝[>] 0) (foot d) (foot d 0) shell :=
  Transport.tends_foot (h.field 0) h.vel_tends

lemma m_tends :
    TendsCOn 1 (𝓝[>] 0) s.m (s.m 0) shell :=
  Transport.tends_multiplier (h.field 0) h.vel_tends h.rate_tends

lemma error_tends :
    TendsCOn 1 (𝓝[>] 0) s.error 0 shell := by
  rw [← Transport.offset_zero (vel d 0) (s.rate 0)]
  exact Transport.tends_offset (h.field 0) h.vel_tends h.rate_tends h.force_tends

end OK

end Seed

/-! ## Bunching along the drive -/

namespace Drive

/-- A choice of gauge width for one of the stationary models. -/
structure Width (d : Drive) (L : Q → ℝ) : Prop where
  cd : ContDiff ℝ (d.k + 4 : ℕ) L
  period : Function.Periodic L (d.P, 0)
  pos (q : Q) : rad q.2 = 1 → 0 < L q

namespace OK

variable {d : Drive} (h : d.OK)
include h

lemma b_period (u) : Function.Periodic (d.b u) (d.P, 0) := by
  intro q
  rw [b, jet_shift (h := d.Γ u) (h' := d.Γ u) (h.sheet u),
    angular_shift (h.metric u)]
  rfl

lemma a_period (u) : Function.Periodic (d.a u) (d.P, 0) := by
  intro q
  rw [a, jet_shift (h := d.Γ u) (h' := d.Γ u) (h.sheet u),
    alpha_shift (h.metric u)]
  rfl

lemma B_period (u) : Function.Periodic (d.B u) (d.P, 0) := by
  rintro ⟨t, x⟩
  rw [Prod.mk_add_mk, add_zero]
  refine HJ.Ambient.B_period (fun t x _ => ?_) _ _
  simpa only [Prod.mk_add_mk, add_zero] using h.b_period u (t, x)

lemma rate_period (u) (L) (hl : Function.Periodic L (d.P, (0:Ang))) :
    Function.Periodic (d.rate u L) (d.P, 0) :=
  Aj.period_rate (h.a_period _) (h.B_period _) hl

lemma jet_tends (u q) :
    TendsCAt (d.k + 9 : ℕ) (𝓝 u) (fun v => (d.Γ v).jet) (d.Γ u).jet q :=
  tendsCAt_id.prodMk (Elastic.pair_tends ((h.r_tends u q).of_le (by norm_cast)))

variable [SpeedAPI]

lemma b_tends (u) : TendsCOn (d.k + 9 : ℕ) (𝓝 u) d.b (d.b u) shell := by
  intro q hq
  let j := (d.Γ u).jet q
  have vel : TendsCAt (d.k + 10 : ℕ) (𝓝 u) (fun v => velocity (d.g v)) (velocity (d.g u)) j :=
    (Elastic.readout_tends (j := j) (nz hq) (h.g_tends u _)).post
      (velocityAt_cd (ceiling _) (h.sliced _ _) (nz hq) (h.pos _ hq) _)
  have ang : TendsCAt (d.k + 10 : ℕ) (𝓝 u) (fun v => angular (d.g v)) (angular (d.g u)) j :=
    (tendsCAt_fst.snd.prodMk (tendsCAt_snd.fst.prodMk vel)).post
      (turn_cd (nz hq) (h.pos _ hq) _)
  exact (h.jet_tends u q).andThen (ang.of_le (by norm_cast; omega))

lemma B_tends (u q) : TendsCAt (d.k + 9 : ℕ) (𝓝 u) d.B (d.B u) q :=
  HJ.Ambient.tends_B (ceiling _) (fun t x => h.b_tends u (t, x)) q

lemma a_tends (u) : TendsCOn (d.k + 9 : ℕ) (𝓝 u) d.a (d.a u) shell := by
  intro q hq
  have hs := speed_tends (j := (d.Γ u).jet q) (ceiling _) (nz hq)
    (h.pos _ hq) (h.sliced _ _) (h.g_tends u _)
  exact (h.jet_tends u q).andThen
    ((hs.fderiv_right (by norm_cast)).clm_apply tendsCAt_fixed).neg

lemma B_cd (u) : ContDiff ℝ (d.k + 9 : ℕ) (d.B u) :=
  contDiff_iff_contDiffAt.mpr fun q => (h.B_tends u q).contDiffAt

lemma field (u) : SphereField.Good (d.B u) (d.k + 9 : ℕ) univ where
  cd _ _ := (h.B_cd _).contDiffAt
  tangent {t x} _ hx := by
    have e : angle x ⬝ᵥ d.b u (t, x) = 0 := angular_tangent (d.g u) ((d.Γ u).jet (t, x))
    rw [B, HJ.Ambient.B_eq hx]
    rwa [angle_eq hx] at e
  one_le := by norm_cast; omega
  le_infty := ceiling _
  interval := isPreconnected_univ
  zero_mem := mem_univ _

lemma rate_tends {ι : Type} {l : Filter ι} {u : ι → Knob} {u₀ : Knob}
    (hu : Tendsto u l (𝓝 u₀)) {q : Q} (hq : rad q.2 = 1)
    {L : ι → Q → ℝ} {L₀ : Q → ℝ} (hl : TendsCAt (d.k + 4 : ℕ) l L L₀ q) (hp : 0 < L₀ q) :
    TendsCAt (d.k + 3 : ℕ) l (fun i => d.rate (u i) (L i)) (d.rate u₀ L₀) q := by
  have le : ((d.k + 3 : ℕ) : ℕ∞ω) ≤ (d.k + 9 : ℕ) := by norm_cast; omega
  have vec := (tendsCAt_fixed (c := (1 : ℝ))).prodMk (((h.B_tends u₀ q).reindex hu).of_le le)
  exact (((h.a_tends u₀ q hq).reindex hu).of_le le).sub
    (((hl.fderiv_right (by norm_cast)).clm_apply vec).div (hl.of_le (by norm_cast; omega)) hp.ne')

lemma rate_cd (u) {L} (hl : d.Width L) (q) (hq : rad q.2 = 1) :
    ContDiffAt ℝ (d.k + 3 : ℕ) (d.rate u L) q :=
  (h.rate_tends tendsto_id hq hl.cd.contDiffAt.tendsCAt (hl.pos _ hq)).contDiffAt

lemma bunch (u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 → ∀ j ∈ Icc 1 (d.k + 4),
      gain (d.B u) (d.a u) 0 (n * d.P) x * ‖NS.jacStep (d.B u) (n * d.P) 0 x‖ ^ j < ε := by
  have hu : 0 ≤ u := u.2.1
  rcases hu.eq_or_lt with e|e
  · subst u; exact h.pin.dynamics.bunch h.pin.rates he
  obtain ⟨T, hT⟩ := h.strict u e ε he
  filter_upwards [((tendsto_natCast_atTop_atTop.atTop_mul_const h.P_pos).eventually
    (eventually_ge_atTop T))] with n hn x hx j hj
  exact hT _ _ _ (by rwa [sub_zero]) hx _ hj.2

lemma adjusted_bunch (u) {L} (hl : d.Width L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 → ∀ j ∈ Icc 1 (d.k + 4),
      gain (d.B u) (d.rate u L) 0 (n * d.P) x * ‖NS.jacStep (d.B u) (n * d.P) 0 x‖ ^ j < ε := by
  let S := {x : Ang | rad x = 1}
  have c : ContinuousOn (fun p => L (0, p.1) / L (0, p.2)) (S ×ˢ S) :=
    (hl.cd.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.div
      (hl.cd.continuous.comp (continuous_const.prodMk continuous_snd)).continuousOn
      (fun p hp => (hl.pos (0, p.2) hp.2).ne')
  obtain ⟨C, hC⟩ := (((isCompact_rad_eq _).prod (isCompact_rad_eq _)).image_of_continuousOn c)
    |>.bddAbove
  have pos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [h.bunch u (div_pos he pos)] with n hn x hx j hj
  have eq : L (n * d.P, x) = L (0, x) := by
    simpa only [Prod.smul_mk, smul_zero, nsmul_eq_mul, Prod.mk_add_mk, zero_add, add_zero]
      using hl.period.nsmul n (0, x)
  rw [Drive.rate, Aj.gain_rate (h.field u).one
    (fun q hq => (h.a_tends u q hq).contDiffAt.continuousAt)
    (fun _ _ => hl.cd.contDiffAt.of_le (by norm_cast; omega)) hl.pos _ _ hx,
    eq, mul_div_assoc, mul_right_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (gain_pos ..).le (pow_nonneg (norm_nonneg _) _)))
    ((lt_div_iff₀ pos).mp (hn _ hx _ hj))
  exact (hC ⟨(_, x), ⟨(h.field u).rad_flow (mem_univ _) (mem_univ _) hx, hx⟩, rfl⟩).trans
    (le_max_left ..)

lemma exists_strict_width (u : Knob) (hu : 0 < u) :
    ∃ L, d.Width L ∧ ∀ q : Q, rad q.2 = 1 → d.rate u L q < 0 := by
  obtain ⟨T, hT⟩ := h.strict u hu 1 zero_lt_one
  have hint (t x) (hx : rad x = 1) :
      1 * (∫ v in t - max T 1..t, d.a u (v, (odeC (d.B u)).flow t x v)) < 0 := by
    have e := hT (t - max T 1) t x (by rw [sub_sub_cancel]; exact le_max_left ..)
      hx 0 (Nat.zero_le _)
    rw [pow_zero, mul_one] at e
    rwa [one_mul, ← Real.exp_lt_one_iff]
  obtain ⟨L, cd, per, pos, neg⟩ := Aj.strictGauge (P := d.P) (h.field u)
    (fun t x => by simpa only [Prod.mk_add_mk, add_zero] using h.B_period u (t, x))
    (fun q hq => (h.a_tends u q hq).contDiffAt)
    (fun t x _ => by simpa only [Prod.mk_add_mk, add_zero] using h.a_period u (t, x))
    (zero_lt_one.trans_le (le_max_right ..)) hint
  refine ⟨L, ⟨cd.of_le (by norm_cast; omega), per, fun q _ => pos q⟩, fun q hq => ?_⟩
  simpa only [one_mul] using! neg q hq

theorem tests (u) {L} (hl : d.Width L)
    (hn : ∀ q : Q, rad q.2 = 1 → d.rate u L q ≤ 0) :
    HJ.Ambient.SphereTests (d.b u) (d.rate u L) d.P (d.k + 4) where
  pos := h.P_pos
  cd := (h.B_cd u).of_le (by norm_cast; omega)
  field := (h.field u).one
  a_cd t x hx := (h.rate_cd u hl (t, x) hx).of_le (by norm_cast; omega)
  nonpos t x := hn (t, x)
  bunch _ := h.adjusted_bunch u hl

theorem family {L : Knob → Q → ℝ} (hl : ∀ u, d.Width (L u))
    (hc : ∀ u q, TendsCAt (d.k + 4 : ℕ) (𝓝 u) L (L u) q)
    (hn : ∀ u (q : Q), rad q.2 = 1 → d.rate u (L u) q ≤ 0) :
    HJ.Ambient.Family d.b (fun u => d.rate u (L u)) d.P (d.k + 4) where
  test u := h.tests u (hl u) (hn u)
  b_period u t x := by
    change d.B u _ = d.B u _
    simpa only [Prod.mk_add_mk, add_zero] using h.B_period u (t, x)
  a_period K u := HJ.Ambient.A_period (K := K) fun t x _ => by
    simpa only [Prod.mk_add_mk, add_zero] using h.rate_period u _ (hl u).period (t, x)
  b_tends u q := (h.B_tends u q).of_le (by norm_cast; omega)
  a_tends K u := HJ.Ambient.tends_A (by decide) (fun t x hx =>
    (h.rate_tends tendsto_id hx (hc u (t, x)) ((hl u).pos _ hx)).of_le
      (by norm_cast; omega)) K

end OK
end Drive

/-! ## Limit coefficients at the pin

After gauge adjustment, the zero member has no gain at all at
the pin, strict loss off it. The bunching still controls derivatives.
-/

namespace Seed.OK

variable {d : Drive} {s : Seed d} (h : s.OK)
include h

lemma width : d.Width s.L :=
  ⟨h.gauge.L_cd.of_le (by norm_cast; omega), h.gauge.L_period, fun q _ => h.gauge.pos q⟩

variable [SpeedAPI]

lemma foot_pin (t) : Seed.foot d 0 (t, d.scene.pin t) = d.src := by
  rw [foot_zero, Transport.foot, angle_eq (h.drive.pin.rad_pin t)]
  exact h.drive.pin.field.label_φ (mem_univ t) h.drive.pin.dynamics.rad_src

lemma m_pin (t) : s.m 0 (t, d.scene.pin t) = 1 := by
  rw [m_zero, Transport.multiplier, angle_eq (h.drive.pin.rad_pin t), gain]
  have pv (u) : d.rate 0 s.L (u, (odeC (d.B 0)).flow t (d.scene.pin t) u) = 0 := by
    have eq : (odeC (d.B 0)).flow t (d.scene.pin t) u = d.scene.pin u :=
      h.drive.pin.field.flow_φ (mem_univ _) (mem_univ _) h.drive.pin.dynamics.rad_src
    rw [eq]
    exact h.gauge.zero u
  simp only [pv, intervalIntegral.integral_zero, Real.exp_zero]

lemma m_lt {t} (ht : 0 < t) {x} (hx : rad x = 1) (hne : x ≠ d.scene.pin t) :
    s.m 0 (t, x) < 1 := by
  rw [m_zero, Transport.multiplier, angle_eq hx, gain, Real.exp_lt_one_iff]
  let y (u) := (odeC (d.B 0)).flow t x u
  have hy (u) : rad (y u) = 1 :=
    (h.drive.field 0).rad_flow (mem_univ _) (mem_univ _) hx
  have cy (u) : ContinuousAt y u :=
    ((odeC_good _).hasDerivAt ((h.drive.field 0).lives (mem_univ _) (mem_univ _) hx)).continuousAt
  have ca : Continuous (fun u => d.rate 0 s.L (u, y u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (h.drive.rate_cd _ h.width _ (hy u)).continuousAt.comp
        (continuousAt_id.prodMk (cy u))
  have neg : d.rate 0 s.L (t, y t) < 0 := by
    rw [show y t = x from Evolution.flow_self ..]
    exact h.gauge.neg (t, x) hx hne
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => 0) ht ca.continuousOn continuousOn_const
    (fun u _ => h.gauge.nonpos (u, y u) (hy u)) ⟨t, right_mem_Icc.mpr ht.le, neg⟩
  rwa [intervalIntegral.integral_zero] at lt

lemma m_le {t} (ht : 0 < t) (x) : s.m 0 (t, x) ≤ 1 := by
  have e : s.m 0 (t, angle x) = s.m 0 (t, x) := by
    simp only [m, Transport.multiplier, angle_eq (rad_angle x)]
  rw [← e]
  by_cases hp : angle x = d.scene.pin t
  · rw [hp, h.m_pin]
  exact (h.m_lt ht (rad_angle x) hp).le

lemma dm_pin {t} (ht : 0 < t) : fderiv ℝ (s.m 0) (t, d.scene.pin t) = 0 := by
  have hm : IsLocalMax (s.m 0) (t, d.scene.pin t) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with q hq
    exact (h.m_le hq q.2).trans (h.m_pin t).symm.le
  exact hm.fderiv_eq_zero

lemma pin_seam (n : ℕ) : d.scene.pin (n * d.P) = d.src := by
  have hp : Function.Periodic d.scene.pin d.P := h.drive.pin.pin_period
  calc
    _ = d.scene.pin 0 := by simpa only [zero_add, nsmul_eq_mul] using hp.nsmul n 0
    _ = _ := d.scene.pin_zero

lemma seam_bunch {ε} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 →
      s.m 0 (n * d.P, x) * ‖fderiv ℝ (fun y => foot d 0 (n * d.P, y)) x‖ < ε := by
  filter_upwards [h.drive.adjusted_bunch 0 h.width he] with n hn x hx
  have eq : fderiv ℝ (fun y => foot d 0 (n * d.P, y)) x = NS.jacStep (d.B 0) (n * d.P) 0 x := by
    unfold NS.jacStep
    apply EventuallyEq.fderiv_eq
    filter_upwards [eventually_ne_nhds (nz hx)] with y hy
    simp only [foot_zero, Transport.foot, angle_eq_dir hy]
  rw [eq, m_zero, Transport.multiplier, angle_eq hx]
  simpa only [pow_one] using hn x hx 1 ⟨le_rfl, by omega⟩

end Seed.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
