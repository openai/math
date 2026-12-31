module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Reef.ReefSingular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.AxisWorld
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sending through a vertex

PRS III.E, III.D. To solve the chamber replay it is crucial that
the reading of an emission (even on its own node) be given by a
kernel with a specific smoothness structure. We prepare the local
singular subtraction and build the connection to that kernel.

* I: singular solutions at the local zoom scale.
* II: a test for removability in weak equations.
* III: reading law and conclusion for chamber playback.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 50000

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
## I. Singular subtraction at the local zoom scale

In the pinned solution of PRS III.E, the mean wave induced by an
outgoing emission is part regular wave, part a singular subtraction
near the axis. Later we will return this wave in a form readable for
phase forcing, and identify the reading law by weak duality.

Here we work locally in zoom coordinates. The first step is to regularize
a point-polar source: after the radial weight is taken out, it is smooth
down to radius zero on the blowup. This uses precisely the regularized
**density** of flux.
-/

section

open _root_.Set _root_.Filter Ultra Stab Stab.Laser Stab.Laser.Polar Stab.Laser.Polar.Reef EAlg Stab.Laser.Ray Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

variable {H : Harbor} {d : ℝ}

/-- Local conditions on an emission. -/
structure Bright (H : Harbor) (Z : Hy Density) : Prop where
  core : H.Core
  density (p : Hy Pnt) (l : Hy Label) :
    Ev (p ∈ H.pier.circle) → Ev (l ∈ H.q.labels) →
    Ev (H.q.c.cone.launch p = l.pnt p.r) →
    TameAt H.ω.sub H.q.density (l, p.r)
  tame (l : Hy Label) : TameAt H.ω.sub Z l
  small (l : Hy Label) : Ev (Z l ≠ 0) → Near (𝓝 0) (H.q.size l)

/-- Radially weighted density in the vertex chart. -/
def wsource (q : Inlet) (Z : Density) : MeanFn :=
  fun z => rz z ^ 2 • q.emission Z (q.c.chart z)

namespace Focus

/-! ### Through the vertex -/

abbrev cap (q : Inlet) (p : Pnt) : SkyPt :=
  ((q.c.cone.launch p).t, (q.c.cone.launch p).u)

abbrev lab (q : Inlet) (p : Pnt) :=
  skyLabel (cap q p)

def Gate (q : Inlet) (p : Pnt) : Prop :=
  lab q p ∈ q.labels ∧ 0 < (cap q p).2 2

def raw (q : Inlet) (Z : Density) (p : Pnt) : Ten ℝ :=
  (q.density (lab q p, p.r) * Z (lab q p)) •
    Reduced.emit (q.c.base (q.c.image p)) (q.c.cone.k p)

open scoped Classical in
/-- Extension in polar coordinates (sign convention: positive radius on
the outgoing half). Uses regularized flux `density`. -/
def lift (q : Inlet) (Z : Density) (p : Pnt) : Ten ℝ :=
  if Gate q p then raw q Z p else 0

variable {q : Inlet} {p : Pnt} {Z : Density}

lemma Gate.cap_eq (hh : Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT) :
    cap q p = domePoint (lab q p) :=
  (Chart.domePoint_skyLabel (u := cap q p) (g.star.launch_u hp) hh.2.le).symm

lemma Gate.launch (hh : Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT) :
    q.c.cone.launch p = (lab q p).pnt p.r :=
  Prod.ext (congrArg (fun u : SkyPt => Prod.fst u) (hh.cap_eq g hp))
    (Prod.ext (g.star.launch_r hp) (by have e := congrArg Prod.snd (hh.cap_eq g hp); exact e))

lemma Gate.north (hh : Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT) :
    0.99 < (cap q p).2 2 := by
  rw [hh.cap_eq g hp]
  change 0.99 < √(1 - rad (lab q p).2 ^ 2)
  apply (Real.lt_sqrt (by norm_num)).mpr
  have ht := pow_lt_pow_left₀ (g.narrow hh.1) (rad_nonneg _) (by decide : 2 ≠ 0)
  linarith only [ht]

lemma Gate.density (hh : Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT)
    (hr : p.r ≠ 0) :
    q.density (lab q p, p.r) = p.r ^ 2 * q.flux (q.c.image p) := by
  rw [Inlet.density, ite_eq_right hr]
  simp only [← hh.launch g hp, g.star.route_launch hp, Cove.image, Pnt.point_normal]

/-- Polar formula for the weighted source on the punctured chart. -/
lemma physical (g : q.Core) {z : V 4} (hz : punct q.c.maxT z) :
    lift q Z (signed .out z) = wsource q Z z := by
  let p := signed .out z
  have hn := rad_pos_iff.mp hz.2
  have hp : p ∈ Fleet.polar q.c.maxT := signed_mem .out hz.1 hn
  have hr : p.r = rz z := one_mul _
  have he : q.c.image p = q.c.chart z := congrArg _ (point_signed _ _)
  have hk : q.c.k .out (q.c.chart z) = q.c.cone.k p :=
    (congrArg (q.c.k .out) he.symm).trans (g.star.grad_φ hp (signed_pos _ hn))
  have hl : q.launch .out (q.c.chart z) = cap q p := by
    rw [Inlet.launch, g.left_inv hz.1]
    rfl
  change lift q Z p = _
  rw [wsource, lift]
  split
  · rename_i hg
    have hr' : p.r ≠ 0 := hr.symm ▸ hz.2.ne'
    have ha : q.On .out (lab q p) (q.c.chart z) :=
      (g.on_iff le_rfl hz hg.1).mpr (hg.cap_eq g hp)
    rw [raw, hg.density g hp hr', he, hr, Inlet.emission_on Z ha, hk, mul_assoc, mul_smul]
  · rename_i hg
    rw [Inlet.emission, ite_eq_right, smul_zero]
    intro ha
    have hlabel : q.label .out (q.c.chart z) = lab q p := congrArg skyLabel hl
    apply hg
    exact ⟨hlabel ▸ ha.small, hl ▸ (by norm_num : (0 : ℝ)<0.99).trans (g.north ha)⟩

lemma caps (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT) :
    ContinuousAt (lab q) p ∧ ContinuousAt (fun t => (cap q t).2 2) p :=
  let hl := (g.star.launch_cd hp).continuousAt
  ⟨Chart.skyLabel_cd.continuous.continuousAt.comp (hl.fst.prodMk_nhds hl.snd.snd),
   (continuous_apply 2).continuousAt.comp hl.snd.snd⟩

lemma Gate.agree (hh : Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT) :
    lift q Z =ᶠ[𝓝 p] raw q Z := by
  filter_upwards [(caps g hp).1 (q.labels_open.mem_nhds hh.1),
    (caps g hp).2 (Ioi_mem_nhds hh.2)] with t h ht
  rw [lift, ite_eq_left (show Gate q t from ⟨h, ht⟩)]

lemma dark (hh : ¬ Gate q p) (g : q.Core) (hp : p ∈ Fleet.polar q.c.maxT)
    (hZ : ∀ l, Z l ≠ 0 → q.size l < 1) :
    lift q Z =ᶠ[𝓝 p] 0 := by
  by_cases hl : lab q p ∈ q.labels
  · have hn : (cap q p).2 2 < 0.99 :=
      (le_of_not_gt (fun hn => hh ⟨hl, hn⟩)).trans_lt (by norm_num)
    filter_upwards [(Fleet.polar_open _).mem_nhds hp,
      (caps g hp).2 (Iio_mem_nhds hn)] with t ht hn
    rw [lift, ite_eq_right (fun h => (h.north g ht).not_gt hn)]
    rfl

  · have hn : 1 < q.size (lab q p) :=
      (by norm_num : (1 : ℝ)<16).trans_le (le_of_not_gt hl)
    filter_upwards [(q.cd_size.continuous.continuousAt.comp
      (caps g hp).1) (Ioi_mem_nhds hn)] with t ht
    have hz : Z (lab q t) = 0 := of_not_not fun he => (hZ _ he).not_gt ht
    rw [lift, raw, hz, mul_zero, zero_smul, ite_self]
    rfl

/-! ### Estimates -/

lemma near_base {E : Type} [NormedAddCommGroup E] [ProperSpace E] {x : Hy E}
    (hx : ‖x‖ ≲[Budget.base] 1) : ∃ y, Near (𝓝 y) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.base.bound_one.mp hx)
  exact exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)

lemma smooth_base {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E] {x : Hy E}
    (hx : ‖x‖ ≲[Budget.base] 1) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    TameAt Budget.base f x :=
  let ⟨_, hy⟩ := near_base hx
  .of_near (.of_forall fun _ => hf.contDiffAt) hy

lemma lab_tame (g : H.Core) (p : Hy Pnt) (hp : Ev (p ∈ H.pier.circle)) :
    TameAt Budget.base (lab H.q) p :=
  let hl := g.pier.launch hp
  let hc := hl.fst.prodMk hl.snd.snd
  hc.comp_left (smooth_base hc.val Chart.skyLabel_cd)

lemma tensor_tame (g : H.Core) (p : Hy Pnt) (hp : Ev (p ∈ H.pier.circle))
    (hb : ‖p‖ ≲[Budget.base] 1) :
    TameAt Budget.base (fun t => Reduced.emit (H.q.c.base (H.q.c.image t)) (H.q.c.cone.k t)) p := by
  have hm := hp.mono (fun h => Pnt.point_dia h.1)
  have hx : Ev (H.q.c.image p ∈ H.q.c.diamond (15*H.L)) :=
    hm.mono fun h => ⟨_, h, rfl⟩
  obtain ⟨u, hu, hu'⟩ := g.pier.base_good hx
  have ht : TameAt Budget.base Pnt.point p := by
    obtain ⟨y, hy⟩ := near_base hb
    have er : rad y.u = 1 :=
      hy.closed (isClosed_eq (continuous_rad.comp (continuous_snd.comp continuous_snd))
          continuous_const)
        (hp.mono fun h => h.2)
    have ne : y.u ≠ 0 := rad_pos_iff.mp (er.symm ▸ zero_lt_one)
    apply JAt.of_near _ hy
    exact ((continuous_snd.comp continuous_snd).continuousAt.eventually_ne ne).mono
      fun _ h => Pnt.cd_point h
  have hk := g.pier.k hp
  obtain ⟨k, hk'⟩ := near_base hk.val
  refine ((((ht.comp_left (g.pier.chart hm)).comp_left (g.pier.base hx)).prodMk hk)).comp_left
    (g := Function.uncurry Reduced.emit) (.of_near ?_ (hu.prodMk hk'))
  filter_upwards [continuous_fst.continuousAt (Reduced.isOpen_good.mem_nhds hu')] with t h
  exact Reduced.emit_cd contDiffAt_fst contDiffAt_snd h

/-- Even through the polar vertex we have jet bounds on that formula.
No distance-from-aperture loss is needed: away from `Gate` we are
actually in the zero germ by small support. -/
lemma lift_tame {Z : Hy Density} (h : Bright H Z) (p : Hy Pnt) (hp : Ev (p ∈ H.pier.circle))
    (hb : ‖p‖ ≲[Budget.base] 1) :
    TameAt H.ω.sub (lift H.q Z) p := by
  have hm : Ev (p ∈ Fleet.polar H.q.c.maxT) := by
    filter_upwards [hp, h.core.pier.eqL] with i hp he
    refine ⟨hp.1.1.trans ?_, hp.1.2⟩
    change H.q.c.L = H.L at he
    change 15 * H.L < 16 * H.q.c.L
    linarith only [he, h.core.L_pos]
  by_cases hh : Ev (Gate H.q p)
  · have hl := (lab_tame h.core p hp).mono_budget H.ω.sub.base_le
    have hr : TameAt H.ω.sub Pnt.r p :=
      (JAt.id (hb.mono H.ω.sub.base_le)).snd.fst
    have hd := h.density p (lab H.q p) hp (hh.mono fun h => h.1)
    have hy : Ev (H.q.c.cone.launch p = (lab H.q p).pnt p.r) := by
      filter_upwards [hh, h.core.core, hm] with i hh g hm using hh.launch g hm
    have hr : TameAt H.ω.sub (raw H.q Z) p :=
      ((((hl.prodMk hr).comp_left (hd hy)).mul1 (hl.comp_left (h.tame _))).smul1
        ((tensor_tame h.core p hp hb).mono_budget H.ω.sub.base_le))
    apply hr.congr
    filter_upwards [hh, h.core.core, hm] with i hh g hm using hh.agree g hm
  · have hs : Ev (∀ l, Z l ≠ 0 → H.q.size l < 1) :=
      ev_forall.mpr fun l => ev_imp.mpr fun hl => (h.small l hl).mem (Iio_mem_nhds zero_lt_one)
    apply JAt.zero.congr
    filter_upwards [ev_not.mpr hh, h.core.core, hm, hs] with i hh g hm hs using dark hh g hm hs

/-! ### Axis -/

def polar (x : ℝ × V 4) : Pnt :=
  (x.2 0, x.1 * rz x.2, dir (sp x.2))

lemma signed_sh (s) (hs : 0 < s) (z) :
    signed .out (sh s z) = polar (s, z) := by
  change ((sh s z) 0, 1 * rz (sh s z), (1 : ℝ) • dir (sp (sh s z))) = _
  rw [one_mul, rz_sh hs.le, one_smul, sh, sp_tx, dir_smul hs]
  rfl

lemma polar_geometry (x) (hx : x ∈ axisDom (15 * H.L)) : polar x ∈ H.pier.circle := by
  have er : rad (polar x).u = 1 := rad_dir (rad_pos_iff.mp hx.2.1.rz_pos)
  refine ⟨⟨?_, rad_pos_iff.mp (er.symm ▸ zero_lt_one)⟩, er⟩
  have ep : (polar x).r = rz (sh x.1 x.2) := (rz_sh hx.1 x.2).symm
  rw [ep, abs_of_nonneg (rz_nonneg _)]
  exact hx.2.2

lemma polar_tame (x : Hy (ℝ × V 4)) (hx : Ev (x ∈ axisDom d)) :
    TameAt Budget.base polar x := by
  obtain ⟨y, hy⟩ := near_base (axis_bound hx)
  apply JAt.of_near _ hy
  have ha : 1/2 ≤ rz y.2 :=
    hy.closed (isClosed_le continuous_const (continuous_rz.comp continuous_snd))
      (hx.mono fun hz => (ann_zero_iff.mp hz.2.1).1.le)
  filter_upwards [(continuous_rz.comp continuous_snd).continuousAt
    (Ioi_mem_nhds (show 0 < rz y.2 from (by norm_num : (0 : ℝ)<1/2).trans_le ha))] with z hz
  change 0 < rz z.2 at hz
  exact ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp _ contDiffAt_snd).prodMk
    ((contDiffAt_fst.mul ((contDiffAt_rz hz).comp _ contDiffAt_snd)).prodMk
     (((contDiffAt_dir (rad_pos_iff.mp hz)).comp _ contDiff_sp.contDiffAt).comp _ contDiffAt_snd))

end Focus

open Focus

variable {Z : Hy Density}

/-- Axis hypothesis for the singular solver: the extension has no
logarithmic dependence at all. -/
lemma Bright.axis (h : Bright H Z) :
    Axis H.ω.sub (15 * H.L) (wsource H.q Z) := by
  refine ⟨fun y => lift H.q Z (polar y.1), ?_, ?_⟩
  · refine ⟨⟨0, .of_forall fun _ _ _ _ => (by dsimp only; exact P1.const _)⟩, ?_⟩
    intro β hβ x hx u hu
    have hx' := polar_tame x hx
    have hp := lift_tame h (polar x) (hx.mono fun hh => polar_geometry _ hh) hx'.val
    have ha : TameAt β (lift H.q Z ∘ polar) x :=
      (hx'.mono_budget β.base_le).comp_left (hp.mono_budget hβ)
    have hb := axis_bound (β := β) hx
    have hn : ‖(x, u)‖ ≲[β] 1 := hb.max hu
    exact (JAt.id hn).fst.comp_left ha
  · filter_upwards [h.core.core, h.core.pier.eqL] with i g e s z hz hs
    change H.q.c.L = H.L at e
    have hd : 15 * H.L ≤ H.q.c.maxT := by
      unfold Cove.maxT
      linarith only [e, g.L_pos]
    rw [← signed_sh _ hs]
    exact (physical g (punct_of_axis (axisDom_mono hd hz) hs)).symm

/-! ### Localization of axial singularities -/

def source (q : Inlet) (Z : Density) : MeanFn :=
  q.emission Z ∘ q.c.chart

lemma source_time {q : Inlet} (g : q.Core) {Z : Density} {a : ℝ}
    (hs : ∀ l, Z l ≠ 0 → |l.1| ≤ a) {z} (hz : punct q.c.maxT z)
    (h : source q Z z ≠ 0) :
    |z 0| ≤ a + 1.05 * rz z := by
  rw [source, Function.comp_apply, Inlet.emission] at h
  split at h
  · rename_i ha
    let l := q.label .out (q.c.chart z)
    have hl : Z l ≠ 0 := fun e => h (by rw [show Z _ = 0 from e, mul_zero, zero_smul])
    have hp := signed_mem .out hz.1 (rad_pos_iff.mp hz.2)
    have hr : |(signed .out z).r| = rz z := by
      rw [show (signed .out z).r = _ from one_mul (rz z), abs_of_pos hz.2]
    have he : q.c.origin .out z = domePoint l := (g.on_iff le_rfl hz ha.small).mp ha
    have hu : |z 0 - (q.c.origin .out z).1| ≤ 1.05 * rz z :=
      hr ▸ g.star.launch_time hp
    rw [he] at hu
    calc
      _ = |l.1 + (z 0 - l.1)| := by rw [add_sub_cancel]
      _ ≤ |l.1| + |z 0 - l.1| := abs_add_le _ _
      _ ≤ _ := add_le_add (hs l hl) hu
  · exact (h rfl).elim

lemma source_sleep {q : Inlet} (g : q.Core) {Z : Density} {a : ℝ}
    (hs : ∀ l, Z l ≠ 0 → |l.1| ≤ a)
    (hd : d ≤ q.c.maxT) {t : ℝ} (ht : a < |t|) :
    ∀ᶠ z in 𝓝 (tx t 0), punct d z → source q Z z = 0 := by
  have ht' : a + 1.05 * rz (tx t 0) < |(tx t (0 : V 3)) 0| := by simpa [rz]
  filter_upwards
    [(continuous_const.add (continuous_const.mul continuous_rz)).continuousAt.eventually_lt
    ((continuous_apply 0).abs.continuousAt) ht'] with z h hz
  exact of_not_not fun he => h.not_ge (source_time g hs ⟨dia_mono hd hz.1, hz.2⟩ he)

lemma Bright.support (h : Bright H Z) {a : ℝ} (ha : 0 < a) :
    Ev (∀ l, Z l ≠ 0 → |l.1| ≤ a) := by
  refine ev_forall.mpr fun l => ev_imp.mpr fun hz => ?_
  have hl := (h.core.spotted_domePoint l).mpr (h.small l hz)
  have hn : Near (𝓝 0) l.1 := near_zero_iff.mpr hl.1
  filter_upwards [hn.mem (Icc_mem_nhds (neg_lt_zero.mpr ha) ha)] with i hi using abs_le.mpr hi

/-- Extend axis control to a larger patch when all singular terms are
supported infinitesimally near the center. -/
lemma axis_grow {β : Budget} {d' : ℝ} (hd : 0 < d)
    {f : Hy MeanFn} (hf : Axis β d f)
    (hs : ∀ z : Hy (V 4), Ev (punct d' z) → Ev (f z ≠ 0) → Near (𝓝 0) z) :
    Axis β d' f := by
  have hm : {z | diamond d z} ∈ 𝓝 0 :=
    (isOpen_diamond d).mem_nhds (by simpa [diamond, rz])
  obtain ⟨r, hr, hm'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  let χ : ContDiffBump (0 : V 4) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let k : ℝ × V 4 → ℝ := fun x => χ (sh x.1 x.2)
  have ht : tsupport χ ⊆ {z | diamond d z} := by rw [χ.tsupport_eq]; exact hm'
  have off (x) (hx : x ∈ axisDom d') (h : x ∉ axisDom d) : k =ᶠ[𝓝 x] 0 := by
    have hn : sh x.1 x.2 ∉ tsupport χ :=
      fun he => h ⟨hx.1, hx.2.1, ht he⟩
    exact continuous_sh.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨fun y => k y.1 • g y, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := hg.lines
    refine ⟨n, ?_⟩
    filter_upwards [hn] with i hn x hx u v
    by_cases h : x ∈ axisDom d
    · exact (hn x h u v).const_smul _
    · have hz : k x = 0 := (off _ hx h).self_of_nhds
      simp only [hz, zero_smul]
      exact P1.const _
  · intro γ hγ x hx u hu
    by_cases h : Ev (x ∈ axisDom d)
    · have hk : TameAt Budget.base k x :=
        smooth_base (axis_bound hx) (χ.contDiff.comp contDiff_sh)
      have hb : ‖(x, u)‖ ≲[γ] 1 := (axis_bound hx).max hu
      exact ((JAt.id hb).fst.comp_left (hk.mono_budget γ.base_le)).smul1
        (hg.tame γ hγ x h u hu)
    · apply JAt.zero.congr
      filter_upwards [hx, ev_not.mpr h] with i hx h
      filter_upwards [(off _ hx h).comp_tendsto continuous_fst.continuousAt] with y hy
      change k y.1 = 0 at hy
      simp only [hy, zero_smul]
  · have ha : Ev (∀ z, punct d' z → f z ≠ 0 → χ z = 1) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn =>
        (hs _ hz hn).ev χ.eventuallyEq_one
    filter_upwards [ha, he] with i ha he s z hx hp
    have hh : f (sh s z) = k (s, z) • f (sh s z) := by
      by_cases h0 : f (sh s z) = 0
      · rw [h0, smul_zero]
      · rw [show k (s, z) = 1 from ha _ (punct_of_axis hx hp) h0, one_smul]
    rw [hh]
    by_cases h : (s, z) ∈ axisDom d
    · rw [he s z h hp]
    · rw [show k (s, z) = 0 from (off _ hx h).self_of_nhds, zero_smul, zero_smul]

/-! ### Integrability on the incoming arc

Angle coordinates and radial growth are adapted to the vertex
chart; readings use Eulerian time instead.
-/

open MeasureTheory

variable {q : Inlet}

lemma transverse (g : q.Core) (hd : q.c.Range d) :
    ∃ C : ℝ, 0 < C ∧ ∀ l x, q.On .back l x → x ∈ q.c.diamond d →
      q.c.clock l.1 - x 0 ≤ C * rz (q.c.toChart x) := by
  have hm : d < q.c.maxT := RangeOf.top hd
  have hc : ContDiffOn ℝ ∞ q.c.clock (Icc (-d) d) := fun t ht =>
    (g.clock_cd t ((abs_le.mpr ht).trans_lt hm)).contDiffWithinAt
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith (by simp) (convex_Icc ..) isCompact_Icc
  refine ⟨K * 1.05 + 1, by positivity, ?_⟩
  intro l x hx hd'
  let z := q.c.toChart x
  have hz := g.punct hx hm.le hd'
  have he := g.chart_time (dia_mono hm.le hz.1)
  rw [g.right_inv hx.mem] at he
  have hp : 0 < rz z := hz.2
  have ht : |z 0| ≤ d := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * rz z)) hz.1.le
  have hl := g.short hx.small
  calc
    _ ≤ dist (q.c.clock (z 0)) (q.c.clock l.1) := by rw [he, dist_comm]; exact le_abs_self _
    _ ≤ K * dist (z 0) l.1 :=
      hK.dist_le_mul _ (abs_le.mp ht) _ (abs_le.mp (by linarith only [hl, hd.1, g.L_pos]))
    _ ≤ K * (1.05 * rz z) := by
      gcongr
      have h : |z 0 - (q.launch .back x).1| ≤ _ :=
        g.star.launch_time (signed_mem .back (dia_mono hm.le hz.1) hx.off_axis)
      rw [hx.eq] at h
      change dist (z 0) l.1 ≤ 1.05 * |-1 * rz z| at h
      rw [neg_one_mul, abs_neg, abs_of_pos hp] at h
      exact h

    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le

/-- Transversality and subpower growth suffice for time integrability right
to the vertex (a point of ordinary analysis on one geometry). -/
lemma arc_integrable [Tram] (g : q.Core) {U : MeanFn}
    (hf : AxisShape (15 * q.c.L) U) {l} (hl : l ∈ q.labels) :
    IntervalIntegrable (fun t => U (q.c.toChart (q.point l t))) volume (q.stamp .back)
      (q.c.clock l.1) := by
  let a := q.stamp .back
  let b := q.c.clock l.1
  let d := 8 * q.c.L
  have hd : q.c.Range d := ⟨le_rfl, by unfold d; linarith only [g.L_pos]⟩
  have ht : d ≤ q.c.maxT := (RangeOf.top hd).le
  have hs := Tram.seam_on g .back hl
  have hab := Tram.side g hs
  rw [Tram.seam_time g .back hl] at hab
  have le : a ≤ b := by simpa [Half.sign, sub_nonneg, a, b] using hab.le
  let z (t) := q.c.toChart (q.point l t)
  obtain ⟨C, hC, bt⟩ := transverse g hd
  have short t (ht' : t ∈ Ioo a b) :
      punct d (z t) ∧ b - t ≤ C * rz (z t) ∧ ContinuousAt z t := by
    obtain ⟨hn, he, hz⟩ := Tram.segment g hs ht (Tram.seam_overlap g .back hd hl).1
      (t := t)
        (by
            rw [Tram.seam_time g .back hl, uIcc_comm, uIcc_of_le le]
            exact Ioo_subset_Icc_self ht') ht'.2.ne
    have e := bt l _ hn hz
    have c := Tram.point_deriv g hn
    rw [he] at e c
    exact ⟨g.punct hn ht hz, e, (g.toChart_cd hn.mem).continuousAt.comp c.continuousAt⟩
  obtain ⟨D, hD, w⟩ := hf.growth hd.2 (by norm_num : (0 : ℝ) < 1/2) 0
  simp only [jnorm_zero, Nat.cast_zero, neg_zero, zero_sub] at w
  let r : ℝ := -(1/2)
  let f (t) := D * ((b - t)^r / C^r)
  have fi : IntervalIntegrable f volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := b - a) (b := b - b)
      (by unfold r; norm_num : -1 < r)).comp_sub_left b
    rw [sub_sub_cancel, sub_sub_cancel] at h
    exact (h.div_const _).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le le] at fi ⊢
  refine fi.integrable.mono' ?_ ?_
  · have hu : ContinuousOn (fun t => U (z t)) (Ioo a b) := by
      intro t ht'
      obtain ⟨hp, -, c⟩ := short t ht'
      have cd := ev_const.mp (hf d hd.2).smooth _ hp
      exact (cd.continuousAt.comp c).continuousWithinAt
    exact hu.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    obtain ⟨hp, he, -⟩ := short t ht'
    refine (w _ hp).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    have p := sub_pos.mpr ht'.2
    rw [← Real.div_rpow p.le hC.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hC).mpr he) (by norm_num)

/-! ### Wick from an approximate singular solver

Cut its solution back to the interior. This does not introduce a
commutator: the solution is actually supported infinitesimally close
to the central event.
-/

namespace Wick

open scoped Classical in
def draw (d : ℝ) (q : Inlet) (u : MeanFn) : MeanFn :=
  fun X => if X ∈ q.c.diamond d then u (q.c.toChart X) else 0

def shade (q : Inlet) (w : MeanFn) : MeanFn :=
  - (w ∘ q.c.toChart)

variable {u : MeanFn}

lemma draw_ne {X} (hx : draw d q u X ≠ 0) :
    X ∈ q.c.diamond d ∧ u (q.c.toChart X) ≠ 0 := by
  unfold draw at hx
  split at hx
  · exact ⟨‹_›, hx⟩
  · exact (hx rfl).elim

lemma inside (g : q.Core) (hd : d ≤ q.c.maxT)
    {w : MeanFn} {Z : Density} (hu : ∀ z, punct d z → ContDiffAt ℝ ∞ u z)
    (h : ∀ z, punct d z →
      q.c.mean (u ∘ q.c.toChart) (q.c.chart z) = source q Z z + w z)
    {X} (hx : X ∈ q.c.diamond d) (hp : sp (q.c.toChart X) ≠ 0) :
    ContDiffAt ℝ ∞ (draw d q u) X ∧
    shade q w X + q.c.mean (draw d q u) X = q.emission Z X := by
  have he : draw d q u =ᶠ[𝓝 X] u ∘ q.c.toChart := by
    filter_upwards [(g.diamond_open hd).mem_nhds hx] with Y hY
    rw [draw, ite_eq_left hY]
    rfl
  have hm := q.c.diamond_mono hd hx
  have hz : punct d (q.c.toChart X) := ⟨g.toChart_mem hd hx, rad_pos_iff.mpr hp⟩
  obtain ⟨hc, hr⟩ := And.intro (hu _ hz) (h _ hz)
  refine ⟨(hc.comp X (g.toChart_cd hm)).congr_of_eventuallyEq he, ?_⟩
  rw [source, Function.comp_apply, g.right_inv hm, Cove.mean] at hr
  rw [Cove.mean, WJ.j2_congr he, hr, shade, Pi.neg_apply, Function.comp_apply, add_comm,
    add_neg_cancel_right]

local notation "D" => 8 * H.L

lemma drawn (g : H.Core) {u w : Hy MeanFn}
    (hu : Axis H.ω.sub (D) u)
    (hw : ∀ z : Hy (V 4), Ev (diamond (D) z) → TameAt H.ω.sub w z)
    (he : Ev (∀ z, punct (D) z →
      H.q.c.mean (u ∘ H.q.c.toChart) (H.q.c.chart z) = source H.q Z z + w z))
    (hs : ∀ z : Hy (V 4), Ev (diamond (D) z) → Ev (u z ≠ 0) → Near (𝓝 0) z) :
    Wick H Z (draw (D) H.q u) (shade H.q w) := by
  have hp := g.L_pos
  have hd : D ≤ 15 * H.L := by linarith only [hp]
  have e : Ev (H.q.c.L = H.L) := g.pier.eqL
  have hb : Ev (15 * H.L ≤ H.q.c.maxT) :=
    (g.core.and e).mono fun ⟨g, e⟩ => e ▸ g.margin.le
  have ht : Games.TameOn H.ω.sub (H.q.c.diamond (D)) (shade H.q w) := by
    intro X hx
    have hz := g.pier.toChart (hx.mono fun h => H.q.c.diamond_mono hd h)
    refine ((hz.mono_budget H.ω.sub.base_le).comp_left (hw _ ?_)).neg
    filter_upwards [g.core, hx, hb] with i g h b using g.toChart_mem (hd.trans b) h

  have tiny (X : Hy (V 4)) (hx : Ev (draw (D) H.q u X ≠ 0)) :
      Near (𝓝 0) (H.q.c.toChart X) := by
    apply hs _ _ (hx.mono fun h => (draw_ne h).2)
    filter_upwards [g.core, hx, hb] with i g h b using g.toChart_mem (hd.trans b) (draw_ne h).1
  have support : Ev (∀ X, draw (D) H.q u X ≠ 0 → X ∈ H.q.hole) := by
    have nt : ∀ᶠ z : V 4 in 𝓝 0, |z 0| ≤ H.L ∧ rz z ≤ 2 * H.L :=
      Eventually.and ((continuous_apply 0).abs.continuousAt.eventually (ge_mem_nhds (by simpa)))
        (continuous_rz.continuousAt.eventually (ge_mem_nhds (by simp [rz]; positivity)))
    refine ev_forall.mpr fun X => ev_imp.mpr fun hx => ?_
    filter_upwards [g.core, hx, hb, e, (tiny _ hx).ev nt] with i g h b e ht
    exact ⟨_, e.symm ▸ ht, g.right_inv (H.q.c.diamond_mono (hd.trans b) (draw_ne h).1)⟩
  refine ⟨?_, ht, ?_, tiny⟩

  · have sm : Ev (∀ X ∈ H.q.c.diamond (D), ContDiffAt ℝ ∞ (shade H.q w) X) :=
      ev_forall.mpr fun X => ev_imp.mpr fun hx => (ht _ hx).sm_if trivial
    filter_upwards [g.core, hb, e, he, support, hu.smooth, sm] with i g b e he hs hu sm
    exact ⟨fun X h => hs _ h, fun hx => inside g (hd.trans b) hu he (e ▸ hx),
      fun hx => sm _ (e ▸ hx)⟩
  · apply axis_grow (d := D) (by positivity)
    · apply hu.congr
      filter_upwards [g.core, hb] with i g b z hz
      rw [Function.comp_apply, draw, ite_eq_left ⟨_, hz.1, rfl⟩, g.left_inv (dia_mono (hd.trans b) hz.1)]
    · intro z hz h
      apply (tiny _ h).congr
      filter_upwards [g.core, hb, hz] with i g b hz using g.left_inv (dia_mono b hz.1)

end Wick

def knots [JointSolver] (q : Inlet) (a K : ℝ) (Z : Density) : MeanFn × MeanFn :=
  q.c.spall (8*a) (12*a) K (Real.log K)⁻¹ (source q Z)

/-- The pole is produced by a local singular solver (`spall`) applied to the
chart source. Hence the regular part must use force minus its solver error. -/
theorem Bright.wick [JointSolver] [JointTheory] (f : Bright H Z) :
    Wick H Z
      (Wick.draw (8 * H.L) H.q (knots H.q H.L H.ω.K Z).1)
      (Wick.shade H.q (knots H.q H.L H.ω.K Z).2) := by
  have h := f.core.L_pos
  have hd : H.pier.Range (12 * H.L) :=
    show H.Range _ from ⟨by linarith only [h], by linarith only [h]⟩
  have he : Ev (0 < (Real.log H.ω.K)⁻¹) := H.ω.log_pos.mono fun h => inv_pos.mpr h
  have hf : Axis H.ω.sub (12 * H.L) (fun z => rz z ^ 2 • source H.q Z z) :=
    f.axis.mono (by linarith only [h])
  obtain ⟨a, b, e, s⟩ := f.core.pier.spall hd
    (show 0 < 8 * H.L by positivity) (by linarith only [h]) H.ω.huge he
    (by simpa only [inv_inv] using H.ω.huge.log_subpow) hf
  refine Wick.drawn f.core a b e ?_

  intro z hz hu U hU
  obtain ⟨r, rp, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  change Ev (z ∈ U)
  filter_upwards [s, hz, hu, f.core.core, f.support rp, f.core.top hd,
    H.ω.huge.log.const_lt r⁻¹] with i s hz hu g hs hd he
  apply hr
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp z, norm_tx]
  apply max_le
  · apply le_of_not_gt
    intro h
    exact hu ((s _ hz).2 ((source_sleep g hs hd.le h).mono fun _ h hp _ => h hp))
  · refine (norm_le_rad _).trans (le_of_not_gt fun h => hu ((s _ hz).1 ?_))
    exact (inv_lt_of_inv_lt₀ rp he).le.trans h.le

end

section

open _root_.Set _root_.Filter Ultra Stab Stab.Laser Stab.Laser.Polar Stab.Laser.Polar.Reef EAlg Stab.Laser.Ray Stab.Laser.GlobalK
open MeasureTheory WJ Cyl Render Stab.Port.Control
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

namespace Pane

variable {Ω : Scale} {W : Hy Way} {d : Hy VField}
    {P : Hy (V 4 → LC (Fin 10) ℝ)} {i : Hy UnitID} {r : Hy ℝ}
variable {Z : Hy (Label → ℝ)}

lemma flash (g : Pane Ω W d P i r) (hz : Emits Ω.sub r r Z) :
    Ev (Flash W i Z) := by
  filter_upwards [g.scene, g.inner, hz.cd, hz.support] with j s h hc hs
  exact ⟨s.G, s.hi, hc, fun _ hn => (h _ (hs hn)).le⟩

lemma bright (g : Pane Ω W d P i r) (hz : Emits Ω.sub r r Z) :
    Bright ⟨W.inlet i (W.zoomParam d i), Way.L, Ω⟩ (Z ∘ W.relabel i) := by
  have t := g.emits hz
  refine ⟨g.core, fun p l hp hl he => (g.fare.density _ hp hl he).mono_budget Ω.sub.base_le,
    fun l => ⟨t.jets _, fun _ => t.cd.mono fun h => h.contDiffAt⟩, fun l hl => ?_⟩
  have he := g.aperture (W.relabel i l) ((hz.support.and hl).mono fun ⟨s, h⟩ => s h)
  apply he.congr
  filter_upwards [g.scene] with j s
  rw [← W.inlet_size i (W.zoomParam d i), s.G.zoomLabel_relabel s.hi]

/-- Pole and regular forcing in chamber view. -/
def tinder [JointSolver] (K : ℝ) (W : Way) (d : VField)
    (i : UnitID) (Z : Label → ℝ) : Fabric × Fabric :=
  let q := W.inlet i (W.zoomParam d i)
  let k := knots q Way.L K (Z ∘ W.relabel i)
  (unload W i (Wick.draw (8 * Way.L) q k.1), fuse W i Z (Wick.shade q k.2))

/-- That solution does give a pole and regular forcing in the physical chamber.
This uses the covariance calculation and the structure of the duty support. -/
theorem torch_tinder [JointSolver] [JointTheory] [Bank.ZoomAPI]
    (g : Pane Ω W d P i r) (hz : Emits Ω.sub r r Z) :
    Torch Ω W P i Z (tinder Ω.K W d i Z).1 (tinder Ω.K W d i Z).2 :=
  g.torch (g.bright hz).wick ((g.flash hz).mono fun f => f.smooth)

end Pane

namespace Scene

variable {W : Way} {i : UnitID} {l : Label} {d : VField} {p : Fabric}
variable [Tram] (s : Scene W d i)
include s

local notation "Q" => W.inlet i (W.zoomParam d i)

lemma arc (hp : AxisShape (15 * Way.L) (p ∘ W.chart i)) (hl : l ∈ W.labels i) :
    IntervalIntegrable (fun t => p (W.place i.origin i l t)) volume
      (W.seam i .back) (W.clock i l.1) := by
  have hl' : W.zoomLabel i l ∈ (Q).labels := by
    rw [Inlet.labels, mem_ofPred_eq, W.inlet_size]; exact hl
  rw [← s.seam, ← s.clock hl]
  refine (edible_cv (s.G.span_pos s.hi).ne').mp ((arc_integrable s.core hp hl').congr_ae ?_)
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (eq_arc_ae fun t ht => ?_)
  obtain ⟨hh, he⟩ := s.short_blow hl ht
  have hm := W.diamond_mono _ Way.eight_le (s.short_pass hl hh).2.1
  rw [Function.comp_apply, he, s.G.inlet_toChart s.hi _ hm, (s.G.diamond_loc s.hi le_rfl _ hm).2]

omit s [Tram] in
lemma dot {f g : ℝ → Ten ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => f t ⬝ᵥ g t) volume a b := by
  have e : (fun t => f t ⬝ᵥ g t) = ∑ j, fun t => f t j * g t j := by
    funext t; rw [Finset.sum_apply]; rfl
  rw [e]
  refine IntervalIntegrable.sum _ fun j _ => ?_
  let L : Ten ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact IntervalIntegrable.continuousOn_mul
    ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩ (L.continuous.comp_continuousOn hf)

lemma arc_edible (hp : AxisShape (15 * Way.L) (p ∘ W.chart i)) (hl : l ∈ W.labels i) :
    W.Edible i p l (W.seam i .back) (W.clock i l.1) := by
  have he : W.rate i p l = fun t => Antenna.incoming W i (l, t) ⬝ᵥ p (W.place i.origin i l t) :=
    funext fun t => by rw [← W.sky_place]; rfl
  rw [Way.Edible, he]
  refine dot (fun t ht => ?_) (s.arc hp hl)
  rw [uIcc_of_le (s.G.seams s.hi hl).1.le] at ht
  have ha := (s.G.start_kick _ s.hi hl).trans ((s.G.kick_seam s.hi).trans_le ht.1)
  exact ((Antenna.incoming_ct s.G s.hi hl ha).comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

end Scene

lemma Torch.pole [Tram] {Ω} {W : Hy Way} {d : Hy VField}
    {P} {i : Hy UnitID} {Z p g} (t : Torch Ω W P i Z p g)
    (s : Ev (Scene W d i)) : Way.Pole W i Ω.sub p :=
  ⟨t.axis, t.core.mono fun f => f.support, t.tiny, t.core.mono fun f => f.smooth,
   (s.and t.axis.world).mono fun ⟨s, w⟩ _ hl => s.arc_edible w hl⟩

end

/-!
## II. A codimension-three removability test

A second-order system with smooth coefficients has a classical
solution off a smooth axis segment. If the solution grows at worst like
`r^(-1/2)` towards that segment (spatial norm `r` in adapted coordinates),
and forcing makes sense against tests by integration, then there is no
line source: the solution equation holds weakly on the whole space.

Used near the focal axis in the criterion for the transfer kernel of
PRS III.D (emission-to-reception).
-/

section

open _root_.Set _root_.Filter MeasureTheory WJ
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ### Spatial powers -/

-- As in Laser.volume_tx_symm

theorem vol_tx (n : ℕ) :
    MeasurePreserving (txCLE n).symm volume volume := by
  have e : ⇑(txCLE n).symm = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext y
    change (y 0, sp y) = (y 0, fun i => y ((0 : Fin (n+1)).succAbove i))
    rw [Fin.succAbove_zero]; rfl
  rw [e]
  exact volume_preserving_piFinSuccAbove _ _

lemma off_sp : ∀ᵐ z : V 4 ∂volume, sp z ≠ 0 :=
  (Measure.quasiMeasurePreserving_snd.comp (vol_tx 3).quasiMeasurePreserving).ae
    (Measure.ae_ne volume 0)

lemma sp_locallyIntegrable {a : ℝ} (ha : a < 3) :
    LocallyIntegrable (fun z : V 4 => ‖sp z‖ ^ (-a)) := by
  let f : V 3 → ℝ := fun x => ‖x‖ ^ (-a)
  have hf : LocallyIntegrable f := by
    have hn : Module.finrank ℝ (V 3) = 3 := by simp [V]
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (by rw [hn]; decide)
      (by rw [hn]; exact_mod_cast ha) (.of_forall fun x => ?_)
      (measurable_norm.pow_const (-a)).aestronglyMeasurable
    rw [Real.norm_eq_abs, one_mul]
    exact le_of_eq (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _))
  intro z
  let e := (txCLE 3).symm
  obtain ⟨t, ht, hf⟩ := hf (e z).2
  let s := Metric.closedBall (e z).1 1
  have hs := Metric.closedBall_mem_nhds (e z).1 zero_lt_one
  refine ⟨e ⁻¹' (s ×ˢ t), e.continuous.continuousAt.preimage_mem_nhds (prod_mem_nhds hs ht), ?_⟩
  show IntegrableOn ((f ∘ Prod.snd) ∘ e) _ volume
  rw [(vol_tx 3).integrableOn_comp_preimage e.toHomeomorph.measurableEmbedding,
    IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall ..).measure_lt_top.ne
  exact hf.integrable.comp_snd (volume.restrict s)

variable {ι : Type} [Fintype ι]

/-- A chart around singularities of `u`, with a weak spatial growth bound. -/
structure Mild (u : V 4 → ι → ℝ) where
  k : Set (V 4)
  s : Set (V 4)
  z : V 4 → V 4
  X : V 4 → V 4
  compact : IsCompact k
  closed : IsClosed s
  sub : s ⊆ interior k
  axis (x) : x ∈ s → sp (z x) = 0
  left : LeftInvOn X z k
  regular (x) : x ∈ k → ContDiffAt ℝ 2 z x
  inverse (x) : x ∈ k → ContDiffAt ℝ 1 X (z x)
  smooth (x) : x ∉ s → ContDiffAt ℝ 2 u x
  bound : ∃ C, 0 ≤ C ∧ ∀ x ∈ k, sp (z x) ≠ 0 → ‖u x‖ ≤ C * ‖sp (z x)‖ ^ (-(1/2 : ℝ))

namespace Mild

variable {u : V 4 → ι → ℝ} (M : Mild u)

lemma cX {z} (hz : z ∈ M.z '' M.k) : ContDiffAt ℝ 1 M.X z := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact M.inverse x hx

lemma right : LeftInvOn M.z M.X (M.z '' M.k) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [M.left hx]

lemma sub_k : M.s ⊆ M.k := M.sub.trans interior_subset

def Y (x : V 4) : V 3 := sp (M.z x)

lemma off : ∀ᵐ x ∂volume, x ∈ M.k → M.Y x ≠ 0 := by
  let A := {z ∈ M.z '' M.k | sp z = 0}
  have hA : volume A = 0 := measure_mono_null (fun _ h => not_not.mpr h.2) off_sp
  have hX : volume (M.X '' A) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun _ h => ((M.cX h.1).differentiableAt one_ne_zero).differentiableWithinAt) hA
  filter_upwards [compl_mem_ae_iff.mpr hX] with x hx hk hz
  exact hx ⟨M.z x, ⟨mem_image_of_mem _ hk, hz⟩, M.left hk⟩

lemma regular_ae : ∀ᵐ x ∂volume, x ∉ M.s :=
  M.off.mono fun x hx hs => hx (M.sub_k hs) (M.axis x hs)

lemma singular_integrable {a : ℝ} (ha : a < 3) :
    IntegrableOn (fun x => ‖M.Y x‖ ^ (-a)) M.k := by
  have hz := M.compact.image_of_continuousOn fun x hx =>
    (M.regular x hx).continuousAt.continuousWithinAt
  have eq : M.X '' (M.z '' M.k) = M.k := by
    ext x
    refine ⟨?_, fun hx => ⟨_, mem_image_of_mem _ hx, M.left hx⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [M.left hy]
  rw [← eq, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hz.measurableSet
    (fun _ h => ((M.cX h).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    M.right.injOn]
  apply IntegrableOn.continuousOn_smul _ _ hz
  · apply ((sp_locallyIntegrable ha).integrableOn_isCompact hz).congr_fun _ hz.measurableSet
    intro z hz
    dsimp [Y]
    rw [M.right hz]
  · exact fun z hz => (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((M.cX hz).continuousAt_fderiv one_ne_zero)).abs.continuousWithinAt

include M in
theorem locallyIntegrable : LocallyIntegrable u volume := by
  have hc : ContinuousOn u M.sᶜ :=
    fun x hx => (M.smooth x hx).continuousAt.continuousWithinAt
  intro x
  by_cases hx : x ∈ M.s
  · refine ⟨M.k, mem_interior_iff_mem_nhds.mp (M.sub hx), ?_⟩
    have hm : AEStronglyMeasurable u volume := by
      rw [← Measure.restrict_eq_self_of_ae_mem (s := M.sᶜ) M.regular_ae]
      exact hc.aestronglyMeasurable M.closed.measurableSet.compl
    obtain ⟨C, -, hC⟩ := M.bound
    apply ((M.singular_integrable (a := 1/2) (by norm_num)).integrable.const_mul C).mono'
      hm.restrict
    exact (ae_restrict_iff' M.compact.measurableSet).mpr (M.off.mono fun x hx hk =>
      hC x hk (hx hk))
  · obtain ⟨k, hk, hxk, hs⟩ := exists_compact_subset M.closed.isOpen_compl hx
    exact ⟨k, mem_interior_iff_mem_nhds.mp hxk, (hc.mono hs).integrableOn_compact hk⟩

/-! ### Cutoff on the chart and jet bound at shrinking scale -/

lemma cutoff {n : ℕ} {A K : Set (V n)}
    (hA : IsClosed A) (hK : IsClosed K) (h : A ⊆ interior K) :
    ∃ f : V n → ℝ, ContDiff ℝ 2 f ∧ tsupport f ⊆ K ∧ (∀ x, f x ∈ Icc 0 1) ∧
      ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨f, hn, hs, h⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (V n)) (n := 2) hA h
  exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff,
    closure_minimal (fun x hx => by_contra fun h => hx (hs x h)) hK, h,
    fun _ hx => hn.filter_mono (nhds_le_nhdsSet hx)⟩

lemma jet_bound {v : V 4 → ι → ℝ} {x} (hv : ContDiffAt ℝ 2 v x) :
    ‖j2 v x‖ ≤ jnorm 2 v x := by
  have hn := jnorm_nonneg 2 v x
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · apply max_le
    · exact norm_le_jnorm 2 v x
    · apply (pi_norm_le_iff_of_nonneg hn).mpr
      intro i
      exact norm_pds_le_jnorm (k := 2) (l := [i]) hv (by simp)
  · apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro j
    exact norm_pds_le_jnorm (k := 2) (l := [i, j]) hv (by simp)

/-- Scale a spatial cutoff to width `1/n`. Pay for two derivatives on
it by an `r^(-2)` majorant (Chain Rule on a fixed compact). -/
lemma decay {v : V 4 → ι → ℝ} (cv : ContDiff ℝ 2 v)
    {g : V 3 → ℝ} (cg : ContDiff ℝ 2 g) :
    ∃ D ≥ (0 : ℝ), ∀ n : ℝ, 1 ≤ n → ∀ x ∈ M.k, M.Y x ≠ 0 → ‖n • M.Y x‖ ≤ 1 →
      ‖j2 ((g ∘ (n • M.Y)) • v) x‖ ≤ D * ‖M.Y x‖ ^ (-(2 : ℝ)) := by
  have cvj : Continuous (jnorm 2 v) := cv.continuous_jnorm (k := 2)
  have cgj : Continuous (jnorm 2 g) := cg.continuous_jnorm (k := 2)
  have cyj : ContinuousOn (jnorm 2 M.Y) M.k := fun x hx =>
    ((M.regular x hx).sp.continuousAt_jnorm (k := 2)).continuousWithinAt
  obtain ⟨a, ha⟩ := M.compact.bddAbove_image cvj.continuousOn
  obtain ⟨b, hb⟩ := M.compact.bddAbove_image cyj
  obtain ⟨c, hc⟩ := (isCompact_closedBall 0 1).bddAbove_image cgj.continuousOn
  refine ⟨2 ^ 2 * ((Nat.factorial 2 : ℝ) * |c| * (max 1 |b|)^2) * |a|,
    by positivity, fun n hn x hx hY h => ?_⟩
  have hy : ContDiffAt ℝ 2 M.Y x := (M.regular x hx).sp
  have chy : ContDiffAt ℝ 2 (n • M.Y) x := contDiffAt_const.smul hy
  have chg : ContDiffAt ℝ 2 (g ∘ (n • M.Y)) x := cg.comp_contDiffAt x chy
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hr : n ≤ ‖M.Y x‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn0] at h
    rwa [← one_div, le_div_iff₀ (norm_pos_iff.mpr hY)]
  have jb : jnorm 2 M.Y x ≤ max 1 |b| := (hb (mem_image_of_mem _ hx)).trans
    ((le_abs_self _).trans (le_max_right ..))
  have hb' : max 1 (jnorm 2 (n • M.Y) x) ≤ ‖M.Y x‖⁻¹ * max 1 |b| := by
    rw [jnorm_const_smul n (k := 2) hy, Real.norm_eq_abs, abs_of_nonneg hn0]
    exact max_le (one_le_mul_of_one_le_of_one_le (hn.trans hr) (le_max_left ..))
      (mul_le_mul hr jb (jnorm_nonneg ..) (by positivity))
  refine ((jet_bound (show ContDiffAt ℝ 2 ((g ∘ (n • M.Y)) • v) x from
    chg.smul cv.contDiffAt)).trans (jnorm_smul chg cv.contDiffAt)).trans ?_
  calc
    _ ≤ 2 ^ 2 * ((Nat.factorial 2 : ℝ) * |c| * (‖M.Y x‖⁻¹ * max 1 |b|)^2) * |a| := by
      have hx' : (n • M.Y) x ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact h
      apply mul_le_mul _ ((ha (mem_image_of_mem _ hx)).trans (le_abs_self _))
        (jnorm_nonneg ..) (by positivity)
      exact mul_le_mul_of_nonneg_left ((jnorm_comp cg.contDiffAt chy).trans (by
        gcongr
        exact (hc ⟨_, hx', rfl⟩).trans (le_abs_self _))) (by norm_num)
    _ = _ := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, mul_pow, inv_pow]
      ac_rfl

/-- Germs and cost required of cutoff sequence `θ` near the singular set.
It also has a fixed localization to the chart. -/
structure Test (v : V 4 → ι → ℝ) (θ : ℕ → V 4 → ℝ) (D : ℝ) : Prop where
  range (n : ℕ) (x : V 4) : θ n x ∈ Icc 0 1
  cd (n : ℕ) : ContDiff ℝ 2 (θ n)
  supp (n : ℕ) : tsupport (θ n) ⊆ M.k
  one (n : ℕ) (x : V 4) : x ∈ M.s → ∀ᶠ y in 𝓝 x, θ n y = 1
  drop : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ tsupport (θ n)
  nonneg : 0 ≤ D
  jet (n : ℕ) (x : V 4) : x ∈ tsupport (θ n) → M.Y x ≠ 0 →
    ‖j2 (θ n • v) x‖ ≤ D * ‖M.Y x‖ ^ (-(2 : ℝ))

lemma tests {v : V 4 → ι → ℝ} (cv : ContDiff ℝ 2 v) :
    ∃ θ D, Test M v θ D := by
  obtain ⟨χ, cχ, sχ, rχ, eχ⟩ := cutoff M.closed M.compact.isClosed M.sub
  obtain ⟨g, cg, sg, rg, eg⟩ := cutoff (A := {(0 : V 3)}) isClosed_singleton
    (K := Metric.closedBall 0 1) Metric.isClosed_closedBall
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds _ zero_lt_one)))
  let a (n : ℕ) : ℝ := n + 1
  let θ (n : ℕ) := (g ∘ (a n • M.Y)) * χ
  have st (n) : tsupport (θ n) ⊆ M.k := tsupport_mul_subset_right.trans sχ
  have cy (n x) (hx : x ∈ M.k) : ContDiffAt ℝ 2 (a n • M.Y) x :=
    contDiffAt_const.smul (M.regular x hx).sp
  have sm (n x) (hx : x ∈ tsupport (θ n)) : ‖a n • M.Y x‖ ≤ 1 := by
    have hk := st n hx
    rw [← dist_zero_right, ← Metric.mem_closedBall]
    apply sg
    by_contra hs
    have h := notMem_tsupport_iff_eventuallyEq.mp hs
    have hz : θ n =ᶠ[𝓝 x] 0 := by
      filter_upwards [(cy n x hk).continuousAt.eventually h] with y hy
      exact mul_eq_zero_of_left hy _
    exact notMem_tsupport_iff_eventuallyEq.mpr hz hx
  obtain ⟨D, hD, dec⟩ := M.decay (v := χ • v) (cχ.smul cv) cg
  have ha (n) : 1 ≤ a n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨θ, D, ?_, ?_, st, ?_, ?_, hD, ?_⟩
  · intro n x
    exact ⟨mul_nonneg (rg _).1 (rχ _).1, (mul_le_of_le_one_left (rχ _).1 (rg _).2).trans (rχ _).2⟩
  · intro n
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ M.k
    · exact (cg.comp_contDiffAt x (cy n x hx)).mul cχ.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (st n h)))
  · intro n x hx
    have h : (a n • M.Y) x ∈ ({0} : Set (V 3)) := by
      change a n • sp (M.z x) = 0
      rw [M.axis x hx, smul_zero]
    filter_upwards [(cy n x (M.sub_k hx)).continuousAt.eventually (eg _ h), eχ x hx]
      with y hy hχ using by
        dsimp only [θ, Pi.mul_apply, Function.comp_apply]
        rw [hy, hχ, mul_one]
  · filter_upwards [M.off] with x hx
    have haT : Tendsto a atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    filter_upwards [haT.eventually (eventually_gt_atTop (1 / ‖M.Y x‖))] with n ht hs
    have h := sm n x hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (ha n))] at h
    exact not_lt_of_ge h ((div_lt_iff₀ (norm_pos_iff.mpr (hx (st n hs)))).mp ht)
  · intro n x ht hx
    unfold θ
    rw [mul_smul]
    exact dec _ (ha n) _ (st n ht) hx (sm n x ht)

lemma primitive {v : V 4 → ι → ℝ} {θ : ℕ → V 4 → ℝ} {D} (h : Test M v θ D)
    {f : V 4 → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x, (1 - θ n x) * f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence _ _ hf.norm
  · exact fun n => .of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (h.range n x).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (h.range n x).1)
  · filter_upwards [h.drop] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    simp only [image_eq_zero_of_notMem_tsupport hn, sub_zero, one_mul]
  · intro n
    exact (continuous_const.sub (h.cd n).continuous).aestronglyMeasurable.mul
      hf.aestronglyMeasurable

include M in
lemma int_pair {w : V 4 → ι → ℝ}
    (cw : Continuous w) (sw : HasCompactSupport w) :
    Integrable (fun x => u x ⬝ᵥ w x) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hi : LocallyIntegrable (fun x => u x i) volume := by
    intro x
    obtain ⟨s, hs, hu⟩ := M.locallyIntegrable x
    let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ⟨s, hs, L.integrable_comp hu⟩
  exact hi.integrable_smul_right_of_hasCompactSupport
    (continuous_pi_iff.mp cw i) (sw.comp_left (g := fun (f : ι → ℝ) => f i) rfl)

open scoped FastInstances.Normed
def dot : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  bundle₂ dotProduct add_dotProduct (fun _ _ _ => smul_dotProduct ..)
    dotProduct_add (fun _ _ _ => dotProduct_smul ..)

/-- Term against the adjoint on `θ • v`; the integrand can be dominated
uniformly by a multiple of `r^(-1/2 - 2)` on the compact patch. -/
lemma adjoint_error {v : V 4 → ι → ℝ} {θ : ℕ → V 4 → ℝ} {D} (h : Test M v θ D)
    {P : V 4 → Jet2 (ι → ℝ) →L[ℝ] (ι → ℝ)} (cP : Continuous P)
    (w : ℕ → V 4 → ι → ℝ)
    (cw : ∀ n, Continuous (w n))
    (sw : ∀ n, tsupport (w n) ⊆ tsupport (θ n))
    (def_w : ∀ n x, w n x = P x (j2 (θ n • v) x)) :
    Tendsto (fun n => ∫ x, u x ⬝ᵥ w n x) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hc, hbound⟩ := M.bound
  let d := ‖dot (ι := ι)‖
  have hd : 0 ≤ d := norm_nonneg (dot (ι := ι))
  let g := fun x => (d * C * (‖P x‖ * D)) * ‖M.Y x‖ ^ (-(1/2 + 2 : ℝ))
  have hg : Integrable (M.k.indicator g) := by
    apply IntegrableOn.integrable_indicator _ M.compact.measurableSet
    exact (M.singular_integrable (a := 1/2 + 2) (by norm_num)).continuousOn_smul
      (f := fun x => d * C * (‖P x‖ * D))
      (continuous_const.mul (cP.norm.mul continuous_const)).continuousOn M.compact
  rw [← integral_zero (α := V 4) ℝ]
  refine tendsto_integral_of_dominated_convergence _ ?_ hg ?_ ?_
  · intro n
    have hc' : HasCompactSupport (w n) :=
      M.compact.of_isClosed_subset (isClosed_tsupport _) ((sw n).trans (h.supp n))
    exact (M.int_pair (cw n) hc').aestronglyMeasurable
  · intro n
    filter_upwards [M.off] with x hx
    by_cases hs : x ∈ tsupport (θ n)
    · have hk := h.supp n hs
      have hz := hx hk
      rw [indicator_of_mem hk]
      calc
        ‖u x ⬝ᵥ w n x‖ ≤ d * ‖u x‖ * ‖w n x‖ := (dot (ι := ι)).le_opNorm₂ (u x) (w n x)
        _ ≤ d * (C * ‖M.Y x‖ ^ (-(1/2 : ℝ))) *
            (‖P x‖ * (D * ‖M.Y x‖ ^ (-(2 : ℝ)))) := by
          gcongr
          · exact hbound x hk hz
          · rw [def_w]
            exact ((P x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (h.jet n x hs hz) (norm_nonneg _))
        _ = g x := by
          dsimp only [g]
          rw [neg_add_rev, Real.rpow_add (norm_pos_iff.mpr hz)]
          ac_rfl
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hs (sw n h')),
        dotProduct_zero, norm_zero]
      exact indicator_nonneg (fun x _ => by dsimp only [g]; have := h.nonneg; positivity) _
  · filter_upwards [h.drop] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hn (sw n h')), dotProduct_zero]

/-! ### Extending the weak equation past the axis -/

open Shard

/-- Cut the test field away from singularities, integrate by parts there,
then restore the test field using dominated convergence. -/
theorem weak {p : V 4 → LC ι ℝ} {f v : V 4 → ι → ℝ}
    (hp : ContDiff ℝ 2 p)
    (heq : ∀ x, x ∉ M.s → act p u x = f x)
    (hv : ContDiff ℝ 2 v) (sv : HasCompactSupport v)
    (hf : Integrable (fun x => f x ⬝ᵥ v x)) :
    (∫ x, u x ⬝ᵥ act (adj p) v x) = ∫ x, f x ⬝ᵥ v x := by
  obtain ⟨θ, D, ht⟩ := M.tests hv
  have ha x : ContDiffAt ℝ 0 (adj p) x := adj_cd hp.contDiffAt (by norm_num)
  have c {v : V 4 → ι → ℝ} (h : ContDiff ℝ 2 v) : Continuous (act (adj p) v) :=
    continuous_iff_continuousAt.mpr fun x => (act_cd (ha x) h.contDiffAt (by norm_num)).continuousAt
  have hc : Integrable (fun x => u x ⬝ᵥ act (adj p) v x) := M.int_pair (c hv)
    (sv.of_isClosed_subset (isClosed_tsupport _) (tsupport_act ..))
  let e (n) := θ n • v
  let w (n) := act (adj p) (e n)
  have ce (n) : ContDiff ℝ 2 (e n) := (ht.cd n).smul hv
  have se (n) : tsupport (e n) ⊆ tsupport (θ n) :=
    closure_mono fun _ hx hz => hx (by dsimp only [e, Pi.smul_apply']; rw [hz, zero_smul])
  have hs (n) : HasCompactSupport (e n) :=
    M.compact.of_isClosed_subset (isClosed_tsupport _) ((se n).trans (ht.supp n))
  have sw (n) : tsupport (w n) ⊆ tsupport (θ n) := (tsupport_act ..).trans (se n)
  have hlim : Tendsto (fun n => ∫ x, u x ⬝ᵥ w n x) atTop (𝓝 0) :=
    M.adjoint_error ht (P := fun x => LC.residL ι ℝ (adj p x))
      ((LC.residL ι ℝ).continuous.comp
        (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt))
      w (fun n => c (ce n)) sw (fun _ _ => rfl)
  let I := ∫ x, u x ⬝ᵥ act (adj p) v x
  suffices Tendsto (fun n => ∫ x, (1 - θ n x) * (f x ⬝ᵥ v x)) atTop (𝓝 I) from
    tendsto_nhds_unique this (M.primitive ht hf)
  rw [← sub_zero I]
  refine ((tendsto_const_nhds (x := I)).sub hlim).congr (fun n => ?_)
  let b := v - e n
  have cb : ContDiff ℝ 2 b := hv.sub (ce n)
  have hu (x) (hx : x ∈ tsupport b) : ContDiffAt ℝ 2 u x := by
    refine M.smooth x (fun h => ?_)
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [ht.one n x h] with y hy
    change v y - θ n y • v y = 0
    rw [hy, one_smul, sub_self]
  have iw : Integrable (fun x => u x ⬝ᵥ w n x) := M.int_pair (c (ce n))
    ((hs n).of_isClosed_subset (isClosed_tsupport _) (tsupport_act ..))
  dsimp only [I]
  rw [← integral_sub hc iw]
  refine Eq.trans ?_ ((ibp (fun _ _ => hp.contDiffAt) hu cb (sv.sub (hs n))).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have he := act_add (adj p) (cb.contDiffAt (x := x)) (ce n).contDiffAt
    rw [show b + e n = v from sub_add_cancel ..] at he
    dsimp only [w]
    rw [he, dotProduct_add, add_sub_cancel_right]
  · refine integral_congr_ae ?_
    filter_upwards [M.regular_ae] with x hx
    have : b x = (1 - θ n x) • v x := by rw [sub_smul, one_smul]; rfl
    rw [heq x hx, this, dotProduct_smul, smul_eq_mul]

end Mild
end

/-!
## III. Reading the singular response

For a single emitting node, subtracting a local singular solution
leaves a regular force. Test against the adjoint and read on all
incoming rays. PRS III.E, III.D.
-/

open _root_.Set _root_.Filter _root_.Matrix MeasureTheory WJ EAlg Ultra
open Cyl Stab Stab.Laser Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef Stab.Port Stab.Port.Control
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def packEquiv : Label × ℝ ≃ᵐ V 4 where
  toFun p := p.1.pack p.2
  invFun y := (Label.unpack y, y 0)
  left_inv _ := Prod.ext (Label.unpack_pack ..) rfl
  right_inv := Label.pack_unpack
  measurable_toFun := (Label.cd_pack (m := ∞)).continuous.measurable
  measurable_invFun := ((Label.cd_unpack (m := ∞)).continuous.prodMk
    (continuous_apply 0)).measurable

lemma pack_preserving : MeasurePreserving packEquiv := by
  have hv (n) : MeasurePreserving (txCLE n) :=
    MeasurePreserving.symm (txCLE n).symm.toHomeomorph.toMeasurableEquiv (vol_tx n)
  exact (hv 3).comp
    (((MeasurePreserving.id volume).prod (hv 2)).comp Measure.measurePreserving_swap)

/-- Volume accounting on a single lane. -/
lemma volume_lane {E : Set (Label × ℝ)} {φ : V 4 → V 4}
    {D : Label × ℝ → ℝ} {F : V 4 → ℝ}
    (he : MeasurableSet E)
    (hd : IntegrableOn D E)
    (hj : InjOn φ (packEquiv '' E))
    (hc : ∀ p ∈ E, DifferentiableAt ℝ φ (packEquiv p))
    (hf : Function.support F ⊆ φ '' (packEquiv '' E))
    (hv : ∀ p ∈ E, |(jacmat φ (packEquiv p)).det| * F (φ (packEquiv p)) = D p) :
    Integrable F ∧ (∫ x, F x) = ∫ p in E, D p := by
  have hp : packEquiv ⁻¹' (packEquiv '' E) = E := preimage_image_eq _ packEquiv.injective
  have hr : ∀ x ∈ packEquiv '' E, HasFDerivWithinAt φ (fderiv ℝ φ x) (packEquiv '' E) x := by
    rintro _ ⟨p, h, rfl⟩
    exact (hc p h).hasFDerivAt.hasFDerivWithinAt
  have hD : EqOn D ((fun y => |(fderiv ℝ φ y).det| • F (φ y)) ∘ packEquiv) E := by
    intro p hp
    have : (jacmat φ (packEquiv p)).det = (fderiv ℝ φ (packEquiv p)).det :=
      LinearMap.det_toMatrix' _
    rw [← hv p hp, this]; rfl
  have hm := packEquiv.measurableSet_image.mpr he
  have hg := packEquiv.measurableEmbedding
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset hf,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hr hj,
      ← pack_preserving.integrableOn_comp_preimage hg, hp]
    exact hd.congr_fun hD he
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by_contra fun h => hx (hf h)),
      integral_image_eq_integral_abs_det_fderiv_smul volume hm hr hj,
      ← pack_preserving.setIntegral_preimage_emb hg, hp]
    exact setIntegral_congr_fun he hD.symm

/-! ### Label integral of the source -/

def apron (W : Way) (i : UnitID) : Set (Label × ℝ) :=
  {p | p.1 ∈ W.labels i ∧ W.clock i p.1.1 < p.2}

def density (W : Way) (i : UnitID) (Z : Label → ℝ) (v : Fabric) : Label × ℝ → ℝ :=
  fun p => Z p.1 * (Antenna.outgoing W i p ⬝ᵥ v (W.place i.origin i p.1 p.2))

variable {W : Way} {i : UnitID} {Z : Label → ℝ}
namespace Flash
variable (f : Flash W i Z)
include f

lemma apron_ct (p : Label × ℝ) (hp : p.1 ∈ W.labels i) :
    ContinuousAt (fun p => W.clock i p.1.1) p :=
  (f.G.clock_cd f.hi hp).continuousAt.comp (x := p) (f := fun p : Label × ℝ => p.1.1)
    continuous_fst.fst.continuousAt

lemma apron_ok : MeasurableSet (apron W i) := by
  apply IsOpen.measurableSet
  refine isOpen_iff_mem_nhds.mpr (fun p hp => ?_)
  filter_upwards [continuous_fst.continuousAt (x := p) ((W.labels_open i).mem_nhds hp.1),
    (f.apron_ct p hp.1).eventually_lt continuous_snd.continuousAt hp.2]
    with q hq ht using ⟨hq, ht⟩

lemma pass {l : Label} {t : ℝ} (h : (l, t) ∈ apron W i) :
    W.Pass i.origin i l t :=
  ⟨f.hi, h.1, (f.G.start_clock f.hi h.1).trans h.2, fun _ => h.2.ne'⟩

lemma integrable {v : Fabric} (cv : Continuous v) (hv : HasCompactSupport v) :
    IntegrableOn (density W i Z v) (apron W i) := by
  classical
  let R := {l | W.size i l ≤ 1} ×ˢ ((fun x => x 0) '' tsupport v)
  have hR : IsCompact R :=
    (f.G.compact_labels f.hi 1).prod (hv.image (continuous_apply _))
  have hs {p} (hp : p ∈ R) : p.1 ∈ W.labels i :=
    (show W.size i p.1 ≤ 1 from hp.1).trans_lt (by norm_num)
  let K := {p ∈ R | W.clock i p.1.1 ≤ p.2}
  have hK : IsCompact K := hR.of_isClosed_subset (hR.isClosed.isClosed_le
    (fun p hp => (f.apron_ct p (hs hp)).continuousWithinAt)
    continuous_snd.continuousOn) (fun _ h => h.1)

  have c : ContinuousOn (density W i Z v) K := by
    rintro ⟨l, t⟩ hp
    have ha : W.start i.origin i l < t := (f.G.start_clock f.hi (hs hp.1)).trans_le hp.2
    exact ((f.cd.continuous.comp continuous_fst).continuousAt.mul
      ((Antenna.outgoing_ct f.G f.hi (hs hp.1) ha).dotProduct
        (cv.continuousAt.comp (f.G.place_cd f.hi (hs hp.1) ha.le).continuousAt))).continuousWithinAt
  apply ((c.integrableOn_compact hK).integrable_indicator hK.measurableSet).integrableOn.congr_fun
    _ f.apron_ok
  intro p hp
  by_cases hk : p ∈ K
  · exact indicator_of_mem hk _
  rw [indicator_of_notMem hk, density]
  by_cases hz : Z p.1 = 0
  · rw [hz, zero_mul]
  have hx : v (W.place i.origin i p.1 p.2) = 0 :=
    by_contra fun hx => hk ⟨⟨f.support _ hz, ⟨_, subset_tsupport _ hx, rfl⟩⟩, hp.2.le⟩
  rw [hx, dotProduct_zero, mul_zero]

lemma integral_pair (v : Fabric) (l : Label) :
    (∫ t : ℝ, (apron W i).indicator (density W i Z v) (l, t)) =
      Z l * (Signal.Source.beam (W.met i.origin) (W.node i) l).pair v := by
  by_cases hz : Z l = 0
  · rw [hz, zero_mul, ← integral_zero (α := ℝ) ℝ]
    refine integral_congr_ae (.of_forall fun t => ?_)
    exact indicator_apply_eq_zero.mpr (fun _ => by simp only [density, hz, zero_mul])
  have hl := f.labels l hz
  rw [Signal.Source.pair, integral_Ici_eq_integral_Ioi, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [show (Signal.Source.beam (W.met i.origin) (W.node i) l).start = W.clock i l.1 by rfl]
  by_cases ht : W.clock i l.1 < t
  · have ha := (f.G.start_clock f.hi hl).trans ht
    have he : W.sky i.origin i l t =
        Signal.sky (W.met i.origin) (W.node i) l t := f.G.home f.hi hl ha.le
    rw [indicator_of_mem (show (l, t) ∈ apron W i from ⟨hl, ht⟩),
      indicator_of_mem (show t ∈ Ioi (W.clock i l.1) from ht),
      density, ← W.sky_place, Antenna.outgoing]
    dsimp only
    rw [he]; rfl
  · rw [indicator_of_notMem (show (l, t) ∉ apron W i from fun h => ht h.2),
      indicator_of_notMem (show t ∉ Ioi (W.clock i l.1) from ht)]

/-- Change of variables for the emission field: cancellation of
the ray Jacobian leaves a weight agreeing with the one used by `Signal`. -/
lemma flux (l : Label) (t : ℝ) (hp : (l, t) ∈ apron W i) (v : Fabric) :
    let x := W.place i.origin i l t
    |(jacmat (W.map i.origin i) (l.pack t)).det| * (W.emission i Z x ⬝ᵥ v x)
      = density W i Z v (l, t) := by
  have h := (f.pass hp).on
  have hk := f.G.k_sky h
  rw [Way.orientation, ite_eq_left rfl, one_smul, W.place_time] at hk
  have hj := f.G.jac_det_ne h
  rw [f.G.inv_eq h, W.place_time] at hj
  dsimp only
  rw [f.G.emission_on h hp.2, Way.flux, f.G.index_eq h, f.G.proper_eq h,
    f.G.inv_eq h, W.place_time,
    density, Antenna.outgoing]
  simp only [Signal.send, W.sky_t, Sky.nullVec, W.sky_place, Way.nullVec,
    Way.base, Way.vol, hk, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, div_mul_eq_div_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hj)]
  ac_rfl

omit f in
lemma pack_map (l t) :
    W.map i.origin i (packEquiv (l, t)) = W.place i.origin i l t :=
  W.map_pack ..

/-- Weak form of the source: integral of outgoing beams. -/
lemma push {v : Fabric} (cv : Continuous v) (hv : HasCompactSupport v) :
    Integrable (fun x => W.emission i Z x ⬝ᵥ v x) ∧
    (∫ x, W.emission i Z x ⬝ᵥ v x)
      = ∫ l, Z l * (Signal.Source.beam (W.met i.origin) (W.node i) l).pair v := by
  have hi := f.integrable cv hv
  have hr : (∫ p in apron W i, density W i Z v p)
      = ∫ l, Z l * (Signal.Source.beam (W.met i.origin) (W.node i) l).pair v := by
    rw [← integral_indicator f.apron_ok, Measure.volume_eq_prod, integral_prod]
    · exact integral_congr_ae (.of_forall (f.integral_pair v))
    · rw [← Measure.volume_eq_prod]
      exact hi.integrable_indicator f.apron_ok
  rw [← hr]
  apply volume_lane (φ := W.map i.origin i) f.apron_ok hi
  · apply LeftInvOn.injOn (f₁' := W.inv i.origin)
    rintro _ ⟨⟨l, t⟩, hp, rfl⟩
    rw [pack_map, f.G.inv_eq (f.pass hp).on]; rfl
  · rintro ⟨l, t⟩ hp
    unfold Way.map
    apply (DifferentiableAt.comp (g := Function.uncurry (W.place i.origin i))
      (f := fun x : V 4 => (Label.unpack x, x 0)) _ _
      (((Label.cd_unpack (m := ∞)).differentiable (by decide)).prodMk
        (differentiable_apply 0) _))
    rw [show Label.unpack (packEquiv (l, t)) = l from Label.unpack_pack ..]
    exact (f.G.place_cd f.hi hp.1 (f.pass hp).after.le).differentiableAt (by decide)
  · intro x hx
    obtain ⟨l, h, ht, -⟩ := f.on (x := x) fun he => hx (by simp only [he, zero_dotProduct])
    exact ⟨_, ⟨(l, x 0), ⟨h.small, ht⟩, rfl⟩, by rw [pack_map, h.eq]⟩
  · rintro ⟨l, t⟩ hp
    rw [pack_map]
    exact f.flux l t hp v

end Flash

/-! ### The corrected volley -/

/-- Potential singular set. -/
def fuseLine (W : Way) (i : UnitID) : Set (V 4) :=
  {x ∈ W.hole i | sp (W.loc i x) = 0}

open Way (L)

structure Sender (W : Way) (P : Signal.Forecast) (i : UnitID)
    (Z : Label → ℝ) (p g : Fabric) : Prop extends Flash W i Z where
  fire : Flame W P i Z p g
  axis : AxisShape (15 * L) (p ∘ W.chart i)
  span (l) : l ∈ W.labels i → W.Edible i p l (W.seam i .back) (W.clock i l.1)
  forecast : ContDiff ℝ ∞ P
  home : i.Home W.ticks

namespace Sender
variable {P : Signal.Forecast} {p g u : Fabric} (s : Sender W P i Z p g)
include s

lemma chart {x} (hx : x ∈ W.diamond i (8 * L)) :
    W.loc i x ∈ dia (8 * L) ∧ W.chart i (W.loc i x) = x :=
  s.G.diamond_loc s.hi Way.eight_le x hx

lemma loc_cd {x} (hx : x ∈ W.diamond i (8 * L)) :
    ContDiffAt ℝ ∞ (W.loc i) x :=
  s.G.loc_cd s.hi ((s.G.tile_time s.hi (s.G.diamond_tile s.hi Way.eight_le hx)).trans (by norm_num))

lemma closed : IsClosed (fuseLine W i) :=
  (hole_closed s.G s.hi).isClosed_eq
    (fun _ hx => (s.loc_cd (W.hole_diamond _ hx)).sp.continuousAt.continuousWithinAt)
    continuousOn_const

lemma off {x} (hx : x ∉ W.hole i) : p x = 0 :=
  by_contra fun h => hx (s.fire.support h)

lemma regular {x} (hx : x ∉ fuseLine W i) :
    ContDiffAt ℝ ∞ p x ∧ g x + Shard.act P p x = W.emission i Z x := by
  by_cases hm : x ∈ W.hole i
  · obtain ⟨ha, he⟩ := s.chart (W.hole_diamond _ hm)
    have h : punct (15 * L) (W.loc i x) :=
      ⟨dia_mono (by norm_num [L]) ha,
        (norm_pos_iff.mpr (fun hz => hx ⟨hm, hz⟩)).trans_le (norm_le_rad _)⟩
    rw [← he]
    exact ⟨s.fire.smooth _ h, s.fire.inside _ h⟩
  have h : p =ᶠ[𝓝 x] 0 :=
    ((hole_closed s.G s.hi).isOpen_compl.eventually_mem hm).mono (fun _ => s.off)
  rw [Shard.act_congr rfl h, Shard.act_zero, Pi.zero_apply, add_zero]
  exact ⟨contDiffAt_const.congr_of_eventuallyEq h, s.fire.outside _ hm⟩

lemma mild (hu : ContDiff ℝ ∞ u) :
    ∃ M : Mild (u + p), M.s = fuseLine W i := by
  have hc := (s.G.tile_compact s.hi).of_isClosed_subset (hole_closed s.G s.hi)
    (s.G.hole_tile s.hi)
  obtain ⟨k, hk, hs, hd⟩ := exists_compact_between hc (s.G.diamond_open s.hi Way.eight_le)
    (W.hole_diamond _)
  refine ⟨⟨k, fuseLine W i, W.loc i, W.chart i, hk, s.closed, fun _ h => hs h.1,
    fun _ h => h.2, fun _ h => (s.chart (hd h)).2,
    fun _ h => (s.loc_cd (hd h)).of_le (by decide), fun x hx => ?_,
    fun _ hx => (hu.contDiffAt.add (s.regular hx).1).of_le (by decide),
    ?_⟩, rfl⟩
  · exact (s.G.chart_cd s.hi
      ((dia_time (s.chart (hd hx)).1).le.trans (by norm_num [L]))).of_le (by decide)
  obtain ⟨B, hB⟩ := hk.bddAbove_image hu.continuous.norm.continuousOn
  obtain ⟨C, hC, hp⟩ := s.axis.growth (show 8 * L < 15 * L from by norm_num [L])
    (show (0 : ℝ) < 1/2 from by norm_num) 0
  refine ⟨|B| + C, by positivity, fun x hx hz => ?_⟩
  obtain ⟨ha, he⟩ := s.chart (hd hx)
  have hn := norm_pos_iff.mpr hz
  have hy : punct (8 * L) (W.loc i x) := ⟨ha, hn.trans_le (norm_le_rad _)⟩
  rw [add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have ht : ‖sp (W.loc i x)‖ ≤ 1 :=
      (norm_le_rad _).trans (hy.1.rz.le.trans (by norm_num [L]))
    exact (hB (mem_image_of_mem _ hx)).trans ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn ht (by norm_num))))
  · have h := hp _ hy
    rw [jnorm_zero, Function.comp_apply, he, Nat.cast_zero, neg_zero, zero_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn (norm_le_rad _) (by norm_num)) hC.le)

lemma location {x} (hx : x ∈ W.hole i ∨ g x ≠ 0) :
    0 < x 0 ∧ rad (sp x) ≤ 0.12 := by
  by_cases hm : x ∈ W.hole i
  · have ht := s.G.hole_tile s.hi hm
    exact ⟨(Antenna.in_slot s.home (s.G.tile_slot s.hi ht)).1,
      (s.G.near s.hi x (ht.trans (by norm_num))).le.trans (by norm_num)⟩
  have hz := hx.resolve_left hm
  rw [s.fire.outside _ hm] at hz
  obtain ⟨l, h, ht, -⟩ := s.on hz
  refine ⟨(Antenna.in_slot s.home (s.G.clock_in_slot s.hi h.small)).1.trans ht, ?_⟩
  rw [← h.eq]
  exact (s.G.out_rad s.hi h.small ht.le).le.trans (by norm_num)

lemma watch : Signal.Watch 0 g :=
  ⟨s.fire.regular, fun _ hx => by_contra fun h => hx.not_gt (s.location (.inr h)).1,
    fun _ h => (s.location (.inr h)).2⟩

/-- The pole plus the regular wave for the regular part of the source
is a weak solution in exactly the sense of `Signal`. Uses chart
removability (`Mild.weak`) and the flux change of variables (`push`). -/
lemma single (hu : Signal.Watch 0 u) (he : Shard.act P u = g) :
    Signal.Single (W.met i.origin) P (W.node i) Z (u+p) := by
  obtain ⟨M, hm⟩ := s.mild hu.smooth
  refine ⟨s.cd, s.compact, M.locallyIntegrable, fun x h => ?_, ⟨0, fun x hx => ?_⟩, ?_⟩
  · by_cases hx : x ∈ W.hole i
    · exact (s.location (.inl hx)).2
    rw [Pi.add_apply, s.off hx, add_zero] at h
    exact hu.supp _ h
  · rw [Pi.add_apply, hu.past _ hx, s.off (fun h => hx.not_gt (s.location (.inl h)).1), add_zero]
  · intro v cv hv
    obtain ⟨hf, eqn⟩ := s.push cv.continuous hv
    rw [← eqn]
    refine M.weak (s.forecast.of_le (by decide)) ?_ (cv.of_le (by decide)) hv hf
    intro x hx
    rw [hm] at hx
    rw [Shard.act_add P (hu.smooth.contDiffAt.of_le (by decide))
      ((s.regular hx).1.of_le (by decide)), he]
    exact (s.regular hx).2

/-! ### Receiver regularity and reading -/

variable {j : UnitID}

/-- The emitting axis stays off every active lane in this chamber. -/
lemma avoids {l x} (hx : W.On i.origin j l x) : x ∉ fuseLine W i := by
  rintro ⟨h, e⟩
  have eq := s.G.tile_own s.hi rfl (s.G.hole_tile s.hi h) hx
  subst j
  exact s.G.diamond_axis hx (W.diamond_mono i Way.eight_le (W.hole_diamond i h)) e

variable {l : Label} (hj : W.has j) (hl : l ∈ W.labels j)
local notation "a" => W.kick j.origin j
local notation "b" => W.seam j Half.back
local notation "c" => W.clock j (Prod.fst l)

include hj hl

lemma pass {t} (ht : t ∈ Ico a c) : W.Pass j.origin j l t :=
  ⟨hj, hl, (s.G.start_kick _ hj hl).trans_le ht.1, fun _ => ht.2.ne⟩

/-- Other node: never hits the sender pole on the open arc, as a foreign
lane cannot visit the sender tile. Self: the pole is only seen on
the short segment. -/
lemma pole_read (hs : i.origin = j.origin) :
    W.Edible j p l a c ∧ W.long j p l = if i = j then W.short i p l else 0 := by
  have ha := s.G.kick_seam hj
  have hc := (s.G.seams hj hl).1
  by_cases e : i = j
  · subst i
    have hz : ∀ t ∈ uIoo a b,
        p (W.sky j.origin j l t).1 = (0 : Fabric) (W.sky j.origin j l t).1 := by
      rw [uIoo_of_lt ha]
      intro t ht
      rw [W.sky_place]
      exact s.off ((s.G.back_stretch hj hl ((s.G.start_kick _ hj hl).trans ht.1)
        ht.2.le).2.2 j hj rfl)
    have he := (Way.Edible.zero W j l a b).congr (fun _ ht => (hz _ ht).symm)
    have hp := s.span l hl
    exact ⟨he.trans hp, by rw [Way.long, ← Way.read_trans he hp, Way.read_congr hz, W.read_zero,
      zero_add, ite_eq_left rfl]; rfl⟩
  · have hz : ∀ t ∈ uIoo a c,
        p (W.sky j.origin j l t).1 = (0 : Fabric) (W.sky j.origin j l t).1 := by
      rw [uIoo_of_lt (ha.trans hc)]
      intro t ht
      rw [W.sky_place]
      exact s.off (fun h => e (s.G.tile_own s.hi hs.symm (s.G.hole_tile s.hi h)
        (s.pass hj hl ⟨ht.1.le, ht.2⟩).on))
    exact ⟨(Way.Edible.zero ..).congr (fun _ ht => (hz _ ht).symm),
      by rw [Way.long, Way.read_congr hz, W.read_zero, ite_eq_right e]⟩

local notation "m" => W.met j.origin

lemma sky {t} (ht : a ≤ t) : Signal.sky m (W.node j) l t = W.sky j.origin j l t :=
  (s.G.home hj hl ((s.G.start_kick _ hj hl).le.trans ht)).symm

lemma pick {t} (ht : a ≤ t) : Signal.pick m (W.node j) u l t = W.rate j u l t := by
  rw [Signal.pick, s.sky hj hl ht]
  rfl

lemma taper {χ : ℝ → ℝ} (hh : ∀ x ∈ W.hole i, χ (x 0) = 1)
    {t} (ht : a ≤ t) :
    χ t * Signal.pick m (W.node j) (u+p) l t =
      W.rate j ((fun x => χ (x 0) • u x) + p) l t := by
  rw [s.pick hj hl ht, ← W.rate_smul]
  apply Way.rate_congr
  rw [W.sky_place, Pi.smul_apply, Pi.add_apply, smul_add, Pi.add_apply, W.place_time]
  by_cases h : W.place j.origin j l t ∈ W.hole i
  · rw [show χ t = 1 from hh _ h, one_smul, one_smul]
  · rw [s.off h, smul_zero]

/-- Tapered reading law for use in replay. The taper is trivial on the pole
support. The integral kernel is used on an open reading arc (no value of
the possibly singular solution is needed at its endpoint). -/
lemma read (hu : Signal.Watch 0 u) (he : Shard.act P u = g) (hs : i.origin = j.origin)
    {r χ K reflex}
    (hc : Continuous χ) (hh : ∀ x ∈ W.hole i, χ (x 0) = 1)
    (sig : Signal.Sends m P (W.node i) (W.node j) reflex χ r K)
    (hz : tsupport Z ⊆ Metric.ball 0 r) (hr : l ∈ Metric.ball 0 r) :
    W.long j (fun x => χ (x 0) • u x) l + (if i = j then W.short i p l else 0) =
      ∫ t in (if reflex then Iio l.1 else univ), ∫ d, K (l, t, d) * Z (t, d) := by
  obtain ⟨hp, ep⟩ := s.pole_read hj hl hs
  have ha := (s.G.kick_seam hj).trans (s.G.seams hj hl).1
  have shot := s.single hu he
  rw [hs] at shot
  have ew : W.Edible j (fun x => χ (x 0) • u x) l a c :=
    edible s.G hj hl ((hc.comp (continuous_apply 0)).smul hu.smooth.continuous)
  rw [← ep, Way.long, Way.long, ← Way.read_add ew hp]
  refine Eq.trans ?_ (sig.law shot hz l hr a ha ?_ ?_ ?_ ?_)
  · exact (intervalIntegral.integral_congr (fun t ht =>
      (s.taper hj hl hh ((uIcc_of_le ha.le).le ht).1).symm))
  · rw [s.sky hj hl le_rfl, W.sky_place]
    exact s.G.kick_rad _ hj hl
  · intro t ht
    rw [s.sky hj hl ht.1, W.sky_place]
    exact s.G.on_field (s.pass hj hl ht).on
  · intro t ht
    rw [s.sky hj hl ht.1, W.sky_place]
    have ho := (s.pass hj hl ht).on
    have hx : W.On i.origin j l (W.place j.origin j l t) := by rw [hs]; exact ho
    exact (s.closed.isOpen_compl.eventually_mem (s.avoids hx)).mono fun _ h =>
      hu.smooth.continuous.continuousAt.add (s.regular h).1.continuousAt
  · refine IntervalIntegrable.congr ?_ ((edible s.G hj hl hu.smooth.continuous).add hp)
    intro t ht
    exact (s.pick hj hl ((uIoc_of_le ha.le).le ht).1.le).symm

end Sender

/-! ### Arming a replay -/

open Replay

lemma fragment {F : Form} {p g : Fabric}
    (s : Sender F.way F.P i Z p g)
    (hz : Function.support Z ⊆ duty (F.r i) (F.r i))
    (hs : F.side = i.origin) (hw : 1 ≤ shift (F.wait i)) :
    Fragment F i Z p g := by
  refine ⟨s.watch, s.fire.outside, s.fire.inside, ?_⟩
  intro u hu he j hj hj' r K reflex sig hd l hl hr
  rw [hj'] at sig
  refine s.read hj hl hu he (hs.symm.trans hj') (χ := fun t => F.taper i t ^ 2)
    ((veil_cd _).continuous.pow 2) ?_ sig ?_ hr
  · intro x hx
    have h := (s.G.tile_slot s.hi (s.G.hole_tile s.hi hx)).2
    have ht : x 0 ≤ shift (i.slot + F.wait i) := by
      rw [shift_add, ← sub_le_iff_le_add']
      have hb := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) from by norm_num)
      exact h.le.trans (le_trans (by linarith only [hb]) hw)
    dsimp only [Form.taper]
    rw [veil_one ht, one_pow]
  · refine (closure_minimal hz ?_).trans hd

    exact (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)

open Render (VField)

lemma splinter [Tram] {Ω : Scale} {F : Hy Form} {d : Hy VField}
    {i : Hy UnitID} {Z : Hy (Label → ℝ)} {p g : Hy Fabric}
    (R : Way.Rig F.way Ω.K (fun i => shift (F.wait i)))
    (s : Pane Ω F.way d F.P i (F.r i))
    (hp : Ev (ContDiff ℝ ∞ F.P))
    (hi : Ev (i.Home F.way.ticks ∧ F.side = i.origin))
    (hw : Ev (1 ≤ shift (F.wait i)))
    (hz : Emits Ω.sub (F.r i) (F.r i) Z)
    (t : Torch Ω F.way F.P i Z p g) :
    Frag Ω F i Z p g := by
  have f := s.flash hz
  have pole := t.pole s.scene
  refine ⟨?_, pole, ?_⟩
  · filter_upwards [f, t.core, t.axis.world, pole.edible, hp, hi, hz.support, hw]
      with j f ht ha he hp hi hz hw
    exact fragment ⟨f, ht, ha, he, hp, hi.1⟩ hz hi.2 hw
  · intro n x hx
    suffices h : TameAt Ω.sub g x from (h.jet n).bound
    by_cases h : Ev (x ∈ F.way.hole i)
    · exact t.tame _ h
    have hn : Ev (x ∉ F.way.hole i) := ev_not.mpr h
    refine (Antenna.emission_tame R s.tier_le f ?_ hn ?_).congr ?_
    · intro l
      exact ⟨hz.jets l, fun _ => hz.cd.mono fun h => h.contDiffAt⟩
    · filter_upwards [hx, hw] with j hx hw
      exact hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hw))
    · filter_upwards [hn, f, t.core] with j h f ht
      exact ((hole_closed f.G f.hi).isOpen_compl.eventually_mem h).mono fun y hy =>
        ht.outside y hy

/-- Pane and geometry prices give supplies for chamber replay. -/
public lemma arsenal [JointSolver] [JointTheory] [Tram] [Bank.ZoomAPI]
    {Ω : Scale} {F : Hy Form} {d : Hy VField}
    (R : Way.Rig F.way Ω.K (fun i => shift (F.wait i)))
    (hf : Ev F.Funds) (hp : Ev (ContDiff ℝ ∞ F.P))
    (panes : ∀ i : Hy UnitID, Ev (F.way.has i) → Ev (F.side = i.origin) →
      Pane Ω F.way d F.P i (F.r i))
    (height : ∀ i : Hy UnitID, Ev (F.way.has i) → Ev (1 ≤ shift (F.wait i))) :
    Arsenal Ω F := by
  have proj (i : Hy UnitID) (hi : Ev (i ∈ F.fund)) :
      Ev (F.way.has i ∧ (i.Home F.way.ticks ∧ F.side = i.origin)) :=
    (hf.and hi).mono fun ⟨hf, hi⟩ => (hf _).mp hi
  refine ⟨R.good.mono (fun G _ hi _ hl _ => edible G hi hl), ?_, ?_, ?_⟩
  · exact ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_imp.mpr fun h =>
      (panes i hi h).inner
  · intro i u hi
    obtain ⟨ha, hb⟩ := ev_and.mp (proj i hi)
    exact Antenna.masked_tame R (panes i ha (hb.mono fun h => h.2)).toAperture
      ha (hb.mono fun h => h.1)
  · refine ⟨fun i Z => (Pane.tinder Ω.K F.way d i Z).1,
      fun i Z => (Pane.tinder Ω.K F.way d i Z).2, ?_⟩
    intro i Z hi hz
    obtain ⟨ha, hb⟩ := ev_and.mp (proj i hi)
    have s := panes i ha (hb.mono fun h => h.2)
    exact splinter R s hp hb (height _ ha) hz (s.torch_tinder hz)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
