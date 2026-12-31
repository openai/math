module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.ThirdLensRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI

/-!
# Following rays from the core

Single-leg laboratory, ELens.8–9. Take a core label (pose argument at
left hatch, in normalized bundle coordinates), of subpower size. Here:

* Exact identification: bundle ODE gives real rays and transport
  (`Core.flight`), and extending by host flights gives rays through
  all three zones. Also as germ identities (`Core` and `Outer` `itinerary`).
* Read a crossing differential in physical Jacobi coordinates,
  via pullback to the corrected Fermi chart (`Core.crossing_eq`).
  Compare crossing and ideal aperture differential, then through
  outer flights (`Outer.landing_D`).
* `edge_sketch`: aperture responses (core label → pose at either cut
  of the leg) match ideal through all derivatives. `Sketch` = all size
  and derivative bounds ≲ 1 and match up to errors ≲ shutter length.

Next: `Enter` to launch with
the desired starting pose instead of the core label.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

public section
noncomputable section
open scoped Dominance Est EvRW

open scoped Accelerate

section
namespace Lab
open Extensions
open scoped Price
open Ribbon Ep _root_.Filter Topology Gauge

variable [Epoch] [Ladder] [Lab] [Ready]

/-! ## The local null paths -/

variable {p : ℋ Shot}

@[expose] def track [Cur] (v : Pose) (u : ℝ) : Shot := step (u, v)

/-- World velocity vector with respect to core parameter u. -/
@[expose] def stride [Cur] (p : Shot) :=
  (optics (step p)).mv (dir (step p))

@[expose] def tickLocal [Cur] (p : Shot) :=
  light (loc (step p)) * (vel (step p) 0)⁻¹

namespace Core
variable (h : Core p)
include h

private lemma in_chart :
    Ev (Coord.NullAt still (loc ∘ track p.2) (momentum ∘ track p.2)
      (vel (step p) 0)⁻¹ Set.univ p.1) := by
  have a := trajectory_pair (z := fun u => run (u, p.2)) h.stepped h.runs
  have s := h.stepped
  evt [a, s.disk.still_metric, h.runs, s.momentum_sym.uc.diff le_top, s.null_near, s.vel_pos]
    with d g r m n v
  have diff := ((hasDerivAt_id' p.1).prodMk r).differentiableAt
  have b : DifferentiableAt ℝ (track p.2) p.1 := diff
  have hg := g.lower (by decide : (1 : ℕ∞) ≤ 2)
  refine Coord.nullAt_of_space (x := loc ∘ track p.2) (p := momentum ∘ track p.2)
    hg d.1 (d.2.congr_deriv ?_)
    (DifferentiableAt.comp (g := momentum) (f := track p.2) p.1 m b)
    (b.continuousAt.eventually n) v.ne'
  change pushP (step p) =
    (vel (step p) 0)⁻¹ • X.tail (Coord.fullRhs still (loc (step p), momentum (step p))).2
  funext i
  rw [Pi.smul_apply, X.tail, Coord.fullRhs_snd hg]
  rfl

lemma temporal : Ev (TemporalAt 2 realG (here p)) := h.near.env.temporal

private lemma real_at : Ev (MetricAt 1 realG (here p)) :=
  h.temporal.mono fun t => t.metricAt.lower (by decide)

private lemma cylinder :
    Ev (Coord.NullAt realG (here ∘ track p.2) (baton ∘ track p.2)
      (tickLocal p) Set.univ p.1) := by
  have d := h.stepped.disk
  evt [h.in_chart, d.still_metric, d.light_sym.uc.ev_one le_top,
    d.cyl_eq, d.window_reg 2 le_top, h.stepped.optics_rank, h.stepped.real_at]
    with a g w e r j t
  have i : Coord.NullAt cyl (loc ∘ track p.2) (momentum ∘ track p.2)
      (tickLocal p) Set.univ p.1 :=
    (Coord.nullAt_conf (x := loc ∘ track p.2) (p := momentum ∘ track p.2)
      (G := still) (t := p.1) (a := (vel (step p) 0)⁻¹) (f := light)
      (g.lower (by decide)) w (Real.exp_ne_zero _)).mpr a
  have l := i.congr_metric (G' := pullMetric window realG) e.symm.eq_of_nhds e.symm.fderiv_eq
  have b := l.map r j t
  exact b

private lemma baton_pos :
    Ev (0 < (realG (here p)).inv.mv (baton p) 0) := by
  evt [h.baton_eq, h.tangent_pos, h.real_at] with b a g
  rw [b, physical, Transmit.physical, Mat.smul_mv, Mat.mv_smul, Mat.inv_mv_mv g.det]
  exact mul_pos (Real.exp_pos _) a

lemma emit_momentum :
    Ev (Ray.momentum realG 0 (emit p).1 (emit p).2 = baton (step p)) := by
  evt [h.cylinder, h.stepped.baton_pos, h.stepped.temporal] with c b g
  unfold Ray.momentum
  rw [emit_event]
  change Ray.cov (realG (here (step p))) 0 (X.tail (baton (step p))) = _
  exact Ray.cov_tail g.eventually_temporal.self_of_nhds
    (by rw [neg_zero]; exact c.null) b.le

private lemma along : Ev (Ray.AlongAt realG 0 (fun u => (emit (u, p.2)).1)
    (fun u => (emit (u, p.2)).2) (stride p 0) Set.univ p.1) := by
  evt [h.cylinder, h.stepped.baton_pos, h.stepped.temporal, h.traj_vel] with c b g d
  have a := Ray.alongAt_of_null (x := here ∘ track p.2) (p := baton ∘ track p.2)
    (G := realG) (s := p.1) (a := tickLocal p) g c b
  have d' : HasDerivAt (fun u => (here ∘ track p.2) u 0) (stride p 0) p.1 :=
    hasDerivAt_pi.mp d 0
  rw [d'.unique (hasDerivWithinAt_univ.mp a.time)]
  exact a

private lemma port :
    Ev (∀ v : X 4, Coord.CovAt realG (showAt p) (stride p)
      (fun u => (relay (u, p.2)).mv v) 0 Set.univ p.1) := by
  have d := h.stepped.disk
  have a := trajectory_pair (z := fun u => run (u, p.2)) h.stepped h.runs
  evt [d.window_reg 2 le_top, h.stepped.optics_rank, h.stepped.real_at, a, h.link_rate, d.cyl_eq]
    with w j g k l e
  intro v
  let J := (optics (rin, p.2)).inv.mv v
  let F : Mat 4 →L[ℝ] X 4 := Mat.clmEquiv.toContinuousLinearMap.flip J
  have b := F.hasFDerivAt.comp_hasDerivAt _ l
  change HasDerivAt (fun u => (link (u, p.2)).mv J)
    ((-((cable (step p)).mm (link p))).mv J) p.1 at b
  rw [Mat.neg_mv, Mat.mm_mv] at b
  have m : Coord.CovAt (pullMetric window realG) (loc (step p)) (dir (step p))
      (fun u => (link (u, p.2)).mv J) 0 Set.univ p.1 := by
    unfold Coord.CovAt
    rw [conn_congr e.eq_of_nhds e.fderiv_eq, zero_sub]
    exact b.hasDerivWithinAt
  have y := (Coord.covAt_pull (q := loc ∘ track p.2) (t := p.1)
    (G := realG) (F := window) (v := dir (step p)) w j g k.1.hasDerivWithinAt).mp m
  rw [Mat.mv_zero] at y
  simp only [relay, Mat.mm_mv]
  exact y

lemma stride_positive : Ev (0 < stride p 0) := h.stepped.time_pos

lemma stride_symbol : K.g.Sym ⊤ stride p rates 1 :=
  h.step_fits.then_sym (h.stepped.optics_sym.mv h.stepped.dir_sym).absorb_const

lemma time_growth {u : ℋ ℝ} (hu : OpenU u) :
    Ev (StrictMonoOn (fun t => (emit (t, p.2)).1) (Set.uIcc u p.1)) :=
  increasing fun _ hs => by
    have c : Core (_, p.2) := ⟨hu.between h.u hs, h.state⟩
    evt [c.along, c.stride_positive] with a b
    exact ⟨_, hasDerivWithinAt_univ.mp a.time, b⟩

end Core

/-! ### Identification by uniqueness -/

/-- Full flight message: poses and transport. -/
structure Send (g : Field) (a b : Shot) (P : Mat 4) : Prop where
  flow : Ray.Flows g 0 a.1 b.1 a.2
  report : shoot g (a.1, b.1, a.2) = (b.2, P)

section
omit [Epoch] [Ladder] [Lab] [Ready]

namespace Send
variable {g : Field} {a b c : Shot} {P Q : Mat 4} (h : Send g a b P)
include h

lemma pose : Ray.flow g 0 a.1 b.1 a.2 = b.2 := congrArg Prod.fst h.report
lemma par : Ray.transport g 0 a.1 b.1 a.2 = P := congrArg Prod.snd h.report

lemma reverse : Send g b a P.inv where
  flow := by rw [← h.pose]; exact h.flow.symm
  report := by rw [← h.pose, ← h.par]; exact Prod.ext h.flow.flow_symm h.flow.transport_symm

lemma trans (k : Send g b c Q) : Send g a c (Q.mm P) := by
  have l := k.flow
  rw [← h.pose] at l
  refine ⟨h.flow.trans l, ?_⟩
  unfold shoot
  dsimp; rw [← h.flow.flow_trans l, ← h.flow.transport_trans l, h.pose, h.par, k.par, k.pose]

end Send

/-- Local parameterization matched to rays and parallel transport. -/
private structure IsRibbon (g : Field) (T : ℝ → ℝ) (y : ℝ → Pose) (x v : ℝ → X 4)
    (P : ℝ → Mat 4) (s : ℝ) : Prop where
  point : Ray.event (T s) (y s) = x s
  along : Ray.AlongAt g 0 T y (v s 0) Set.univ s
  vel : HasDerivAt x (v s) s
  tangent : v s = v s 0 • Ray.event 1 (Ray.rhs g 0 (T s) (y s))
  cont : ContinuousAt v s
  cov (w : X 4) : Coord.CovAt g (x s) (v s) (fun u => (P u).mv w) 0 Set.univ s

variable {g : Field} {T : ℝ → ℝ} {y : ℝ → Pose} {x v : ℝ → X 4} {P : ℝ → Mat 4} {s t : ℝ}

private lemma follow (h : ∀ u ∈ Set.uIcc s t, IsRibbon g T y x v P u)
    (m : StrictMonoOn T (Set.uIcc s t)) (e : P s = Mat.one 4) :
    Send g (T s, y s) (T t, y t) (P t) := by
  have a (u) (hu : u ∈ Set.uIcc s t) :
      Ray.Flows g 0 (T s) (T u) (y s) ∧ Ray.flow g 0 (T s) (T u) (y s) = y u := by
    apply Ray.flow_along
    intro r hr
    have b := (h r (Set.uIcc_subset_uIcc Set.left_mem_uIcc hu hr)).along
    exact ⟨_, b.good, b.time.mono (Set.subset_univ _), b.phase.mono (Set.subset_univ _)⟩
  obtain ⟨l, d⟩ := a t Set.right_mem_uIcc
  refine ⟨l, Prod.ext d (Mat.ext_mv fun w => ?_)⟩
  -- Actual cylinder-time transport, composed with the core time change:
  have p : Coord.Parallel g x v (fun u => (Ray.transport g 0 (T s) (T u) (y s)).mv w)
      (Set.uIcc s t) := by
    refine ((l.parallel w).comp (g := fun u => v u 0) m.monotoneOn.mapsTo_uIcc
      (fun u hu => (h u hu).along.time.mono (Set.subset_univ _))).congr ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      dsimp; rw [(a u hu).2]; exact (h u hu).point
    · intro u hu
      dsimp; rw [(a u hu).2]; exact (h u hu).tangent.symm
  have b : Coord.Parallel g x v (fun u => (P u).mv w) (Set.uIcc s t) :=
    fun u hu => ((h u hu).cov w).mono (Set.subset_univ _)
  refine p.unique b ?_ ?_ ?_ Set.ordConnected_uIcc Set.left_mem_uIcc ?_ Set.right_mem_uIcc
  · intro u hu
    rw [← (h u hu).point]
    exact (h u hu).along.good.metric.metricAt.lower (by decide)
  · exact fun u hu => (h u hu).vel.continuousAt.continuousWithinAt
  · exact fun u hu => (h u hu).cont.continuousWithinAt
  · rw [Ray.transport_self, e]

end

namespace Core
variable (h : Core p)
include h

lemma stride_ray : Ev (stride p = stride p 0 •
    Ray.event 1 (Ray.rhs realG 0 (emit p).1 (emit p).2)) := by
  evt [h.traj_vel, h.along] with d a
  have b := hasDerivWithinAt_univ.mp a.base
  simp only [emit_event] at b
  rw [a.good.base, smul_smul]
  exact d.unique b

private lemma isRibbon :
    Ev (IsRibbon realG (fun u => (emit (u, p.2)).1) (fun u => (emit (u, p.2)).2)
      (fun u => showAt (u, p.2)) (fun u => stride (u, p.2)) (fun u => relay (u, p.2)) p.1) := by
  evt [h.along, h.traj_vel, h.stride_ray, h.stride_symbol.uc.continuous, h.port] with a b c d e
  have g : ContinuousAt (fun t => (t, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  exact ⟨emit_event _, a, b, c, ContinuousAt.comp (f := fun t => (t, p.2)) d g, e⟩

lemma relay_in : Ev (relay (rin, p.2) = Mat.one 4) := by
  evt [h.start.optics_rank] with d
  simp [relay, step, link_in, run_in, Mat.mm_inv d]

end Core

lemma Core.flight (h : Core p) :
    Ev (Send realG (hatch .left p.2) (emit p) (relay p)) := by
  have hr : Ev (∀ s ∈ Set.uIcc rin p.1,
      IsRibbon realG (fun u => (emit (u, p.2)).1) (fun u => (emit (u, p.2)).2)
        (fun u => showAt (u, p.2)) (fun u => stride (u, p.2)) (fun u => relay (u, p.2)) s) :=
    Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun d =>
      (show Core (s, p.2) from ⟨in_time.between h.u d, h.state⟩).isRibbon
  evt [hr, h.time_growth in_time, h.relay_in] with hr g e
  exact follow hr g e

/-! ## Through the sections

`depart v` is the input pose at the design entrance cut leading to
core label v. We'll invert this for the actual input aperture.
`reach` flies from hatch outward (to cut or intermediate time),
`deliver` carries transport from start to left hatch, `viaCore`
and `viaOut` give transport from start all the way.
-/

@[expose] section
variable [Cur]

def reach (i : Side) (p : Shot) := shoot host (outQ i p.2 p.1)
def depart (v : Pose) := (reach .left (design.start, v)).1
def deliver (v : Pose) := (reach .left (design.start, v)).2.inv
def viaCore (p : Shot) := (relay p).mm (deliver p.2)
def viaOut (i : Side) (p : Shot) :=
  (reach i p).2.mm (viaCore (sideTime i, p.2))

end

variable {i : Side} {v : ℋ Pose} {t : ℋ ℝ}

lemma depart_leg (hv : v ≲ 1) :
    Ev (Send realG (design.start, depart v) (hatch .left v) (deliver v)) := by
  evt [(outer_end .left hv).agree] with h
  exact (show Send realG (hatch .left v) (design.start, depart v)
      (reach .left (design.start, v)).2 from ⟨h.1, h.2.eq_of_nhds⟩).reverse

lemma Core.trip (h : Core p) :
    Ev (Send realG (design.start, depart p.2) (emit p) (viaCore p)) := by
  evt [depart_leg h.state, h.flight] with a b
  exact a.trans b

lemma Core.itinerary (h : Core p) :
    Ev (∀ᶠ x in 𝓝 p, Send realG (design.start, depart x.2) (emit x) (viaCore x)) :=
  h.nhds fun _ c => c.trip

lemma Outer.itinerary (h : Outer i v t) :
    Ev (∀ᶠ p : Shot in 𝓝 (t, v), Send realG (design.start, depart p.2)
      (p.1, (reach i p).1) (viaOut i p)) := by
  evt [h.core.itinerary, h.core.emit_uc.continuous, h.agree] with a b e
  have c : ContinuousAt (fun p : Shot => (sideTime i, p.2)) (t, v) :=
    continuousAt_const.prodMk continuousAt_snd
  have d : ContinuousAt (fun p : Shot => hatch i p.2) (t, v) :=
    ContinuousAt.comp (f := fun p : Shot => (sideTime i, p.2)) b c
  have g : Tendsto (fun p : Shot => outQ i p.2 p.1) (𝓝 (t, v)) (𝓝 (outQ i v t)) :=
    d.fst.prodMk (continuousAt_fst.prodMk d.snd)
  filter_upwards [c.eventually a, g.eventually e.1.eventually, g.eventually e.2] with p l f q
  have u : Send realG (hatch i p.2) (p.1, (reach i p).1) (reach i p).2 := ⟨f, q⟩
  exact l.trans u

lemma Outer.trip (h : Outer i v t) :
    Ev (Send realG (design.start, depart v) (t, (reach i (t, v)).1) (viaOut i (t, v))) :=
  h.itinerary.mono fun a => a.self_of_nhds

/-! ### Comparing flight outputs and entrance precision -/

lemma stamp_end (i : Side) : Ev (stamp i (endTime i) = endTime i) := by
  evt [leg_ok] with l
  cases i <;> simp [stamp, endTime, l.lt₁.le, l.lt₂.le]

lemma ref_left :
    Ev (refQ .left design.start = (design.t, design.start, design.before model)) := by
  evt [leg_ok] with l
  simp [refQ, stamp, fraction, l.lt₁.le, l.live.sweep_zero]

lemma reach_left (hv : v ≲ 1) :
    K.g.Mates shutter (reach .left (design.start, v))
      (shoot model (design.t, design.start, design.before model)) := by
  evrw [← ref_left]
  exact (outer_end .left hv).shot

lemma depart_match (hv : v ≲ 1) :
    K.g.Mates shutter (depart v) design.z :=
  (reach_left hv).fst.congr (Ev.all rfl)
    (leg_ok.mono fun l => l.incoming.flow_symm)

lemma deliver_match (hv : v ≲ 1) :
    K.g.Mates shutter (deliver v) (Ray.transport model 0 design.start design.t design.z) := by
  have q : ((design.start, (hatch .left v).1, depart v) -
      (design.start, design.t, design.z)) ≲ shutter := by
    exact .prodMk (.self_pair _) ((side_core .left hv).emit_time.prodMk (depart_match hv).diff)
  refine (match_shot first_short q).snd.congr ?_ (Ev.all rfl)
  evt [(outer_end .left hv).flows] with f
  exact f.transport_symm

lemma Core.par_match (h : Core p) :
    K.g.Mates shutter (viaCore p)
      ((design.twist (V p.1)).mm (Ray.transport model 0 design.start design.t design.z)) :=
  h.relay_twist.mm (deliver_match h.state)

lemma Core.par_bend (h : Core p) :
    K.g.Mates shutter (viaCore p) (design.transport model design.t (V p.1)) := by
  simp only [Leg.transport, Ray.transport_self, Mat.one_mm]
  exact h.par_match

lemma Outer.par_match (h : Outer i v t) :
    K.g.Mates shutter (viaOut i (t, v)) (design.transport model (stamp i t) (fraction i)) := by
  have a := h.core.par_match
  dsimp only at a
  evrw [side_frac i] at a
  exact h.shot.snd.mm a

/-- High entrance precision for core label zero; crucial for comparison in aperture units. -/
lemma depart_center : depart 0 - design.z ≲ L * shutter := by
  have q : (outQ .left 0 design.start -
      (design.t, design.start, approach)) ≲ L*shutter := by
    have d : hatch .left 0 - (design.t, approach) ≲ L*shutter := by
      simp_rw [hatch, sideTime, emit_in]; exact display_origin
    have b := d.fst.prodMk ((Dom.self_pair design.start).prodMk d.snd)
    exact b
  have d : Short (design.t, design.start, approach) := ⟨span_in.switch, approach_sound⟩
  have a := host_clear.vary d (by pay []) q
  have f := host_clear.flows design.start design.t pose0_sound
  exact (a.fst.congr (Ev.all rfl) (f.mono fun g => g.flow_symm)).diff

lemma OpenU.fills {a b : ℋ ℝ} (ha : OpenU a) (hb : OpenU b) (hv : v ≲ 1)
    (hab : Ev (a ≤ b)) (ht : Ev (t ∈ Set.Icc (emit (a, v)).1 (emit (b, v)).1)) :
    ∃ u : ℋ ℝ, Ev (u ∈ Set.Icc a b ∧ (emit (u, v)).1 = t) := by
  have c : Ev (ContinuousOn (fun s => (emit (s, v)).1) (Set.Icc a b)) :=
    Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      (show Core (s, v) from ⟨ha.between hb
        (hs.mono fun d => Set.Icc_subset_uIcc d), hv⟩).along.mono
          fun d => (hasDerivWithinAt_univ.mp d.time).continuousAt.continuousWithinAt
  exact Ev.exists_iff.mp (by evt [hab, c, ht]; exact intermediate_value_Icc hab c ht)

/-- All times split into the core or an outer flight. -/
lemma split_path (hv : v ≲ 1) (ht : Ev (t ∈ Set.Icc design.start design.stop)) :
    (∃ u : ℋ ℝ, Ev (u ∈ Set.Icc rin rout ∧ (emit (u, v)).1 = t)) ∨ ∃ i, Outer i v t := by
  by_cases a : Ev (t ≤ (hatch .left v).1)
  · exact .inr ⟨.left, hv, by evt [a, ht]; exact Set.mem_uIcc.mpr (.inr ⟨ht.1, a⟩)⟩
  by_cases b : Ev ((hatch .right v).1 ≤ t)
  · exact .inr ⟨.right, hv, by evt [b, ht]; exact Set.mem_uIcc.mpr (.inl ⟨b, ht.2⟩)⟩
  refine .inl (in_time.fills out_time hv (by unfold rin rout; evt []; price [shutter_pos]) ?_)
  evt [Ev.not_iff.mpr a, Ev.not_iff.mpr b] with a b
  exact ⟨le_of_not_ge a, le_of_not_ge b⟩

/-! ## Jacobi coordinates

To compare aperture maps we'll compare ray variations. Through the core
(at any u), we'd like to compare in frame coordinates: vessel vs. ideal frame.
-/

/-- A frame with good rank for Jacobi coordinates (including forward-axis minor). -/
structure Solid (B : ℋ (Mat 4)) : Prop where
  bd : B ≲ 1
  det : K.Lo 0 B.det
  first : K.Lo 0 (B.tp 0 0)

variable {A B : ℋ (Mat 4)}

section
omit [Epoch] [Ladder] [Lab] [Ready]

lemma inv_bd {n} {B : ℋ (Mat n)} (b : B ≲ 1) (d : K.Lo 0 B.det) :
    B.inv ≲ 1 :=
  Scale.Bd.zero_iff.mp ((Scale.Bd.zero_iff.mpr b).mat_inv₀ d)

lemma Solid.ne (h : Solid B) : Ev (B.det ≠ 0) := h.det.ne_zero

lemma Solid.inv (h : Solid B) : B.inv ≲ 1 := inv_bd h.bd h.det

lemma Solid.jdet (h : Solid B) : K.Lo 0 (Ray.jbase B).det := by
  evrw [h.ne.mono Ray.jbase_det]
  change K.Lo 0 (B.tp 0 0 / B.det)
  dominance only [h.bd.det, h.first, h.det]

lemma Solid.jne (h : Solid B) : Ev ((Ray.jbase B).det ≠ 0) := h.jdet.ne_zero

lemma Solid.jbase (h : Solid B) : Ray.jbase B ≲ 1 :=
  .tuple fun i => .tuple fun j => (h.inv.coord i.succ).coord j.succ

lemma Solid.jinv (h : Solid B) : (Ray.jbase B).inv ≲ 1 :=
  inv_bd h.jbase h.jdet

variable {s : ℋ ℝ} (ds : ¬ K.Lo 0 s)
include ds

lemma Solid.close (h : Solid B) (m : K.g.Mates s A B) : Solid A where
  bd := m.left
  det := by dominance only [ds, m.left.det_sub m.right m.diff, h.det]
  first := by dominance only [ds, (m.tp.coord 0 |>.coord 0).diff, h.first]

lemma Solid.jbase_match (h : Solid B) (m : K.g.Mates s A B) :
    K.g.Mates s (Ray.jbase A) (Ray.jbase B) := by
  have a := h.close ds m
  have b := m.mat_inv (a.ne.and h.ne) a.inv h.inv
  exact .tuple fun i => .tuple fun j => (b.coord i.succ).coord j.succ

lemma Solid.jinv_match (h : Solid B) (m : K.g.Mates s A B) :
    K.g.Mates s (Ray.jbase A).inv (Ray.jbase B).inv :=
  (h.jbase_match ds m).mat_inv ((h.close ds m).jne.and h.jne) (h.close ds m).jinv h.jinv

end

lemma Arc.solid {θ : ℋ ℝ} (h : Arc θ) : Solid (design.frame θ) where
  bd := .of_ordinary h.frame
  det := Scale.Bd.det_lo (by dominance only [h.inverse]) (frame_rank θ)
  first := by dominance only [h.speed]

@[expose] section
variable [Cur]
omit [Ladder] [Ready]

/-- The frame used at any core time, in particular either boundary.
First column emitted physical velocity, last three columns
the Fermi directions with our fixed normalizations. -/
def vessel (p : Shot) : Mat 4 := Mat.tp fun j =>
  if j = 0 then (optics (step p)).mv (vel (step p))
  else ((optics (step p)).mm expand).tp j

lemma vessel0 (p : Shot) :
    (vessel p).tp 0 = (optics (step p)).mv (vel (step p)) := rfl

lemma vessel_tail (p : Shot) (j : Fin 3) :
    (vessel p).tp j.succ = unitD j • (optics (step p)).tp j.succ := by
  rw [vessel, Mat.tp_tp, ite_eq_right (Fin.succ_ne_zero _), expand, mm_zoom]
  fin_cases j <;> rfl

lemma vessel_posvec (p : Shot) (y : X 3) :
    (vessel p).mv (X.cons 0 y) = (optics (step p)).mv (pixel y) := by
  funext k
  simp only [Mat.mv, Fin.sum_univ_succ (n := 3), X.cons_zero, mul_zero, X.cons_succ, zero_add,
    pixel]
  apply Finset.sum_congr rfl; intro j _
  change (vessel p).tp j.succ k * _ = _
  rw [vessel_tail, Pi.smul_apply, smul_eq_mul, Mat.tp_apply]; ring

lemma vessel_pair (p : Shot) (y : X 4) (j : Fin 3) :
    (vessel p).tp.mv y j.succ = unitD j * (optics (step p)).tp.mv y j.succ := by
  simp only [Mat.mv, vessel_tail, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end

namespace Core
variable (h : Core p)
include h

lemma vessel_match :
    K.g.Mates shutter (vessel p) (design.frame (V p.1)) := by
  have a : K.g.Mates shutter (vessel p).tp (design.frame (V p.1)).tp := by
    apply Mates.tuple; intro j
    simp only [vessel, Mat.tp_tp]
    split
    · rename_i e; subst j
      exact h.stepped.tangent
    · exact h.stepped.frame.tp.coord _
  simpa using a.tp

lemma vessel_solid : Solid (vessel p) := (V_arc p.1).solid.close shutter_small h.vessel_match

end Core

section
omit [Epoch] [Ladder] [Lab] [Ready]
variable {g : Field} {z : Pose} {t : ℝ}

lemma phys_good (d : ℝ) (h : Ray.Good g 0 t z) :
    Ray.Good (Transmit.physical g d) 0 t z := by
  refine (Ray.good_conf (a := fun x => Real.exp (2*(d-x 0))) (by est)
    (Real.exp_pos _)).mpr ?_
  rwa [mul_zero]

lemma phys_momentum (d : ℝ) :
    Ray.momentum (Transmit.physical g d) 0 t z = Ray.momentum g 0 t z := by
  unfold Ray.momentum Transmit.physical
  rw [Ray.cov_conf _ _ (Real.exp_pos _)]
  simp

lemma phys_rhs (d : ℝ) :
    Ray.rhs (Transmit.physical g d) 0 t z = Ray.rhs g 0 t z := by
  have a : ∀ᶠ x in 𝓝 (Ray.event t z), 0 < Real.exp (2*(d-x 0)) :=
    Eventually.of_forall (fun _ => Real.exp_pos _)
  simpa only [mul_zero] using! (Ray.rhs_conf (G := g) (μ := 0) (t := t) (z := z)
    (a := fun x => Real.exp (2*(d-x 0))) a)

end

namespace Core
variable (h : Core p)
include h

lemma good_phys : Ev (Ray.Good physical 0 (emit p).1 (emit p).2) :=
  h.stepped.display_good.mono fun g => phys_good _ g

lemma mom_phys : Ev (Ray.momentum physical 0 (emit p).1 (emit p).2 = baton (step p)) :=
  h.emit_momentum.mono fun e => (phys_momentum _).trans e

lemma vessel_first :
    Ev ((vessel p).tp 0 = Ray.velocity physical 0 (emit p).1 (emit p).2) := by
  evt [h.good_phys, h.mom_phys, h.stepped.baton_eq] with g m b
  apply Mat.mv_injective g.metric.metricAt.det
  rw [g.mv_velocity, m, emit_event, b, vessel0]
  rfl

end Core

/-! ### Reading the crossing differential

In corrected Fermi coordinates the **u-section** variations are simple
(`restore_diff`), and Christoffels on two section inputs are even small.
These give Jacobi coordinates for variations of pose on a fixed
**cylinder-time** section: we use physical-metric covariant momentum
variation, which transports cleanly between charts (`variation_pull`),
and the resection formula `Ray.Good.jcoord_eq`.
-/

section

variable {g : Field}
omit [Epoch] [Ladder] [Lab] [Ready]

/-- Variation through an arbitrary chart, at a world ray section.

For a path of shots y, suppose events are the chart images of q and momenta
are k in chart coordinates. Then k differentiates to chart pullback of
covariant momentum variation, plus the chart Christoffel correction. -/
private lemma variation_pull
    {φ : X 4 → X 4} {q k : ℝ → X 4} {y : ℝ → Shot}
    {v : X 4} {z : Shot}
    (hf : CAt 2 φ (q 0)) (hd : (jac φ (q 0)).det ≠ 0)
    (hy : Ray.Good g 0 (y 0).1 (y 0).2)
    (dv : HasDerivAt q v 0) (dz : HasDerivAt y z 0)
    (ex : ∀ t, Ray.event (y t).1 (y t).2 = φ (q t))
    (ep : ∀ᶠ t in 𝓝 0,
      Ray.momentum g 0 (y t).1 (y t).2 = (jac φ (q t)).inv.tp.mv (k t)) :
    Ray.event z.1 z.2 = (jac φ (q 0)).mv v ∧
    HasDerivAt k
      ((jac φ (q 0)).tp.mv (Ray.dMomentum g 0 (y 0).1 (y 0).2 z.1 z.2) +
        (conn (pullMetric φ g) (q 0) v).tp.mv (k 0)) 0 := by
  have d : HasDerivAt (fun t => Ray.event (y t).1 (y t).2) (Ray.event z.1 z.2) 0 :=
    dz.fst_val.xcons dz.snd_val.fst_val
  have a : Ray.event z.1 z.2 = (jac φ (q 0)).mv v := by
    simp_rw [ex] at d
    rw [jac_mv]
    exact d.unique ((hf.diff (by decide)).hasFDerivAt.comp_hasDerivAt _ dv)
  refine ⟨a, ?_⟩
  have m := hy.metric.metricAt.lower (by decide : (1:ℕ∞) ≤ 2)
  rw [ex] at m
  rw [← hasDerivWithinAt_univ]
  apply (Coord.coAt_pull hf hd m dv.hasDerivWithinAt).mpr
  dsimp only [Coord.CoAt]
  rw [hasDerivWithinAt_univ, ← a, ← ex, ← Mat.mm_mv, ← Mat.tp_mm,
    Mat.mm_inv hd, Mat.tp_one, Mat.one_mv, ← ep.self_of_nhds, Ray.dMomentum, sub_add_cancel]
  have l := (hy.reg_momentum.diff (by decide)).hasFDerivAt.comp_hasDerivAt _ dz
  exact l.congr_of_eventuallyEq (ep.mono fun _ h => h.symm)

end

@[expose] section

/-- Adjust a shot variation z at x to the fixed cylinder time. -/
def resect (g : Field) (x z : Shot) :=
  z.2 - z.1 • Ray.rhs g 0 x.1 x.2

variable [Cur]

/-- Slice derivative: vary the core label at fixed u. -/
def tangentShot (p : Shot) (v : Pose) :=
  fderiv ℝ (fun y => emit (p.1, y)) p.2 (L⁻¹ • v)

/-- Differential of the ray crossing with the section motion removed.
Input scaled so that the output is O(1) at both boundaries. -/
def crossing (p : Shot) (v : Pose) :=
  resect realG (emit p) (tangentShot p v)

/-- Derivative in normalized variables (so on input v, not L⁻¹ v). -/
def changeCoords (p : Shot) (v : Pose) :=
  fderiv ℝ (fun y => coords (step (p.1, y))) p.2 v

end

private lemma restore_diff [Cur] {u : ℝ} {r : ℝ → Pose} {c : Pose}
    (h : HasDerivAt (fun t => coords (u, r t)) (L⁻¹ • c) 0) :
    HasDerivAt (fun t => loc (u, r t)) (pixel c.1) 0 ∧
    ∀ j : Fin 3, HasDerivAt (fun t => momentum (u, r t) j.succ) ((unitD j)⁻¹ * c.2 j) 0 := by
  constructor
  · refine hasDerivAt_pi.mpr fun j => ?_
    cases j using Fin.cases
    · simp only [loc0]
      exact hasDerivAt_const 0 u
    rename_i j
    simp only [locN, pixel, X.cons_succ]
    have d := hasDerivAt_pi.mp h.fst_val j
    refine ((d.const_mul (unitD j)).const_mul L).congr_deriv ?_
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm L, mul_inv_cancel_left₀ L_pos.ne']
  · intro j
    have d := hasDerivAt_pi.mp h.snd_val j
    simp only [momentum_space]
    refine (((d.const_mul (unitD j)⁻¹).const_mul L).const_add _).congr_deriv ?_
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm L, mul_inv_cancel_left₀ L_pos.ne']

namespace Core
variable (h : Core p)
include h

/-- Variation of event and (corrected) momentum, read via corrected Fermi coordinates. -/
private lemma variation (v : ℋ Pose) :
    Ev (let J := optics (step p)
        let z := tangentShot p v
        let c := changeCoords p v
        Ray.event z.1 z.2 = J.mv (pixel c.1) ∧
        ∀ j : Fin 3,
          unitD j *
            (J.tp.mv (Ray.dMomentum physical 0 (emit p).1 (emit p).2 z.1 z.2) +
              (conn still (loc (step p)) (pixel c.1)).tp.mv (momentum (step p))) j.succ =
          c.2 j) := by
  have s := h.stepped
  have e := h.nhds (P := fun t =>
    Ray.momentum physical 0 (emit t).1 (emit t).2 = baton (step t))
    (fun _ c => c.mom_phys)
  evt [s.disk.window_reg 2 le_top, s.optics_rank, s.disk.window_pull, h.good_phys,
    (h.step_fits.then_sym s.coords_sym).uc.diff le_top, h.emit_uc.diff le_top, e, unit_ne]
    with a b m g d l e n
  dsimp only
  rw [← conn_congr m.eq_of_nhds m.fderiv_eq]
  -- Take a path of core labels r.
  generalize p = p' at a b g d l e ⊢
  obtain ⟨u, y⟩ := p'
  obtain ⟨r, r0, dr⟩ : ∃ r : ℝ → Pose, r 0 = y ∧ HasDerivAt r (L⁻¹ • v) 0 :=
    ⟨_, by simp, hasDerivAt_affine y (L⁻¹ • v) 0⟩
  subst y
  have i : DifferentiableAt ℝ (Prod.mk u) (r 0) := by fun_prop
  have dp : HasDerivAt (fun t => coords (step (u, r t)))
      (L⁻¹ • changeCoords (u, r 0) v) 0 := by
    rw [changeCoords, ← map_smul]
    exact (d.comp _ i).hasFDerivAt.comp_hasDerivAt _ dr
  have dz : HasDerivAt (fun t => emit (u, r t)) (tangentShot (u, r 0) v) 0 :=
    (l.comp _ i).hasFDerivAt.comp_hasDerivAt _ dr
  -- Read momentum derivative (spatial components) two ways.
  obtain ⟨dq, dk⟩ := restore_diff (r := fun t => run (u, r t)) dp
  have vr := variation_pull (φ := window) (g := physical)
    (q := fun t => loc (step (u, r t))) (k := fun t => momentum (step (u, r t))) a b g dq dz
    (fun _ => emit_event _) (dr.continuousAt.eventually (i.continuousAt.eventually e))
  refine ⟨vr.1, fun j => ?_⟩
  have z := (hasDerivAt_pi.mp vr.2 j.succ).unique (dk j)
  exact (congrArg ((unitD j) * ·) z).trans (mul_inv_cancel_left₀ (n j) _)

/-- Jacobi coordinates of the pose response (in aperture units) to
varying the core label. Essentially the normalized state derivative. -/
lemma crossing_eq (v : ℋ Pose) :
    Ev (Ray.jcoord physical 0 (emit p).1 (emit p).2 (vessel p) (crossing p v) =
      ((changeCoords p v).1,
       fun j => (changeCoords p v).2 j - unitD j *
         (conn still (loc (step p)) (pixel (changeCoords p v).1)).tp.mv (momentum (step p)) j.succ)) := by
  evt [h.good_phys, h.vessel_first, h.vessel_solid.ne, h.variation v] with g k d l
  have bg : Ray.Good physical (fun _ => 0) (emit p).1 (emit p).2 := g
  have bk : (vessel p).tp 0 =
      (1 : ℝ) • Ray.velocity physical (fun _ => 0) (emit p).1 (emit p).2 := by
    rw [one_smul]; exact k
  unfold crossing resect
  rw [← phys_rhs design.t]
  have e := bg.jcoord_eq d bk (tangentShot p v).1 (tangentShot p v).2
  apply e.trans
  apply Prod.ext
  · dsimp only
    rw [l.1, ← vessel_posvec, Mat.inv_mv_mv d, X.tail_cons]
  · dsimp only
    change X.tail ((vessel p).tp.mv (Ray.dMomentum physical 0 _ _ _ _)) = _
    funext j
    rw [X.tail, vessel_pair, eq_sub_iff_add_eq, ← mul_add]
    exact l.2 j

lemma crossing_est {v : ℋ Pose} (hv : changeCoords p v ≲ 1) :
    K.g.Mates shutter
      (Ray.jcoord physical 0 (emit p).1 (emit p).2 (vessel p) (crossing p v))
      (changeCoords p v) := by
  have t := h.stepped
  have d : pixel (changeCoords p v).1 ≲ 1 := pixel_bd hv.fst
  refine .of_right hv ?_ (by pay [])
  evrw [h.crossing_eq v]
  apply Dom.prodMk
  · exact .self_pair _
  dsimp only
  apply Dom.tuple; intro j
  simp only [Pi.sub_apply, sub_sub_cancel_left]
  have c (k) : conn still (loc (step p)) (pixel (changeCoords p v).1) k j.succ ≲ shutter := by
    apply Dom.sum; intro a _
    by_cases ha : a = 0
    · simp only [ha, pixel, X.cons_zero, mul_zero]
      dominance
    have g : christ still (loc (step p)) k a j.succ ≲ shutter := by
      simp_rw [raise_lc]
      apply Dom.sum; intro b _
      pay! [(t.disk.still_inv_val.coord k).coord b,
        t.disk.still_lc_space b a j.succ ha j.succ_ne_zero]
    pay! [g, d.coord a]
  have a : ((conn still (loc (step p)) (pixel (changeCoords p v).1)).tp.mv
      (momentum (step p)) j.succ) ≲ shutter := by
    apply Dom.sum; intro k _
    exact ((c k).mul (t.momentum_sym.val.coord k)).trans (by dominance only)
  pay! [a, unit_size j]

end Core
end Lab
end

/-! ## Aperture-scale calculus -/

section
open Ep Gauge Filter Topology
variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma renew_small [Fintype ι] {f : ℋ (E → F)} {x : ℋ E} {s : ℋ ℝ} (hx : x ≲ 1)
    (hf : ∀ y : ℋ E, y ≲ 1 → K.g.Sym ⊤ f y (fun _ => 1) 1)
    (hb : ∀ y : ℋ E, y ≲ 1 → f y ≲ s)
    (c : ℝ) (hr : (1 : ℋ ℝ) ≲ s * K.val ^ c) :
    K.g.Sym ⊤ f x (fun _ => 1) s := by
  have bd (y : ℋ E) (h : K.g.Box (fun _ => 1) (y-x) 1) : y ≲ 1 := by
    dominance only [(Box.iso (by simp)).mp h, hx]
  exact renew_box (by simp) ⟨c, fun y h => (hf y (bd y h)).mono hr⟩ fun y h => hb y (bd y h)

/-- Controlled on all aperture-sized states (in normalized coordinates). -/
structure Gentle (f : ℋ (E → F)) : Prop where
  sym {x : ℋ E} : x ≲ 1 → K.g.Sym ⊤ f x (fun _ => 1) 1

/-- Aperture map match up to shutter error; entails derivative match. -/
structure Sketch [Epoch] (f g : ℋ (E → F)) : Prop where
  left : Gentle f
  right : Gentle g
  err {x : ℋ E} : x ≲ 1 → f x - g x ≲ shutter

variable {f g : ℋ (E → F)} {x y : ℋ E}

namespace Gentle
variable (h : Gentle f)
include h

lemma val (hx : x ≲ 1) : f x ≲ 1 := (h.sym hx).val
lemma diff (hx : x ≲ 1) : Ev (DifferentiableAt ℝ f x) := (h.sym hx).uc.diff le_top
lemma D [Fintype ι] : Gentle (fderiv ℝ f) := ⟨fun hx => (h.sym hx).D_one _⟩

lemma mates [Fintype ι] {s : ℋ ℝ} (m : K.g.Mates s x y) : K.g.Mates s (f x) (f y) :=
  (mates_one (by dominance : x-y ≲ ‖x-y‖)
    (fun _ dz => h.sym (by dominance only [m.left, m.right, dz]))).mono (by dominance only [m.diff])

lemma sketch [Epoch] : Sketch f f := ⟨h, h, fun _ => .self_pair _⟩

lemma thenDo [Axes F κ] [Fintype κ] {p : ℋ (F → G)} (hp : Gentle p) :
    Gentle (p ∘ f) :=
  ⟨fun hx => (h.sym hx).drift.fits_one.then_sym (hp.sym (h.val hx))⟩

omit h in
lemma linear {A : ℋ (E →L[ℝ] F)} (a : A ≲ 1) : Gentle (⇑A) :=
  ⟨fun hx => ((Sym.const a).eval (Transmit.sym_id hx)).absorb_const⟩

end Gentle

namespace Sketch
variable [Epoch] (h : Sketch f g)
include h

lemma sym [Fintype ι] (hx : x ≲ 1) :
    K.g.Sym ⊤ (fun y => f y - g y) x (fun _ => 1) shutter :=
  renew_small hx (fun _ d => (h.left.sym d).sub (h.right.sym d))
    (fun _ d => h.err d) (a*dr) (by dominance only)

lemma mates (hx : x ≲ 1) : K.g.Mates shutter (f x) (g x) :=
  ⟨h.left.val hx, h.right.val hx, h.err hx⟩

lemma map [Fintype ι] (m : K.g.Mates shutter x y) : K.g.Mates shutter (f x) (g y) :=
  (h.mates m.left).trans (h.right.mates m)

lemma thenDo [Axes F κ] [Fintype κ] {p q : ℋ (F → G)} (hp : Sketch p q) :
    Sketch (p ∘ f) (q ∘ g) :=
  ⟨h.left.thenDo hp.left, h.right.thenDo hp.right, fun d => (hp.map (h.mates d)).diff⟩

lemma D [Fintype ι] : Sketch (fderiv ℝ f) (fderiv ℝ g) := by
  refine ⟨h.left.D, h.right.D, fun {x} d => ((h.sym d).D_one ⊤).val.congr ?_⟩
  evt [h.left.diff d, h.right.diff d] with a b
  exact fderiv_fun_sub a b

end Sketch

end

namespace Lab
open Ep Gauge Filter Topology Ribbon
variable [Epoch] [Ladder] [Lab] [Ready]
variable {θ u : ℋ ℝ} {p : ℋ Shot} {v w : ℋ Pose}

/-! ### Restoring the kick -/

lemma Arc.jump (h : Arc θ) : Gentle (design.impulse txJ θ) := by
  refine ⟨fun {x} d => ?_⟩
  have s := Transmit.sym_id d
  have dθ : θ ≲ 1 := h.bd.of_ordinary
  exact s.fst.prodMk (s.snd.add ((Sym.const dθ).smul
    (s.fst.drift.fits_one.then_sym (hit_sym d.fst))).absorb_const)

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma fix_time (u : ℋ ℝ) (v : ℋ Pose) (T : ℋ ℝ) :
    K.g.Fits ⊤ (Prod.mk u) v (fun _ => 1) (Shot.rates T 1) :=
  (Fits.const u).prodMk Fits.id

lemma OpenU.propagate (h : OpenU u) : Sketch (fun v => run (u, v)) id := by
  refine ⟨⟨fun {x} d => (fix_time u x fire).then_sym
    (Core.run_sym ⟨h, d⟩)⟩, ⟨fun d => Transmit.sym_id d⟩, ?_⟩
  intro x d
  exact (Core.run_gap (p := (u, x)) ⟨h, d⟩).val

lemma OpenU.step (h : OpenU u) : Sketch
    (fun v => coords (step (u, v))) (design.impulse txJ (V u)) :=
  h.propagate.thenDo (V_arc u).jump.sketch

/-- Thus crossing in physical Jacobi coordinates ≈ derivative of ideal impulse. -/
lemma Core.crossing_match (h : Core p) (d : w ≲ 1) :
    K.g.Mates shutter
      (Ray.jcoord physical 0 (emit p).1 (emit p).2 (vessel p) (crossing p w))
      (fderiv ℝ (design.impulse txJ (V p.1)) p.2 w) := by
  have m := (h.u.step.D.mates h.state).apply (.refl d)
  exact (h.crossing_est m.left).trans m

/-! ## Converting back from physical Jacobi coordinates

Need the physical Christoffel correction when converting full variations.
So use full comparison at boundaries (where the real and host metrics
agree); in the core, position comparison only.
-/

section
open scoped PD

private def dbar (g : Field) (x : X 4) (i : Fin 4) : Mat 4 :=
  pd i g x - (2 * axis (X 4) i 0) • g x

omit [Epoch] [Ladder] [Lab] [Ready] in
private lemma cbar {g : Field} {x : X 4} (h : CAt 1 g x) (t : ℝ) :
    christ (Transmit.physical g t) x = fun k i j => ∑ l, (g x).inv k l *
      (dbar g x i j l + dbar g x j i l - dbar g x l i j) / 2 := by
  have d (j) : pd j (Transmit.physical g t) x =
      Real.exp (2*(t-x 0)) • dbar g x j := by
    unfold Transmit.physical dbar
    pdiff
    module
  funext k i j
  unfold christ
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [d, d, d, Transmit.physical, Mat.inv_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

structure LowAir (g : ℋ Field) (t : ℋ ℝ) (z : ℋ Pose) : Prop where
  sound : SoundPose z
  smooth : Ev (CAt 1 g (Ray.event t z))
  adm : K.g.Adm (g (Ray.event t z))

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma lowAir {g : ℋ Field} {t : ℋ ℝ} {z : ℋ Pose} (a : ClearAir g) (b : SoundPose z) : LowAir g t z :=
  ⟨b, (a.low _).uc.ev_one (by decide), a.admK _⟩

omit [Ladder] [Ready] in
lemma phys_match {g g' : ℋ Field} {t s : ℋ ℝ} {z y : ℋ Pose} (a : LowAir g t z) (b : LowAir g' s y)
    (mz : K.g.Mates shutter z y)
    (mg : K.g.Mates shutter (g (Ray.event t z)) (g' (Ray.event s y)))
    (md : K.g.Mates shutter (fderiv ℝ g (Ray.event t z)) (fderiv ℝ g' (Ray.event s y))) :
    K.g.Mates shutter (Ray.Γdot (Transmit.physical g design.t) 0 t z)
      (Ray.Γdot (Transmit.physical g' design.t) 0 s y) := by
  have mi := mg.inv_adm a.adm b.adm
  unfold Ray.Γdot
  simp_rw [phys_momentum, Ray.momentum, Pi.zero_apply]
  have p := mg.cov a.adm b.adm mz.snd (.of_ordinary a.sound.lo) (.of_ordinary b.sound.lo)
  evrw [a.smooth.mono (fun h => cbar h design.t), b.smooth.mono (fun h => cbar h design.t)]
  unfold dbar pd
  simp only [div_eq_mul_inv]
  est

end

/-! ### Ideal comparison maps

Ideal stages parameterized by turn fraction θ and output time s.
`forwards` takes input variations to incoming Jacobi coordinates.
Then impulse, `outFrame` (back to pose variations; together these
two make `atArc`), then `propagate` (linearized flow). These three
make the ideal `landing` map; the goal to match, starting with
the core label as argument.
-/

open Transmit (fly)

@[expose] section
variable [Cur]

def poseArc (θ : ℝ) := design.sweep model θ
def heavy := Transmit.physical model design.t
def inFrame (θ : ℝ) := Transmit.toJac heavy design.t (poseArc θ) (design.frame θ)
def outFrame (θ : ℝ) := Transmit.fromJac heavy design.t (poseArc θ) (design.frame θ)

def atArc (θ : ℝ) := outFrame θ ∘ design.impulse txJ θ
def propagate (θ s : ℝ) := fly model design.t s (poseArc θ)
def landing (θ s : ℝ) := propagate θ s ∘ atArc θ

def forwards := (inFrame 0).comp (fly model design.start design.t design.z)
def backwards := (propagate 0 design.start).comp (outFrame 0)

end

namespace Arc
variable (h : Arc θ)
include h

lemma gamma_bd : Ray.Γdot heavy 0 design.t (poseArc θ) ≲ 1 :=
  (phys_match (t := design.t) (s := design.t)
    (lowAir model_clear h.sound) (lowAir model_clear h.sound)
    (.refl (.of_ordinary h.sound.bd))
    (.refl (.of_ordinary (model_clear.low _).val))
    (.refl (.of_ordinary ((model_clear.low _).D_one 1).val))).left

lemma in_bd : inFrame θ ≲ 1 := by
  apply Dom.of_clm; intro v d
  unfold inFrame Transmit.toJac
  simp_rw [Transmit.liftIn_apply]
  est [h.solid.jbase, h.solid.jinv, h.gamma_bd]
  dominance only

lemma out_bd : outFrame θ ≲ 1 := by
  apply Dom.of_clm; intro v d
  unfold outFrame Transmit.fromJac
  simp_rw [Transmit.liftOut_apply]
  est [h.solid.jbase, h.solid.jinv, h.gamma_bd]
  dominance only

lemma gentle : Gentle (atArc θ) := h.jump.thenDo (.linear h.out_bd)

lemma D (d : v ≲ 1) (w : ℋ Pose) :
    Ev (fderiv ℝ (atArc θ) v w = outFrame θ (fderiv ℝ (design.impulse txJ θ) v w)) := by
  evt [h.jump.diff d] with hv
  rw [atArc, fderiv_comp v (by fun_prop) hv]
  simp

end Arc

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma fly_eq {g : ℋ Field} {q : ℋ Query} (a : ClearAir g) (h : Short q) (w : ℋ Pose) :
    Ev (fly g q.1 q.2.1 q.2.2 w = (fderiv ℝ (shoot g) q (0, 0, w)).1) := by
  evt [(a.sym h).uc.diff (by decide), a.flows q.1 q.2.1 h.sound] with d b
  have eq := b.fderiv_all 0 0 w
  change fderiv ℝ (fun y => (shoot g y).1) q _ = _ at eq
  rw [d.hasFDerivAt.fst.fderiv] at eq
  simpa [Transmit.fly] using eq.symm

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma fly_bd {g : ℋ Field} {q : ℋ Query} (a : ClearAir g) (h : Short q) :
    fly g q.1 q.2.1 q.2.2 ≲ 1 := by
  apply Dom.of_clm; intro w d
  evrw [fly_eq a h w]
  est [((a.sym h).D_one 0).val]
  dominance only

lemma forwards_bd : forwards ≲ 1 :=
  (arc0.in_bd.clm_comp (fly_bd model_clear first_short)).trans (by dominance)

lemma aperture_eq (θ s : ℋ ℝ) : Ev (design.ap model txJ s θ =
    landing θ s ∘ forwards) := by
  evt [leg_ok] with l
  funext v
  unfold Leg.ap Leg.apBend forwards landing atArc outFrame inFrame poseArc
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, Transmit.fromJac_apply,
    Transmit.toJac_apply, l.live.sweep_zero, Leg.frame_zero]
  rfl

omit [Ladder] [Ready] in
lemma propagate_self [Cur] (θ : ℝ) :
    landing θ design.t = atArc θ := by
  unfold landing propagate Transmit.fly
  rw [show Ray.flow model 0 design.t design.t = id from funext fun _ => Ray.flow_self]
  funext v; simp

omit [Ladder] [Ready] in
lemma landing_left [Cur] : landing 0 design.start = ⇑backwards := by
  funext v
  simp [landing, atArc, Leg.impulse, backwards]

lemma directions : Ev (Function.LeftInverse backwards forwards ∧
    Function.LeftInverse forwards backwards) := by
  obtain ⟨c, d⟩ := model_clear.regular
  evt [leg_ok, d, aperture_eq 0 design.start] with l h e
  rw [landing_left, l.live.ap_pre h] at e
  rw [show Ray.flow model 0 design.start design.start = id from funext fun _ => Ray.flow_self] at e
  have a : Function.LeftInverse backwards forwards := by
    intro v
    simpa using congrFun e.symm v
  exact ⟨a, a.rightInverse_of_surjective
    ((LinearMap.injective_iff_surjective (f := forwards.toLinearMap)).mp a.injective)⟩

lemma landing_zero (θ s : ℋ ℝ) : Ev (landing θ s 0 = 0) := by
  evt [aperture_eq θ s] with e
  simpa [Leg.ap_zero] using congrFun e.symm 0

/-! ### Crossing estimates in pose coordinates -/

variable {i : Side} {t : ℋ ℝ}

lemma Core.crossing_pos (h : Core p) (d : w ≲ 1) :
    K.g.Mates shutter (crossing p w).1
      (fderiv ℝ (atArc (V p.1)) p.2 w).1 := by
  have m := (V_arc p.1).solid.jinv_match shutter_small h.vessel_match
  refine (m.mv (h.crossing_match d).fst).congr ?_ ?_
  · evt [h.vessel_solid.jne] with a
    exact congrArg Prod.fst (Ray.unjcoord_jcoord a _)
  · evt [(V_arc p.1).D h.state w] with a
    rw [a, outFrame, Transmit.fromJac_apply]; rfl

lemma hatch_same (i : Side) (d : v ≲ 1) :
    Ev (realG =ᶠ[𝓝 (Ray.event (hatch i v).1 (hatch i v).2)] host) := by
  have h : Outer i v (hatch i v).1 := ⟨d, by evt []; simp⟩
  evt [h.same] with s
  simpa only [outQ, shoot_self] using s

namespace Core
variable (h : Core p)
  (same : Ev (realG =ᶠ[𝓝 (Ray.event (emit p).1 (emit p).2)] host))
include h

lemma lowAir : LowAir realG (emit p).1 (emit p).2 := by
  refine ⟨h.stepped.display_sound,
    h.stepped.display_good.mono (fun g => g.metric.smooth.of_le (by decide)), ?_⟩
  simp_rw [emit_event]
  exact h.stepped.near.halo.adm

include same

lemma gamma_match :
    K.g.Mates shutter (Ray.Γdot physical 0 (emit p).1 (emit p).2)
      (Ray.Γdot heavy 0 design.t (poseArc (V p.1))) := by
  have a := V_arc p.1
  have m := h.stepped.pose_match
  have d : (Ray.event (emit p).1 (emit p).2 -
      Ray.event design.t (poseArc (V p.1))) ≲ shutter :=
    dom_event h.emit_time m.diff
  refine phys_match h.lowAir (Lab.lowAir model_clear a.sound) m ?_ ?_
  · evrw [same.mono fun g => g.self_of_nhds]
    exact field_match (by dominance) d
  · evrw [same.mono fun g => g.fderiv_eq (𝕜 := ℝ)]
    exact (mates_one d (fun z _ => ((host_clear.low z).D_one 1).of_ordinary)).trans
      ((sync.D _).symm.mono (by pay []))

lemma crossing_full (d : w ≲ 1) :
    K.g.Mates shutter (crossing p w)
      (fderiv ℝ (atArc (V p.1)) p.2 w) := by
  have a := V_arc p.1
  have m := h.crossing_match d
  have l := (a.solid.jinv_match shutter_small h.vessel_match).mv m.fst
  have r := (((a.solid.jbase_match shutter_small h.vessel_match).tp).mv m.snd).add
    ((h.gamma_match same).mv l)
  refine (l.prod r).congr ?_ ?_
  · evt [h.vessel_solid.jne] with g
    exact Ray.unjcoord_jcoord g _
  · evt [a.D h.state w] with g
    rw [g, outFrame, Transmit.fromJac_apply]; rfl

end Core

lemma hatch_crossing (i : Side) (dv : v ≲ 1) (d : w ≲ 1) :
    K.g.Mates shutter (crossing (sideTime i, v) w)
      (fderiv ℝ (atArc (fraction i)) v w) := by
  evrw [← side_frac i]
  exact (side_core i dv).crossing_full (hatch_same i dv) d

lemma hatch_sound (i : Side) (dv : v ≲ 1) :
    SoundPose (hatch i v).2 := (side_core i dv).stepped.display_sound

lemma hatch_rhs (i : Side) (dv : v ≲ 1) :
    Ev (Ray.rhs realG 0 (hatch i v).1 (hatch i v).2 =
      Ray.rhs host 0 (hatch i v).1 (hatch i v).2) := by
  have g : Ev (Ray.Good realG 0 (hatch i v).1 (hatch i v).2) :=
    (side_core i dv).stepped.display_good
  evt [g, host_clear.good (hatch i v).1 (hatch_sound i dv), hatch_same i dv] with a b s
  rw [a.rhs_eq, b.rhs_eq, s.self_of_nhds, s.fderiv_eq]

lemma hatch_resect (i : Side) (dv : v ≲ 1) (w : ℋ Pose) :
    Ev (resect host (hatch i v) (fderiv ℝ (hatch i) v (L⁻¹ • w)) =
      crossing (sideTime i, v) w) := by
  evt [hatch_rhs i dv] with e
  unfold crossing resect
  rw [← e]
  rfl

omit [Epoch] [Ladder] [Lab] [Ready] in
/-- Pose variations propagate once resected (to fixed cylinder times). -/
lemma map_resect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Field} {a b : E → Shot} {x : E}
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (flows : Ray.Flows g 0 (a x).1 (b x).1 (a x).2)
    (eqn : ∀ᶠ y in 𝓝 x, Ray.flow g 0 (a y).1 (b y).1 (a y).2 = (b y).2)
    (w : E) :
    fly g (a x).1 (b x).1 (a x).2 (resect g (a x) (fderiv ℝ a x w)) =
      resect g (b x) (fderiv ℝ b x w) := by
  let inner (y : E) := ((a y).1, (b y).1, (a y).2)
  let outer (q : Query) := Ray.flow g 0 q.1 q.2.1 q.2.2
  have e : outer ∘ inner =ᶠ[𝓝 x] fun y => (b y).2 := eqn
  have d : DifferentiableAt ℝ outer (inner x) := flows.reg.diff le_rfl
  have c := (d.hasFDerivAt.comp x
    (da.hasFDerivAt.fst.prodMk (db.hasFDerivAt.fst.prodMk da.hasFDerivAt.snd)))
  have z := DFunLike.congr_fun (c.unique (db.hasFDerivAt.snd.congr_of_eventuallyEq e)) w
  change fderiv ℝ (fun q => Ray.flow g 0 q.1 q.2.1 q.2.2) ((a x).1, (b x).1, (a x).2)
    ((fderiv ℝ a x w).1, (fderiv ℝ b x w).1, (fderiv ℝ a x w).2) = _ at z
  rw [flows.fderiv_all, eqn.self_of_nhds] at z
  exact (eq_sub_iff_add_eq').mpr z

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma resect_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Field) (x : Shot) (t : ℝ) {f : E → Pose} {v : E}
    (d : DifferentiableAt ℝ f v) (w : E) :
    resect g x (fderiv ℝ (fun y => (t, f y)) v w) = fderiv ℝ f v w := by
  rw [((hasFDerivAt_const t v).prodMk d.hasFDerivAt).fderiv]
  simp [resect]

/-! ## Out to the cuts

* Symbol estimates in core and outer zones. At hatches the full shot,
  not just position, gets drift size L in core-label variations.
  Indeed we now know crossing bounds O(1), time drift is already O(L),
  and we can re-interpolate.
* Comparison with ideal landing, then the cut responses.
-/

lemma hatch_time (i : Side) (d : v ≲ 1) :
    K.g.Drift ⊤ (fun y => (hatch i y).1) v (fun _ => 1) L :=
  ((side_core i d).traj_drift.comp (fix_time _ _ fire)).apply 0

lemma hatch_low (i : Side) (d : v ≲ 1) :
    K.g.Drift ⊤ (hatch i) v (fun _ => 1) 1 := by
  have a := (side_core i d).traj_drift.comp (fix_time _ _ fire)
  have b := (fix_time (sideTime i) v fire).then_sym (side_core i d).emit_cov
  refine ((hatch_time i d).mono (by pay [])).prodMk
    ((Drift.pi (fun j : Fin 3 => (a.apply j.succ).mono (by pay []))).prodMk b.drift)

lemma hatch_D (i : Side) (dv : v ≲ 1) : fderiv ℝ (hatch i) v ≲ L := by
  apply Dom.of_clm; intro w d
  have f := (hatch_time i dv).d1_one le_top
  have dt : (fderiv ℝ (hatch i) v w).1 ≲ L := by
    refine ((f.clm_apply d).trans (by dominance)).congr ?_
    evt [(hatch_low i dv).uc.diff le_top] with a
    rw [a.hasFDerivAt.fst.fderiv]; rfl
  apply Dom.prodMk dt
  have r := (sync.rhs (hatch i v).1 (hatch_sound i dv)).right
  have a := (hatch_crossing i dv d).left
  have e : Ev ((fderiv ℝ (hatch i) v w).2 =
      L • crossing (sideTime i, v) w +
        (fderiv ℝ (hatch i) v w).1 • Ray.rhs host 0 (hatch i v).1 (hatch i v).2) := by
    evt [hatch_resect i dv w] with h
    rw [← h, resect, map_smul, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_eq_mul, smul_smul]
    simp [smul_smul, L_pos.ne']
  pay! [a, dt, r, e]

lemma hatch_drift (i : Side) (d : v ≲ 1) :
    K.g.Drift ⊤ (hatch i) v (fun _ => 1) L := by
  have a : K.g.Sym ⊤ (fderiv ℝ (hatch i)) v (fun _ => 1) L :=
    renew_small d
      (fun _ b => (hatch_low i b).fderiv_one le_top)
      (fun _ b => hatch_D i b) 100 (by pay [])
  exact Drift.of_pd_top (hatch_low i d).uc (fun j =>
    (a.clm (ContinuousLinearMap.apply ℝ Shot (axis Pose j))).mono (by dominance))

/-- Costs in the outer zones: 1/L for observation time, 1 for core label. -/
@[expose] def mild [Cur] := Shot.rates L⁻¹ 1

namespace Outer
variable (h : Outer i v t)
include h

lemma fits_query :
    K.g.Fits ⊤ (fun p : Shot => outQ i p.2 p.1) (t, v) mild (fun _ => L⁻¹) := by
  have f : K.g.Fits ⊤ id (t, v) mild mild := Fits.id
  have b := f.snd.then_drift (hatch_drift i h.bd)
  have a : K.g.Drift ⊤ Prod.fst (t, v) mild L :=
    (f.fst.drift (by pay [])).mono (by pay [])
  exact (b.fst.prodMk (a.prodMk b.snd)).fits (by intro; pay [])

lemma reach_pose :
    K.g.Drift ⊤ (fun p => (reach i p).1) (t, v) mild L :=
  (h.fits_query.then_drift h.flight.pose).mono (by pay [])

lemma reach_par :
    K.g.Sym ⊤ (fun p => (reach i p).2) (t, v) mild 1 :=
  h.fits_query.then_sym h.flight.par

end Outer

@[expose] def reached [Cur] (i : Side) (t : ℝ) (v : Pose) := (reach i (t, v)).1

lemma Outer.reached_pose (h : Outer i v t) :
    K.g.Drift ⊤ (reached i t) v (fun _ => 1) L :=
  (fix_time t v L⁻¹).then_drift h.reach_pose

lemma depart_pose (d : v ≲ 1) :
    K.g.Drift ⊤ depart v (fun _ => 1) L :=
  (outer_end .left d).reached_pose

lemma deliver_sym (d : v ≲ 1) : K.g.Sym ⊤ deliver v (fun _ => 1) 1 := by
  have a := outer_end .left d
  exact ((fix_time design.start v L⁻¹).then_sym a.reach_par).mat_inv
    (a.flows.mono fun g => g.transport_det_pos.ne') (deliver_match d).left

lemma Core.via (h : Core p) : K.g.Sym ⊤ viaCore p rates 1 := by
  have f : K.g.Fits ⊤ id p rates rates := Fits.id
  exact (h.relay_sym.mm (f.snd.then_sym (deliver_sym h.state))).absorb_const

lemma Outer.via (h : Outer i v t) : K.g.Sym ⊤ (viaOut i) (t, v) mild 1 := by
  have f : K.g.Fits ⊤ id (t, v) mild mild := Fits.id
  exact (h.reach_par.mm
    (f.snd.then_sym ((fix_time (sideTime i) v fire).then_sym h.core.via))).absorb_const

/-! ### Comparing aperture responses -/

namespace Outer
variable (h : Outer i v t)
include h

lemma reach_cross (w : ℋ Pose) :
    Ev (fderiv ℝ (reached i t) v (L⁻¹ • w) =
      fly host (hatch i v).1 t (hatch i v).2 (crossing (sideTime i, v) w)) := by
  evt [h.flows, (hatch_low i h.bd).uc.diff le_top, h.reached_pose.uc.diff le_top,
    hatch_resect i h.bd w] with a d e r
  have z := map_resect d ((differentiableAt_const t).prodMk e) a
    (Eventually.of_forall fun _ => rfl) (L⁻¹ • w)
  rwa [resect_fixed _ _ _ e, r, eq_comm] at z

lemma fly_match {w y : ℋ Pose} (m : K.g.Mates shutter w y) :
    K.g.Mates shutter
      (fly host (hatch i v).1 t (hatch i v).2 w)
      (propagate (fraction i) (stamp i t) y) := by
  refine (((match_shotD h.ref_short h.match_query).apply
    ((Mates.std 0).prod ((Mates.std 0).prod m))).fst).congr ?_ ?_
  · exact (fly_eq host_clear h.short w).mono Eq.symm
  · exact (fly_eq model_clear h.ref_short y).mono Eq.symm

lemma landing_gentle : Gentle (landing (fraction i) (stamp i t)) := by
  have e := fly_bd model_clear h.ref_short
  have d : propagate (fraction i) (stamp i t) ≲ 1 := e
  exact (arc_side i).gentle.thenDo (Gentle.linear d)

/-- Through any outer segment, derivative in aperture units matches
the derivative of the ideal response. -/
lemma landing_D (d : w ≲ 1) : K.g.Mates shutter
    (fderiv ℝ (reached i t) v (L⁻¹ • w))
    (fderiv ℝ (landing (fraction i) (stamp i t)) v w) := by
  evrw [h.reach_cross w]
  refine (h.fly_match (hatch_crossing i h.bd d)).congr (by simp) ?_
  evt [(arc_side i).gentle.diff h.bd] with dv
  rw [landing, fderiv_comp v (by fun_prop) dv]; simp

end Outer

/-! ### Full state estimates at the cuts -/

@[expose] section

variable [Cur]

def anchor : Side → Pose
  | .left => design.z
  | .right => reached .right design.stop 0

/-- Actual aperture response: from core label to cut pose, recentered.
On left use design center, on right subtract output for input zero. -/
def edge (i : Side) (v : Pose) := L⁻¹ • (reached i (endTime i) v - anchor i)

def goal (i : Side) := landing (fraction i) (endTime i)

end

lemma goal_gentle (i : Side) : Gentle (goal i) := by
  refine ⟨fun {x} d => ?_⟩
  unfold goal
  evrw [← stamp_end i]
  exact (outer_end i d).landing_gentle.sym d

lemma edge_zero (i : Side) : edge i 0 ≲ shutter := by
  cases i
  · change L⁻¹ • (depart 0-design.z) ≲ shutter
    pay [depart_center]
  · simp only [edge, anchor, endTime, sub_self, smul_zero]
    dominance

lemma edge_drift (i : Side) (d : v ≲ 1) :
    K.g.Drift ⊤ (edge i) v (fun _ => 1) 1 :=
  (((outer_end i d).reached_pose.sub (Drift.const (anchor i))).map
    (L := L⁻¹ • ContinuousLinearMap.id ℝ Pose) (t := L⁻¹)
    (by est; pay [])).mono (by pay [])

lemma edge_D (i : Side) (d : v ≲ 1) (w : ℋ Pose) :
    Ev (fderiv ℝ (edge i) v w = fderiv ℝ (reached i (endTime i)) v (L⁻¹ • w)) := by
  evt [(outer_end i d).reached_pose.uc.diff le_top] with a
  change fderiv ℝ (L⁻¹ • fun x => reached i (endTime i) x - anchor i) v w = _
  rw [((a.hasFDerivAt.sub_const _).const_smul _).fderiv, map_smul]; rfl

lemma edge_D_err (i : Side) (d : v ≲ 1) :
    fderiv ℝ (edge i) v - fderiv ℝ (goal i) v ≲ shutter := by
  apply Dom.of_clm; intro w b
  simp only [sub_apply]
  evrw [edge_D i d w]
  have z := (outer_end i d).landing_D b
  evrw [stamp_end i] at z
  exact z.diff

lemma edge_err (i : Side) (d : v ≲ 1) :
    edge i v - goal i v ≲ shutter := by
  have a : (edge i v - goal i v) - (edge i 0 - goal i 0) ≲ shutter * 1 := by
    refine dom_diff (f := fun x => edge i x - goal i x) (by dominance) ?_
    intro z hz
    have b : z ≲ 1 := by dominance
    have e := (edge_drift i b).uc.diff le_top
    have g := (goal_gentle i).diff b
    exact ⟨by evt [e, g]; fun_prop, (edge_D_err i b).congr
      (by evt [e, g]; exact (fderiv_fun_sub e g).symm)⟩
  have z : Ev (goal i 0 = 0) := landing_zero _ _
  dominance only [a, edge_zero i, z]

/-- Cut responses: match including derivatives, via landing differential,
MVT for value matching and interpolation for the jet. -/
lemma edge_sketch (i : Side) : Sketch (edge i) (goal i) :=
  ⟨⟨fun d => (edge_drift i d).sym (by pay [edge_err i d, (goal_gentle i).val d])⟩,
    goal_gentle i, fun d => edge_err i d⟩

lemma depart_sketch : Sketch (edge .left) (⇑backwards) := by
  evrw [← (show Ev (goal .left = ⇑backwards) by evt []; exact landing_left)]
  exact edge_sketch _

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
