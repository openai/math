module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensBench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap

/-!
# Setting up an optical test

In a trial test (`Run`), the design is one leg of the trial wire;
its record here is the nominal leg. We locate the design fan in a
safe region, and find where on its halo the recording (ribbon wave)
can have nonzero germ.

We establish power closeness (`Kit.Close`) of the design stages to
their nominal counterparts. This is enough to inherit from the nominal
kit:
* clearance from the axis, room from boundaries;
* the crucial precision of the signal zone. For a nonzero ribbon
  germ near such a stage, we must be in the pocket for this specific
  leg, with even longitudinal displacement power-small
  (`contact`, `signal_location`).

We also provide host estimates, nondegenerate sky incidence at the
design launch, etc., needed for `Lab.Ready` and `Lab.Armed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section
noncomputable section

-- Uniform context for the estimates (including explicit Ladder for price tactics).

set_option linter.unusedSectionVars false
open scoped Accelerate

open Ep hiding design
open Filter Topology Gauge

@[expose] section
open scoped Epoch

/-! ### A test run -/

epoch_bundle Ingredients where
  bench := Bench.usually
  prep := txPrep

attribute [scoped instance] Ingredients.prep Ingredients.bench

/-- One test. Installs the `Lab` instance from the trial data. -/
class Run [Epoch] where
  knob : ℋ Knob
  port : ℋ Port
  idx : ℋ ℕ
  field : ℋ Field
  test : Test knob port idx
  agrees : InPlay knob field

namespace Run
open scoped Dominance EvRW Price VDom

section
variable [Epoch] [Run]

scoped instance lab : Lab := desk knob port idx field

/-- Kit label (wire epoch 0). -/
abbrev label : ℋ Kit.Lens := scope port idx

end

open Kit Set Lab
open Ray
variable [Epoch] [Ingredients] [Ladder] [Run]

/-! ### Ordinary estimates for the model and design -/

lemma model_reg : ∃ C : ℝ, Ev (Ray.Regular model C) :=
  Bench.stations.wide_regular .inner

lemma model_low (x : ℋ (X 4)) : ordinary.Sym 3 model x (fun _ => 1) 1 := by
  apply (Bench.stations.wide .inner x).lower
  have : 20 ≤ J := by price only
  norm_cast; dsimp only [Station.farLevel, cfg, root]
  omega

lemma short : Ev (design.Short model district maxSpan) :=
  test.trial.stride.short test.valid

lemma ok : Ev (design.Ok model) := short.mono fun h => h.toOk

lemma compact : ∃ (j : ℋ ℤ) (l : Leg), Leg.Converges (design.shift (mark j)) l ∧
    l.Short flatI district maxSpan :=
  test.trial.stride.compact test.valid

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma lower {x : ℋ ℝ} {x₀ : ℝ} (h : Cv x x₀) (p : 0 < x₀) : K.Lo 0 x := by
  dominance only [Dom.of_ordinary (G := K.g) (h.lower_dom p.ne')]

omit [Ingredients] [Ladder] [Run] in
lemma span_of_compact {w : ℋ Leg}
    (h : ∃ (j : ℋ ℤ) (l : Leg), Leg.Converges (w.shift (mark j)) l ∧
      l.Short flatI district maxSpan) :
    ordinary.Dom (w.stop - w.start) 1 ∧
    K.Lo 0 (w.t - w.start) ∧ K.Lo 0 (w.stop - w.t) := by
  obtain ⟨_, _, h, b⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [Leg.shift] using Cv.dom (h.stop.sub h.start)
  · simpa [Leg.shift] using lower (h.t.sub h.start) (sub_pos.mpr b.lt₁)
  · simpa [Leg.shift] using lower (h.stop.sub h.t) (sub_pos.mpr b.lt₂)

lemma speeds : ordinary.Dom design.F 1 ∧ ordinary.Dom design.F.inv 1 ∧
    ordinary.Dom design.turn 1 ∧ ordinary.Dom design.z 1 := by
  obtain ⟨_, _, h, b⟩ := compact
  exact ⟨h.F.dom, (h.F.post (Mat.continuousAt_inv b.det_pos.ne')).dom,
    h.turn.dom, h.z.dom⟩

lemma live : ordinary.Dom (1 : ℋ ℝ) ‖design.z.2‖ := by
  obtain ⟨_, _, h, b⟩ := compact
  exact Cv.lower_dom (h.z.post continuous_snd.continuousAt).norm (norm_ne_zero_iff.mpr b.live.z_ne)

lemma coeff (j : ℕ) : K.Bd 0 (design.kick j) := by
  obtain ⟨_, _, h, _⟩ := compact
  have d : K.g.Dom (design.kick j) 1 := .of_ordinary (h.kick j).dom
  vdom [d]

/-! ### Stages are stable under trial variation -/

abbrev record : ℋ Leg := (wire port).leg idx

lemma recorded : Ev (label.leg = record) := by
  evt []
  change ((wire port).shift (mark 0)).leg idx = _
  simp [record, Wire.shift_zero]

lemma recorded_ok : Ev (record.Ok model) :=
  ((TxTrials.nominal test.wire).short test.index).mono fun h => h.toOk

lemma stable : Leg.Stable design record txScale := test.trial.near test.index

variable {t θ : ℋ ℝ}

lemma nominal (e : Ev (design.Stage t θ)) :
    Ev (record.Stage t θ) ∧ ¬ K.Lo 0 (design.pose model t θ - record.pose model t θ) := by
  constructor
  · unfold Leg.Stage
    evrw [← stable.start, ← stable.stop, ← stable.t]; exact e
  obtain ⟨j, l, h, b⟩ := compact
  obtain ⟨_, _, ht, hθ, _⟩ := h.stage (u := t+mark j) (θ := θ) (by simpa [Leg.shift_stage])
  have z : Cv txScale 0 := by rw [cv_zero_iff]; dominance only
  have d := Leg.Stable.pose h TxPrep.metric b.live (stable.shift (mark j)) z ht hθ
  obtain ⟨_, r⟩ := model_reg
  have shift (m : ℋ Leg) (o : Ev (m.Ok model)) :
      Ev ((m.shift (mark j)).pose stationI (t+mark j) θ = m.pose model t θ) := by
    evt [o, r, TxPrep.periodic j] with o r p
    exact congrFun (o.live.shift_pose r p _) _
  evrw [shift _ ok, shift _ recorded_ok] at d
  vdom [Dom.of_ordinary (G := K.g) d]

/-! ### Nondegenerate input incidence

Use the short-distance sky inequality, differentiated at the design ray.
-/

section
omit [Epoch] [Ingredients] [Ladder] [Run]

lemma chord {f g : ℝ → X 3} {v w : X 3} {s b : ℝ}
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0)
    (h : ∀ᶠ t in 𝓝 0, s * dist (f t) (f 0) ≤ b * dist (g t) (g 0)) :
    s * ‖v‖ ≤ b * ‖w‖ := by
  refine le_of_tendsto_of_tendsto (hf.tendsto_slope.norm.const_mul _)
    (hg.tendsto_slope.norm.const_mul _) ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module, norm_smul, ← dist_eq_norm, mul_left_comm s, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma direction {G : Field} {d : Passage.Design} (m : Passage.Short G d)
    {s t C : ℝ} (h : |t-s| ≤ d.τ)
    (r : Regular G C) (z : Pose) (a : len z.1 ≤ 0.4) (b : z.2 ≠ 0)
    (v : X 3) :
    |t-s| * ‖(fderiv ℝ Ray.dir z (0, v)).2‖ ≤ d.B * ‖(fderiv ℝ (flow G 0 s t) z (0, v)).1‖ := by
  let l (u : ℝ) := (z.1, z.2 + u • v)
  have l0 : l 0 = z := by simp [l]
  have f0 := r.flows s t b
  rw [← l0] at b f0 ⊢
  have k : HasDerivAt l (0, v) 0 :=
    (hasDerivAt_const ..).prodMk (by simpa using
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.2)
  apply chord (((dir_reg b).diff le_top).hasFDerivAt.comp_hasDerivAt _ k).snd
    (f0.differentiableAt.hasFDerivAt.comp_hasDerivAt _ k).fst
  filter_upwards [k.continuousAt.snd.eventually_ne b] with u c
  change (l u).2 ≠ 0 at c
  have fu := r.flows s t c
  change _ ≤ _ * dist (dflow G s t (l u)).1 (dflow G s t (l 0)).1
  rw [← fu.dflow_dir, ← f0.dflow_dir]
  exact m.sky s t h z.1 (Ray.dir (l u)).2 (Ray.dir (l 0)).2 a (freq_dir c) (freq_dir b)

end

lemma sky {v : ℋ (X 3)} (hv : K.Mag 0 v) (hp : ¬ K.Lo 0 (design.z.2 ⬝ᵥ v)) :
    K.Lo 0 (fderiv ℝ (flow model 0 design.start design.t) design.z (0, v)).1 := by
  obtain ⟨_, r⟩ := model_reg
  obtain ⟨_, _, a⟩ := Bench.kit.atlas_pos
  have e : Ev (|design.t-design.start| *
      ‖(freq design.z)⁻¹ • (v - (design.z.2 ⬝ᵥ v / freq design.z ^ 2) • design.z.2)‖ ≤
      Ep.design.B * ‖(fderiv ℝ (flow model 0 design.start design.t) design.z (0, v)).1‖) := by
    evt [r, a, Bench.room, short] with r a b s
    have l : |design.t-design.start| ≤ Ep.design.τ := by
      rw [abs_of_pos (sub_pos.mpr s.lt₁)]
      linarith only [s.lt₁, s.lt₂, s.length_lt, a.span]
    have m := s.region s.start_stage; rw [s.live.pose_start] at m
    have q := (b.wide.region _ (subset_closure m)).1
    have p := direction b.wide.short l r design.z q.le s.live.z_ne v
    rw [fderiv_dir s.live.z_ne] at p
    exact p
  have m : K.Mag 0 design.z.2 := by
    vdom [Dom.of_ordinary (G := K.g) live, Dom.of_ordinary (G := K.g) speeds.2.2.2]
  have f : K.Mag 0 (freq design.z) := m.len
  dominance only [e, hp, hv, f, m, (span_of_compact compact).2.1]

/-! ### The safe region -/

lemma valid : Ev label.Ok := test.wire.and test.index

abbrev fan [Cur] (θ : ℝ) : Cast := Cast.fan label θ

lemma plot (t θ : ℋ ℝ) :
    Ev ((fan θ).pt t = Ray.event t (record.pose model t θ)) := by
  obtain ⟨_, r⟩ := model_reg
  evt [r, recorded_ok, recorded] with r s e
  change Ray.event _ (flow model 0 label.t t (Ray.dir (label.leg.sweep model θ))) = _
  rw [Kit.Lens.t, e]
  have p := congrArg (Ray.event t) (r.flows record.t t (s.live.sweep_ne θ)).dflow_dir
  exact p

structure Visit (x : ℋ (X 4)) (t θ : ℋ ℝ) : Prop where
  stage : Ev (label.leg.Stage t θ)
  close : Close x ((fan θ).pt t)

variable {x y : ℋ (X 4)}

lemma visit (h : Halo x) : ∃ t θ, Visit x t θ := by
  obtain ⟨t, θ, d, e⟩ := h
  obtain ⟨ds, b⟩ := nominal d
  refine ⟨t, θ, by evrw [recorded]; exact ds, ?_⟩
  evrw [plot t θ]
  have events {z w : ℋ Pose} (p : ¬ K.Lo 0 (z - w)) : Close (event t z) (event t w) := by
    simp only [event, Close, dist_eq_norm, ← X.cons_sub, X.norm_cons]
    vdom [p]
  vdom [e, events b]

lemma Visit.track (h : Visit x t θ) : Ev (OnTrack port 0 (fan θ) t) :=
  (valid.and h.stage).mono fun b => OnTrack.bend b.1 rfl rfl b.2

lemma Visit.here (h : Visit x t θ) : Cast.Here (fan θ) t :=
  Bench.kit.track_here h.track

lemma Visit.axis (h : Visit x t θ) : Spacious ((fan θ).pt t) :=
  .track Bench.kit h.track (.all (by rintro _ ⟨_, _, e, _⟩; cases e))

lemma Visit.inside (h : Visit x t θ) :
    Ev (Cyl.gap (station.H .inner) ((fan θ).pt t) ≤ 0) := by
  obtain ⟨_, _, a⟩ := Bench.kit.atlas_pos
  evt [a, Bench.room, h.stage, plot t θ, valid, recorded] with a r ht tr g e
  rw [tr, ← e]
  exact (r.wide.region _ (subset_closure ((a.lens g).leg.region ht))).2.1.le

lemma safe_of (a : Spacious y)
    (g0 : Ev (Cyl.gap (station.H .inner) y ≤ 0)) (e : Close x y) : SafeSeat x := by
  have r := Bench.rims_ready
  obtain ⟨C, pc, g⟩ := r.point_pos
  refine ⟨a.move r e, ?_, ?_⟩
  · have d : Ev (dist x y ≤ rimDelta/C) := by
      vdom [e, pc, r.deltaPos, r.deltaMag]
    evt [g, g0, d]
    exact interior_subset ((g.work _ levOne).inside _ g0 d)
  intro k hk
  have c : Close (chartInvOn k x) (station.orbit.psi y) := by
    have z := ((Bench.uncut k hk).raw.maps.close_inv x).val
    change K.g.Dom (chartInvOn k x - station.orbit.psi x) _ at z
    vdom [e, z, r.lip_stat_inv x y]
  have ul : K.Lo 0 (X.tail (station.orbit.psi y) - Cyl.focus) :=
    (r.off_chart r.near_station y).mp a.off
  constructor
  · exact (r.puncture r.near_station r.near_station levOne (levN 95) (by norm_num)
      ((g.and g0).mono fun ⟨g, h⟩ => g.drum_inside _ levOne _ h) c ul).mono fun v => v.1
  · have w : Ev (‖X.tail (chartInvOn k x) - X.tail (station.orbit.psi y)‖ ≤
        ‖chartInvOn k x - station.orbit.psi y‖) := by
      simp only [← X.tail_sub]; exact .all (X.norm_tail_le _)
    change K.Lo 0 ‖X.tail _ - Cyl.focus‖
    vdom [w, c, ul]

lemma safe (h : Halo x) : SafeSeat x :=
  let ⟨_, _, v⟩ := visit h
  safe_of v.axis v.inside v.close

lemma seat_macro (h : Halo x) : EuMacro knob x := (safe h).macro_at test.small

lemma halo_near (h : Near x) : Halo x := by
  refine ⟨design.t, 0, ok.mono (fun h => h.bend_stage (left_mem_Icc.mpr zero_le_one)), ?_⟩
  simp only [Leg.pose, Ray.flow_self]
  exact h

lemma halo_change (h : Halo x) (e : Close y x) : Halo y :=
  let ⟨_, _, g, b⟩ := h
  ⟨_, _, g, by vdom [e, b]⟩

lemma time_eq : Ev (label.t = design.t) := by
  unfold Kit.Lens.t; evrw [recorded]; exact stable.t.mono Eq.symm

lemma halo_tip (h : Halo x) (b : Close (x 0) design.t) : Close x label.pt := by
  obtain ⟨t, θ, v⟩ := visit h
  have d : Close ((fan θ).pt t 0) label.t := by
    evrw [time_eq]
    vdom [b, v.close]
  have f : Close _ label.pt := (Bench.kit.cast_base (t := t) v.here.ok d).1
  vdom [f, v.close]

lemma near_label : Close bend label.pt :=
  halo_tip (halo_near (by unfold Near; vdom)) (by change Close design.t design.t; vdom)

/-! ### Ruling contact forces the same pin -/

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma disjoint {G : Field} {w : Wire} {i j : ℕ} {t : ℝ}
    (h : w.Ok G) (i' : i < w.n) (j' : j < w.n)
    (a : t ∈ Icc (w.leg i).start (w.leg i).stop)
    (b : t ∈ Ioo (w.leg j).start (w.leg j).stop) : j = i := by
  rw [Wire.start i', h.stop _ i'] at a
  rw [Wire.start j', h.stop _ j'] at b
  rcases lt_trichotomy j i with d | d | d
  · exact (b.2.not_ge ((h.cut_le d i'.le).trans a.1)).elim
  · exact d
  · exact (b.1.not_ge (a.2.trans (h.cut_le d j'.le))).elim

lemma same_pin {l : ℋ Kit.Lens}
    (h : Visit x t θ) (o : Ev l.Ok) (e : Close x l.pt) : Ev (l = label) := by
  have s := Bench.kit.traffic.lens h.track o (by vdom [e, h.close])
  have i : Ev (l.index < (wire port).n) := by evt [o, s]; rw [← s.1]; exact o.2
  let g : ℋ Leg := (wire port).leg l.index
  have e' : Close t g.t := by
    have m : Close ((fan θ).pt t) l.pt := by vdom [h.close, e]
    have c : Close t l.t := by
      change Close ((fan θ).pt t 0) (l.pt 0)
      vdom [m]
    evrw [show Ev (l.t = g.t) by
      evt [s]
      simp [Kit.Lens.t, Kit.Lens.leg, s, wireAt, Wire.shift_zero, g]] at c
    exact c
  have w := TxTrials.nominal test.wire
  have sg : Ev (g.Short model district maxSpan) := w.short i
  have bounds := (span_of_compact (w := g) (w.compact i)).2
  have r : Ev (g.start < t) := by vdom [e', bounds.1, sg.mono (·.lt₁)]
  have r' : Ev (t < g.stop) := by vdom [e', bounds.2, sg.mono (·.lt₂)]
  evt [r, r', i, s, recorded, w.ok, test.index, h.stage] with r r' i s recd a j h
  rw [recd] at h
  exact Kit.Lens.ext s.1 (disjoint a j i h.1 ⟨r, r'⟩) s.2

lemma contact {l : ℋ Kit.Lens} {s : ℋ ℝ} (h : Halo x) (o : Cast.Here (.rule l) s)
    (e : Close x ((Cast.rule l).pt s)) : Ev (l = label) ∧ Close s l.t := by
  obtain ⟨_, _, m⟩ := visit h
  have b := Spacious.contact Bench.kit Bench.rims_ready (safe h).away
    m.here m.close o e (.all (by simp [fan]))
  exact ⟨same_pin m o.ok b.1, b.2⟩

/-! ### The local tape -/

open Ribbon

abbrev reel := uReel knob

lemma tapes : TapeBook knob := Bench.tapes knob test.small
lemma plan : PlanBook knob label := Bench.plans knob test.small label valid

lemma full : reel.Full := tapes.full

lemma sound : Ev (album.Sound (uTubeOn knob)) :=
  (Bench.reels_ready.support full.toValid tapes.center).sound.mono fun h => h.sound

variable {l : ℋ Kit.Lens} {q : ℋ (X 4)}

lemma product (o : Ev l.Ok) :
    (reel.reed l).InnerProduct (rail l) (reel.seed l) :=
  Bench.workshop_ready.inner o (full.inner o) (full.seed o)

lemma pocket_rail (h : reel.On l q x) : On (rail l) q := by
  unfold On
  evt [h.box, h.ok, Bench.workshop_ready.legit] with b o a
  exact ⟨b.1, b.2.1, b.2.2.trans (sub_le_self _ (a.width l o).le)⟩

lemma pocket_rule (h : reel.On l q x) :
    Cast.Here (.rule l) (q 3 + l.t) ∧ Close x ((Cast.rule l).pt (q 3 + l.t)) := by
  have f := (product h.ok).footprint (pocket_rail h)
  obtain ⟨m, d⟩ := (Bench.workshop_ready.per h.ok).line _ f.range
  refine ⟨m, ?_⟩
  evrw [← d, ← h.place]
  have e := f.near
  unfold Fleck at e
  change ¬ K.g.Dom (1 : ℋ ℝ) ‖album.place (reel.tubes reel.p) l q - (rail l).line (q 3)‖ at e
  simp only [Close, dist_eq_norm]
  dominance! only [e]

abbrev cell : ℋ Case := album label
@[price_unfold] def width [Cur] := R0 ^ (-0.1 : ℝ)

lemma offset_eq : Ev (cell.offset = offset) := by
  exact time_eq.mono (fun h => congrArg (fun t => X.cons t 0) h)

abbrev E [Cur] (q : X 4) := tube.emb q + offset

/-- Tape region near this pin: longitudinal displacement power-small.
`E` maps tape coordinates to spacetime. -/
structure Dot (q : ℋ (X 4)) : Prop where
  front : Active (q 0)
  screen : Ev (‖xx q‖ ≤ width)
  ruling : ¬ K.Lo 0 (q 3)

lemma tape_length {s : ℋ ℝ} (h : ¬ K.Lo 0 s) :
    Ev (cell.s.lo + cell.s.width ≤ s ∧ s ≤ cell.hi - 2 * cell.s.width) := by
  have k := Bench.workshop_ready.per valid
  have top : Ev (0 < cell.hi) := k.terminal.mono And.right
  have b : K.g.Dom (1 : ℋ ℝ) cell.hi := .of_ordinary k.buffer
  change Ev (-(Real.log K.val)^2 + width ≤ _ ∧ _ ≤ _ - 2 * width)
  rw [Ev.and_iff]
  have z : Ev (1 ≤ (Real.log K.val)^2) := by
    evt [K.large (Real.exp 1)] with h
    exact one_le_pow₀ ((Real.le_log_iff_exp_le K.pos).mpr h)
  constructor
  · vdom [z, h]
  · vdom [b, h, top]

lemma Dot.box (h : Dot q) : Ev (q ∈ cell.box) := by
  have a : Ev (|q 0| ≤ 7.7 * cell.s.r) := h.front
  evt [a, h.screen, tape_length h.ruling, Bench.workshop_ready.legit, valid] with a b c d o
  have r : 0 < cell.s.r := d.r _ o
  have w : 0 < cell.s.width := d.width _ o
  exact ⟨⟨by linarith only [r, a], b⟩, by linarith only [w, c.1], by linarith only [w, c.2]⟩

lemma Dot.pocket (h : Dot q) : reel.On label q (E q) := by
  refine ⟨valid, h.box, ?_⟩
  change Ev (tube.emb q + cell.offset = tube.emb q + offset)
  evt [offset_eq] with e; rw [e]

lemma Dot.near (h : Dot q) : Near (E q) := by
  obtain ⟨m, n⟩ := pocket_rule h.pocket
  have p : Close _ label.pt :=
    (Bench.kit.cast_base m.ok (by change Close (q 3 + label.t) label.t; vdom [h.ruling])).1
  unfold Near
  vdom [p, n, near_label]

lemma Dot.halo (h : Dot q) : Halo (E q) := halo_near h.near

lemma Dot.on (h : Dot q) : On (rail label) q := pocket_rail h.pocket

abbrev script : ℋ ER.TenF := tube.wave cell.s fields 0

lemma recording (b : Ev (q ∈ cell.box)) :
    Ev (uWavesOn knob =ᶠ[𝓝 (E q)] fun x => cell.record tube script (x-offset)) := by
  evt [b, offset_eq, sound, valid] with b e m o
  unfold E
  rw [← e]
  exact m.here o b (fun i => (uTubeOn knob i).wave (album i).s (uFieldsOn knob i) 0)

def signal (x : ℋ (X 4)) : Prop := ¬ Ev (uWavesOn knob =ᶠ[𝓝 x] 0)

lemma pocket_of_signal (s : signal x) :
    ∃ l q, reel.On l q x := by
  have h : Ev (∃ (l : Kit.Lens) (q : X 4), l.Ok ∧ q ∈ (album l).box ∧
      album.place (uTubeOn knob) l q = x) := by
    unfold signal at s
    evt [Ev.not_iff.mpr s, sound] with s m
    have z : x ∈ album.zone (uTubeOn knob) := by
      by_contra d
      exact s (m.absent d (fun i => (uTubeOn knob i).wave (album i).s (uFieldsOn knob i) 0))
    obtain ⟨l, o, q, b, e⟩ := mem_iUnion₂.mp z
    exact ⟨l, q, o, b, e⟩
  obtain ⟨l, g⟩ := Ev.exists_iff.mp h
  obtain ⟨q, m⟩ := Ev.exists_iff.mp g
  exact ⟨l, q, m.mono And.left, m.mono (fun z => z.2.1), m.mono fun z => z.2.2⟩

lemma playback (b : Ev (q ∈ cell.box)) : Ev (Tendsto
    (fun x => tube.back (x-offset)) (𝓝 (E q)) (𝓝 q)) := by
  evt [b, sound, valid] with b m o
  have a := m.pocket label o
  have h : ContinuousAt tube.back (tube.emb q) :=
    (a.back q b).comp (continuousAt_const.prodMk continuousAt_id)
  have e : tube.back (tube.emb q) = q := a.left q b
  unfold ContinuousAt at h; rw [e] at h
  exact h.comp (by simpa [E] using (continuousAt_id (x := E q)).sub_const offset)

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma expired (c : Case) (q : X 4) (hr : 0 < c.s.r) (h : 7 * c.s.r < |q 0|) :
    c.tape q = 0 := by
  have a : Case.stamp (q 0 / (8*c.s.r)) = 0 := by
    have d : 7/8 < |q 0/(8*c.s.r)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 8*c.s.r), lt_div_iff₀ (by positivity)]
      linarith only [h]
    unfold Case.stamp Case.rise
    rw [mul_eq_zero]
    rcases lt_abs.mp d with d | d
    · left; exact Real.smoothTransition.zero_of_nonpos (by linarith only [d])
    · right; exact Real.smoothTransition.zero_of_nonpos (by linarith only [d])
  simp [Case.tape, Case.openTape, a]

lemma lengths (b : Ev (q ∈ cell.box)) (s : signal (E q)) :
    Ev (|q 0| ≤ 7 * shutter) := by
  unfold signal at s
  evt [recording b, playback b, Ev.not_iff.mpr s, sound, valid] with r p s m o
  by_contra! h
  apply s
  refine r.trans ?_
  filter_upwards [p.eventually (((continuous_apply 0).abs).continuousAt.eventually
    (lt_mem_nhds h))] with x e
  change cell.tape _ • _ = 0
  rw [expired _ _ (m.legit.r _ o) e, zero_smul]

lemma signal_location (h : Halo x) (s : signal x) :
    ∃ q : ℋ (X 4), Dot q ∧ Ev (x = E q) ∧ Ev (|q 0| ≤ 7 * shutter) := by
  obtain ⟨l, q, g⟩ := pocket_of_signal s
  obtain ⟨a, b⟩ := pocket_rule g
  obtain ⟨k, t⟩ := contact h a b
  evrw [k] at g
  have e : Ev (x = E q) := by
    have z : Ev (tube.emb q + cell.offset = x) := g.place
    evrw [offset_eq] at z; exact z.mono Eq.symm
  evrw [e] at s
  have w := lengths g.box s
  exact ⟨_, ⟨w.mono (fun h => h.trans (by linarith only [h, abs_nonneg (q 0)])),
    g.box.mono (fun h => h.1.2), by vdom [t]⟩, e, w⟩

/-! ### Field estimates on the halo -/

open ER

abbrev uRaw : ℋ Field := tensor (gUOn knob)
abbrev hostRaw : ℋ Field := tensor (gHostOn knob)

lemma host_level : (3 : ℕ∞) ≤ kHost := by
  norm_cast; unfold kHost; price only

lemma host_low (x : ℋ (X 4)) : ordinary.Sym 3 host x (fun _ => 1) 1 :=
  tensor_sym ((test.uncut.nice.host.low x).lower host_level)

lemma host_vs (x : ℋ (X 4)) :
    K.g.Sym 3 (model-host) x (fun _ => 1) (Ep.H.val ^ (-0.2 : ℝ)) := by
  have b := ((test.uncut.nice.host.close_tensor x).lower host_level).neg
  exact (b.mono (by pay [])).congr (.all (Eventually.of_forall fun _ => (neg_sub ..).symm))

lemma host_high (h : Halo x) :
    K.g.Sym ⊤ host x (fun _ => soft) 1 :=
  (tensor_sym (test.uncut.nice.host.high (seat_macro h))).cost fun _ => by pay []

lemma ray_germ (h : Halo x) : Ev (realG =ᶠ[𝓝 x] specimen knob) :=
  agrees (safe h)

lemma actual (h : Halo x) :
    K.g.Sym ⊤ realG x (fun _ => Ep.H.val ^ 4) 1 :=
  (tensor_sym (test.uncut.nice.u.high (seat_macro h))).congr (ray_germ h)

lemma ricci (h : Halo x) : K.Negl (ric Lab.physical x) := by
  have d := ((test.uncut.nice.vacuum_high (seat_macro h)).ric offset).bound [] le_top
  have e : Ev (ric Lab.physical x = ric (Gate.physical (specimen knob) offset) x) := by
    evt [ray_germ h] with g
    exact ric_congr (g.mono fun _ a => congrArg (_ • ·) a)
  evrw [e]; exact d

lemma temporal (h : Halo x) : Ev (TemporalAt 2 realG x) := by
  evt [ray_germ h, test.uncut.nice.u.regular] with g r
  exact ⟨(r x).1.smooth.congr g,
    g.mono fun y e => by rw [e]; exact (r y).1.eventually_temporal.self_of_nhds⟩

lemma fields_at (h : Halo x)
    (same : ¬ Ev (realG =ᶠ[𝓝 x] host) → Near x ∧ Ev (|U x| ≤ 7.05 * shutter)) :
    FieldsAt x where
  temporal := temporal h
  size := by
    evrw [(ray_germ h).mono fun g => g.eq_of_nhds]
    exact (U_temporal test.uncut.nice.u x).size
  actual := actual h
  same_small := by
    evrw [(ray_germ h).mono fun g => g.eq_of_nhds]
    exact (tensor_sym (test.uncut.nice.u.low_noise x)).val.trans (by pay [])
  ric := ricci h
  host := host_high h
  same := same

lemma halo_nhds {P : ℋ (X 4 → Prop)} (h : Halo x)
    (k : ∀ y : ℋ (X 4), Halo y → Ev (P y)) : Ev (∀ᶠ y in 𝓝 x, P y) := by
  have a : Ev (∀ y, dist y x < shutter → P y) := by
    rw [Ev.forall_iff]; intro y; rw [Ev.imp_iff]; intro e
    exact k y (halo_change h (by vdom [e]))
  evt [a]
  filter_upwards [Metric.ball_mem_nhds x shutter_pos]
    with y hy using a y hy

lemma host_eq (h : Halo x) :
    Ev ((uDraftOn knob).lab =ᶠ[𝓝 x] gHostOn knob) := by
  obtain ⟨_, r⟩ := Bench.rims_ready.point
  refine halo_nhds h (fun y k => ?_)
  evt [r, tapes.part.extends_host, test.uncut.raw.maps.right, (seat_macro k).1]
    with r a b c
  have d := a ((r.drum_pair (levN 95) (levN 100) (by norm_num)).wedge c)
  rw [Function.comp_apply, b] at d; exact d.symm

lemma host_base : Ev (tube.base =
    ((uLoomOn knob).center cell.center).ambient) :=
  (product valid).drawn.base.mono fun h => h reel.p

lemma host_metric (h : Halo x) :
    Ev (tube.base.metric =ᶠ[𝓝 (x-offset)] fun z => hostRaw (z+offset)) := by
  evt [host_base, offset_eq, host_eq h] with e o g
  have c : Tendsto (· + offset) (𝓝 (x-offset)) (𝓝 x) := by
    simpa [ContinuousAt] using (continuousAt_id (x := x-offset)).add_const offset
  filter_upwards [c.eventually g] with z a
  rw [e]
  change unpack ((uDraftOn knob).lab (z+cell.offset)) = _
  rw [o, a]; rfl

abbrev factor (z : X 4) := Real.exp (-2 * z 0)

lemma offset_time (h : Near x) : Cv ((x-offset) 0) 0 := by
  rw [cv_zero_iff]
  change ¬ ordinary.Dom _ ‖(x-bend) 0‖
  unfold Near at h
  intro b
  vdom [h, Dom.of_ordinary (G := K.g) b]

lemma factor_sym (h : Near x) : ordinary.Sym ⊤ factor (x-offset) (fun _ => 1) 1 := by
  have e := offset_time h
  have d : ordinary.Sym ⊤ (fun y => y 0) (x-offset) (fun _ => 1) 1 :=
    (Drift.id.apply 0).sym e.dom
  exact (((Sym.fixed (-2)).mul d).drift.mono (by dominance only)).exp
    (Cv.dom (e.const_mul (-2)).rexp)

lemma smooth_noise (h : Halo x) {r : ℋ ℝ} (nr : ¬ K.Negl r) :
    K.g.Sym ⊤ (realG - uRaw) x (fun _ => 1) r ∧ K.g.Sym ⊤ (host - hostRaw) x (fun _ => 1) r := by
  have a := seat_macro h
  refine ⟨?_, tensor_sym (Evap.sym (test.uncut.smooth.host_high a) nr)⟩
  refine (tensor_sym (Evap.sym (test.uncut.smooth.u_high a) nr)).congr ?_
  evt [ray_germ h] with g; exact g.sub .rfl

lemma host_air : ClearAir hostRaw :=
  ⟨test.uncut.raw.host.regular, fun x => tensor_sym ((test.uncut.raw.host.low x).lower host_level)⟩

lemma patch_at (h : Near x) : PatchAt x := by
  have m := host_metric (halo_near h)
  have g : ordinary.Sym 3 tube.base.metric (x-offset) (fun _ => 1) 1 :=
    (Sym.translate (host_air.low _)).congr m
  refine ⟨?_, (((factor_sym h).lower le_top).smul g).mono (by vdom), ?_⟩
  · have b : K.g.Sym ⊤ (fun z => tube.base.metric z - host (z + offset)) (x-offset)
        (fun _ => 1) (ℓ ^ 30) := by
      have d : K.g.Sym ⊤ (fun z => -(host - hostRaw) (z + offset)) (x-offset)
          (fun _ => 1) (ℓ ^ 30) := by
        apply Sym.neg; apply Sym.translate
        simpa using (smooth_noise (halo_near h) (r := ℓ ^ 30) (by pay [])).2
      refine d.congr ?_
      evt [m]; filter_upwards [m] with z e
      rw [e, Pi.sub_apply, neg_sub]
    apply ((((factor_sym h).of_ordinary.smul b).cost (fun _ => by pay [])).mono
      (by vdom)).congr
    exact .all (Eventually.of_forall fun _ => (smul_sub ..).symm)
  · obtain ⟨_, r⟩ := test.uncut.raw.host.regular
    evt [r, m, g.uc 2 (by decide), (factor_sym h).uc 2 le_top] with r m d f
    refine TemporalAt.smul ⟨d, m.mono fun y e => ?_⟩ f (Real.exp_pos _)
    rw [e]
    exact (r _).1.eventually_temporal.self_of_nhds

lemma price_eq : Ev (lensPrice label.track = priceH) := (gaugeH_eq port).mono Eq.symm

lemma focus : Focused aim tube fields design approach priceH := by
  have a : Ev (label.txLeg knob.1 = design) := by
    evt []; change design.shift (mark 0) = _; simp [Leg.shift_zero]
  have h := plan.focus
  evrw [price_eq, a] at h
  exact h

lemma orth : Ev (aim.O.tp.mm aim.O = Mat.one 2) := by
  change Ev ((uPlan knob label).focus.O.tp.mm (uPlan knob label).focus.O = Mat.one 2)
  evt [plan.rotation, plan.ann.orth] with r a
  rw [r]; exact a.self_of_nhds

end Run

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
