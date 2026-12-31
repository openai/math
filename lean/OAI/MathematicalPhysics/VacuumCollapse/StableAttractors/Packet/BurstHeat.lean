module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeatDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillMarkDamp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.Meter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.OffsetFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtualAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance

-- internal

/-!
# Estimates on lit geometry

The slots on lit data play exactly with the regular scene; unlike in many
uses of the shell calculus there is no fine tail to charge here.
Consequences include direct wave operator comparison on cold shells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Ep (H K cfg rates hearth)
open Wedge ER Cyl Filter Topology Function

-- begin internal

namespace Heat
open scoped Dominance Epoch EvRW Price VDom

-- Carry the ladder and Fuel (and sometimes finite axes) throughout.

set_option linter.unusedSectionVars false
open Ep Gauge
open Ep.SkeinRoom (Meter)

epoch_bundle Fuel where
  good := station_good
  base := station_bounds
  rates := rates_good
  tapes := tapeBook
  uncut := uncutBook
  edges := rims
  damp := mark_damp
  cool := flat_cool
  flat := flatStation_good
  period := flatStation_period
  virt := virtualFacts
  forward := slowForward
  high := stationSlotsHigh
  data := stationData

attribute [local instance] Fuel.base

variable [Epoch] {n : ℕ} {p : ℋ (X n)} {t R : ℋ ℝ} {pc : ℋ (X n)}
variable {x : ℋ (X 4)}

theorem tapes [Fuel] : TapeBook tuned := Fuel.tapes tuned (.all tuned_norm)
theorem raw [Fuel] : UncutBook tuned := Fuel.uncut tuned (.all tuned_norm)

abbrev Rate (R : ℋ ℝ) := Ev (R ∈ Set.Icc RI RSolver)

variable [Ladder]

theorem ri : Rate RI := .all ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le H.one_lt.le (by price only)⟩

theorem Rate.cap (hr : Rate R) : Ev (1 ≤ R) :=
  hr.mono fun h => (Real.one_le_rpow H.one_lt.le (by price only : 0 ≤ σI)).trans h.1

theorem Rate.one (hr : Rate R) : K.g.Dom (1 : ℋ ℝ) R := Meter.to_R hr.cap

theorem Rate.ne (hr : Rate R) : Ev (R ≠ 0) :=
  hr.cap.mono fun h => (one_pos.trans_le h).ne'

theorem Rate.hi (hr : Rate R) : K.g.Dom R (H.val ^ σSolver) := by
  have h : Ev (R ≤ H.val ^ σSolver) := hr.mono fun a => a.2
  vdom [hr.cap, h]

/-- Keep two extra free shifts (slots, pose, lab metric and data);
this pays for building the aligned operator coefficients too. -/
abbrev stash := chips + 2

theorem Rate.small (hr : Rate R) :
    ¬ K.g.Dom (1 : ℋ ℝ) (faint * R ^ (stash+1)) := by
  intro h
  have hk : stash+1 ≤ Ep.root := by unfold stash chips; price only
  have d : K.g.Dom (R ^ (stash+1)) (R ^ Ep.root) :=
    Dom.of_le (hr.cap.mono fun h => by
      simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_right₀ (h.trans (le_abs_self _)) hk)
  have h := h.trans ((d.trans (hr.hi.pow _)).mul_left faint)
  unfold faint at h
  dominance only [h]

theorem faint_small : K.g.Dom faint 1 := by unfold faint; dominance only

abbrev M (p pc : ℋ (X n)) (R : ℋ ℝ) : Meter n := ⟨⊤, p, pc, R⟩

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preserve this reserve across any faint perturbation. -/
theorem shift {f g : ℋ (X n → E → F)} {u : ℋ E} (hr : Rate R)
    (base : (M p pc R).Pace stash g u)
    (h : (M p pc R).Read (f-g) u faint) :
    (M p pc R).Pace stash f u :=
  base.of_perturb (h.lower le_top) hr.small

theorem supplied {u : ℋ E} {f : ℋ (X n → E → F)} {l}
    (h : (M p pc R).Stock l f u) : Supplied K.g l f p u pc R ⊤ :=
  ⟨fun w hw => (h.clean w hw).view, fun w hw => (h.clean w hw).tame⟩

theorem chips_le : chips ≤ stash := Nat.le_add_right ..

variable [Fuel]

/-! Positions -/

abbrev Near (x : ℋ (X 4)) := Wick (X.tail x)

/-- Eulerian location over regular part's zone. -/
structure Lab (y : ℋ (X 4)) : Prop where
  zone : Ev (chartInv y ∈ Spool.plain.slow.zone)
  inside : Ev (y ∈ tube 1)

theorem focus_near (t : ℋ ℝ) : Near (X.cons t focus) := by
  unfold Near Wick
  simp only [X.tail_cons, sub_self]
  vdom

theorem space (hx : Near x) : ordinary.Dom (X.tail x) 1 := by
  unfold Near Wick at hx
  vdom [hx]

variable {y : ℋ (X 4)}

theorem lab (hx : Near x) (e : Ev (y = chart x)) : Lab y := by
  unfold Near Wick at hx
  constructor
  · have hi := (Fuel.forward.plain.good Fuel.edges).in_zone (x := x)
      (by change ¬ K.g.Dom _ ‖X.tail x - focus‖; vdom [hx])
    evt [hi, e, raw.raw.maps.left] with h e l
    rw [e, show chartInv (chart x) = x from l x]
    exact interior_subset h
  · have h : Ev (‖X.tail x - focus‖ ≤ 0.05) := by vdom [hx]
    evt [h, e, raw.raw.maps.valid] with h e v
    rw [e]
    exact (Source.chart_mem_tube (p := fun t => (uframe t).1) (v _) (by norm_num)).mpr
      (show rad x ≤ 1 by price only [h, rad_sub_focus x])

theorem Lab.space (hy : Lab y) : ordinary.Dom (X.tail y) 1 := by
  apply Dom.of_le
  evt [hy.inside] with h
  exact (norm_le_len _).trans (le_trans h (le_abs_self 1))

/-! Lighting at the hearth -/

theorem lit_base :
    Ev (∀ x, Raw.z (hearth.fr.a x) = X.cons (-1) 0) := by
  evt [Fuel.good] with g
  intro x
  change grad4 (station.par .inner).ell x = _
  rw [g.bg.setup.ell]
  exact scaleTime_grad (hasDerivAt_id' (x 0)).neg

theorem lit_hearth (hr : Rate R) :
    Lit (fun _ => hearth) p t R pc := by
  have a := tapes.part.part_tracks
  refine ⟨hr, .all rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩
  · evt [lit_base, raw.raw.maps.valid, a.slots, a.aligned] with z v s k
    refine Eventually.of_forall fun y => ⟨v _, ?_, s _, k _⟩
    unfold Stage.Glow
    rw [z]
    refine ⟨X.tail_cons .., ?_⟩
    simp only [X.cons_zero, sub_self, zero_mul]
    exact hasDerivAt_const _ _
  all_goals exact Sym.zero.congr (.all (Eventually.of_forall fun _ => sub_self _))

/-! Free reserves for lit stages -/

theorem fee : K.g.Dom (H.val ^ (-0.58 : ℝ)) faint := by unfold faint; dominance only

variable {s : ℋ (X n → Stage)}

theorem retime (h : Lit s p t R pc) {r : ℋ ℝ} (e : Ev (r = t)) : Lit s p r R pc := by
  refine ⟨h.rate, h.anchor, ?_, ?_, ?_, fun hx => ?_, fun hx => ?_⟩ <;> evrw [e]
  · exact h.aligned
  · exact h.slots
  · exact h.amp
  · exact h.g hx
  · exact h.fr hx

/-- Slots from station slots, transitioning through hearth.
This unlocks both chart directions as Stride substitutions on bounded space. -/
theorem slots (h : Lit s p t R pc) : (M p pc R).Pace stash (fun q => (s q).slots) t := by
  have hr : Rate R := h.rate
  refine shift (g := fun _ => hearth.slots) hr
    (shift (g := fun _ => station.slots) hr ?_ ?_) h.slots
  · have le : stash ≤ Station.nearLevel cfg := by
      change Ep.root / 4 + 2 ≤ 65 * Ep.root / 100
      price only
    exact .slow hr.cap ((Fuel.high t).lower le_top)
      ((StationBounds.slots t).lower (Nat.cast_le.mpr le))
  · exact (((tapes.inner hr).slots_close t).mono fee).liftRight

theorem safe (h : Lit s p t R pc) :
    ordinary.Safe {z | Source.Slots.Valid z} ((s p).slots t) := by
  obtain ⟨S, hc, hv, ha⟩ := tapes.part.frame_compact
  have sf : ordinary.Safe S ((s p).slots t).1 := by
    evrw [h.anchor]
    exact .of_compact hc (ha.mono fun h => h t)
  exact (sf.prod (slots h).stock.val.snd.safe).mono (fun _ hz => hv _ hz.1)

abbrev desk (s : ℋ (X n → Stage)) : ℋ (X n → Desk cfg) :=
  fun q => ⟨(s q).fr, (s q).slots⟩

theorem posed (h : Lit s p t R pc) : (M p pc R).Posed stash (desk s) t :=
  ⟨(slots h).clm ((ContinuousLinearMap.fst ..).comp (.fst ..)),
    (safe h).map (f := Source.Slots.pose) continuous_fst.fst.continuousOn (fun _ hz => hz)⟩

/-- The hearth metric is a regular witness. In aligned coordinates use
the close split; in Eulerian variables read through the inverse chart. -/
theorem witness (hr : Rate R) (hy : Lab y) : (M p pc R).Pace stash (fun _ => hearth.g) y := by
  have h := posed (lit_hearth (p := p) (pc := pc) (t := y 0) hr)
  refine (h.psi hy.space).pace (g := fun _ => uPartOn tuned) (y := chartInv y)
    (shift (g := fun _ => stillPart) hr ?_ ?_)
  · have le : stash ≤ 48 * Ep.root / 100 := by
      unfold stash chips; price only
    exact .slow hr.cap (((Fuel.forward.host _).regular hy.zone).lower le_top)
      ((Fuel.forward.part_low _).lower (Nat.cast_le.mpr le))
  · exact ((((tapes.inner hr).host_close _).regular hy.zone).mono fee).liftRight

/-- Lit near the axis: context for the wave estimates. -/
structure Warmth (s : ℋ (X n → Stage)) (p : ℋ (X n)) (x : ℋ (X 4))
    (pc : ℋ (X n)) (R : ℋ ℝ) : Prop where
  lit : Lit s p (x 0) R pc
  near : Near x

namespace Warmth
open Wave
variable (w : Warmth s p x pc R)
include w

theorem match_chart : Ev ((s p).chart x = chart (X.cons (x 0) (X.tail x))) :=
  w.lit.anchor.mono fun e => by rw [e, X.cons_tail]; rfl

theorem loc : Lab ((s p).chart x) :=
  lab w.near (by simpa only [X.cons_tail] using w.match_chart)

theorem metric : (M p pc R).Stock stash (fun q => (s q).g) ((s p).chart x) := by
  refine (shift w.lit.rate (witness w.lit.rate w.loc) ?_).stock
  change K.g.Sym ⊤ _ (p, (s p).chart x) _ _
  evrw [w.match_chart]
  exact w.lit.g w.near

theorem data : (M p pc R).Stock stash (fun q => (s q).fr.data) ((s p).chart x) := by
  have d := Fuel.data ((s p).chart x) w.loc.inside
  refine (shift (g := fun _ => hearth.fr.data) w.lit.rate
    (.slow (Rate.cap w.lit.rate) (d.of_ordinary.lower le_top) (d.lower le_top)) ?_).stock
  change K.g.Sym ⊤ _ (p, (s p).chart x) _ _
  evrw [w.match_chart]
  exact w.lit.fr w.near

theorem safe :
    ordinary.Safe {g | Temporal (unpack g)} ((s p).g ((s p).chart x)) := by
  obtain ⟨C, hc⟩ := tapes.part.temporal
  have b : ordinary.Safe Set.univ ((s p).g ((s p).chart x)) := w.metric.val.safe
  refine Safe.preimage b continuous_unpack
    ((Safe.of_compact (isCompact_temporal 3 C) ?_).mono (fun _ h => h.1))
  evt [w.loc.zone, hc, w.lit.anchor] with hz h a
  rw [a] at hz ⊢
  exact h _ hz

theorem input : (M p pc R).Stock chips (fun q => (s q).input) ((s p).chart x) := by
  apply Watch.Stock.pi
  intro j
  cases j with
  | g i => exact (w.metric.lower chips_le).apply i
  | p k i => exact ((w.metric.mobile.pd k).lower (Nat.le_succ _)).apply i
  | q k l i => exact ((w.metric.mobile.pd l).mobile.pd k).apply i
  | data i => exact (w.data.lower chips_le).apply i

theorem input_safe :
    ordinary.Safe Desk.temporalRegion ((s p).input ((s p).chart x)) :=
  Desk.safe_input w.input.val.safe w.safe

theorem desk_pose :
    Desk.Posed ((M p pc R).watch x) stash (fun z => desk s z.1) Prod.snd :=
  (posed w.lit).desk (space w.near)

theorem stride : (M p pc R).Stride stash (fun q => (s q).chart) x :=
  (posed w.lit).phi (space w.near)

theorem wave : (M p pc R).Stock chips (fun q => (s q).aligned) x := by
  have i := (w.stride.lower chips_le).stock w.input
  have j := w.desk_pose.invChange
  exact (i.prodMk j).smooth Desk.open_dock Desk.smooth_e
    (w.input_safe.prod j.val.safe)

theorem g : (M p pc R).Stock chips (fun q => (s q).g ∘ (s q).chart) x :=
  (w.stride.stock w.metric).lower chips_le

theorem aligned :
    Ev (∀ᶠ z in 𝓝 (p, x), Desk.Aligned (desk s z.1) z.2) :=
  (w.desk_pose.lower (Nat.le_add_left ..)).aligned

theorem good_germ :
    Ev (∀ᶠ z in 𝓝 (p, x), Temporal (unpack ((s z.1).g ((s z.1).chart z.2)))) := by
  evt [w.g.val.view.uc.continuous, w.safe.mem] with c h
  exact c.eventually (Desk.open_temporal.mem_nhds h)

theorem spot : WarmSpot s p R pc x := by
  refine ⟨supplied (w.metric.lower chips_le), supplied (w.data.lower chips_le),
    w.input_safe, w.input.val.view, w.wave.val.view, ?_⟩
  evt [w.good_germ, w.aligned] with h a
  filter_upwards [h, a] with z hz az
  intro u hu
  rw [(s z.1).fr.linF_eq_acc hz hu]
  exact (Wave.LinearEq.acc_align ((s z.1).fr.eWave _) hu az.phi az.det az.time).symm

theorem geom : (M p pc R).Stock chips (fun q => (s q).geom) x :=
  (w.g.prodMk w.desk_pose.change).fixed Desk.smooth_g

theorem geom_safe : ordinary.Safe {m | Temporal m} ((s p).geom x) :=
  (w.desk_pose.lower (Nat.le_add_left ..)).safe_g w.safe

theorem geom_good :
    Ev (∀ᶠ z in 𝓝 (p, x), Temporal ((s z.1).geom z.2)) := by
  evt [w.good_germ, w.aligned] with h a
  filter_upwards [h, a] with z hz az using (Desk.temporal_g hz az.time az.det :)

theorem principal :
    Ev (∀ᶠ z in 𝓝 (p, x), ((s z.1).aligned z.2).p = wpOf ((s z.1).geom z.2)) := by
  evt [w.good_germ, w.aligned] with h a
  filter_upwards [h, a] with z hz az using wpOf_invChange hz az.time az.det

end Warmth

/-! Chart conclusions. At bounded spatial positions we have Stride.
Everywhere else we only need regularity. -/

theorem shines_of {f : ℋ (X n → X 4 → X 4)}
    (hf : (M p pc R).Stride stash f x) (hb : ordinary.Dom (X.tail (f p x)) 1) :
    Shines f p x pc R :=
  ⟨hb, hf.drift, supplied (Desk.mobile_jac (hf.mobile.lower (Nat.le_succ _)))⟩

theorem shines (h : Lit s p (x 0) R pc) (hx : ordinary.Dom (X.tail x) 1) :
    Shines (fun q => (s q).chart) p x pc R ∧ Shines (fun q => (s q).back) p x pc R := by
  have g := posed h
  refine ⟨shines_of (g.phi hx) ?_, shines_of (g.psi hx) ?_⟩
  · exact (g.tail_pace hx _ fun _ v => v.smooth_fwd).bounded
  · exact (g.tail_pace hx _ fun _ v => v.smooth_back).bounded

theorem chart_reg (h : Lit s p (x 0) R pc)
    (a : Source.Pose cfg → X 3 → X 3)
    (ha : ∀ z, z.Valid → ∀ y, CAt ⊤ (uncurry a) (z, y)) :
    UCAt ⊤ (uncurry fun q y => X.cons (y 0) (a ((desk s q).pose (y 0)) (X.tail y))) (p, x) := by
  intro k hk
  have g := posed h
  have t := Meter.time_stride (n := stash) (x := x) g.pose.cap
  evt [t.drift.uc k hk, (t.pace g.pose).drift.uc k hk, g.safe.mem] with ht hp hv
  have v := ((ha _ hv _).lower hk).comp (p, x)
    (hp.prodMk (X.contDiff_tail.contDiffAt.comp _ contDiffAt_snd))
  exact X.contDiff_cons.contDiffAt.comp _ (ht.prodMk v)

/-! Axis law and hot-stage conclusions. -/

theorem mu {r : Stage} {t : ℝ} (g : r.Glow t)
    (hd : CAt 1 r.chart (X.cons t focus)) :
    r.conductor.mu t = -1 - Raw.z (r.fr.a (r.chart (X.cons t focus))) 0 := by
  have du : DifferentiableAt ℝ (fun t => X.cons t focus) t :=
    (X.differentiable_cons _).comp _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have h : DifferentiableAt ℝ r.conductor.event t :=
    (hd.diff le_rfl).comp (f := fun t => X.cons t focus) _ du
  have e : deriv r.conductor.event t 0 = 1 :=
    ((.proj 0 : X 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
      h.hasDerivAt).unique (hasDerivAt_id t)
  let z := Raw.z (r.fr.a (r.chart (X.cons t focus)))
  change -1 - z ⬝ᵥ deriv r.conductor.event t = -1 - z 0
  rw [X.dot_tail, show X.tail z = 0 from g.1, e, mul_one, zero_dotProduct, add_zero]

abbrev axisPoint (z : X n × ℝ) := (z.1, X.cons z.2 focus)

theorem fits_axis (p : ℋ (X n)) (t : ℋ ℝ) (pc : ℋ (X n)) (R : ℋ ℝ) :
    K.g.Fits ⊤ axisPoint (p, t) (M p pc R).cost (M p pc R).cost :=
  .prodMk .fst_proj (.xcons .snd_proj (.const focus))

theorem hot_axis (h : Lit s p t R pc) : Warmth s p (X.cons t focus) pc R :=
  ⟨h, focus_near _⟩

theorem uc {u : ℋ E} {l} {f : ℋ (X n → E → F)}
    (hf : (M p pc R).Stock l f u) : UCAt ⊤ (uncurry f) (p, u) := hf.val.view.uc

/-- Exact conductor law through a germ at the time; uses temporal margins
and regularity from the supply argument, and amplitude law in `Glow`. -/
theorem play (h : Lit s p t R pc) :
    Ev (∀ᶠ z in 𝓝 (p, t), (s z.1).conductor.Plays z.2) := by
  have w := hot_axis h
  have g := Shell.ev_slice (uc w.metric) (cfg.arity + 1) le_top
  have d := Shell.ev_slice (uc w.data) (cfg.arity + 1) le_top
  have c := w.stride.drift.uc
  have a := (fits_axis p t pc R).uc.continuous
  evt [w.good_germ, h.aligned, g, d, a, c.continuous, Shell.ev_slice c 1 le_top]
    with T eq G D A B reg
  have e := continuousAt_fst.prodMk (B.comp (x := (p, t)) (f := axisPoint) A)
  filter_upwards [eq, A.eventually T, e.eventually G, e.eventually D, A.eventually reg]
    with z eq tz gz dz cz
  refine ⟨⟨Fuel.rates, eq.1, tz, ?_, ?_⟩, eq.2.2.1, ?_⟩
  · rw [← Nat.cast_add_one]; exact gz
  · rw [← Nat.cast_add_one]; exact dz
  · rw [mu eq.2.1 cz]
    exact eq.2.1.2

theorem hot (h : Lit s p t R pc) : Hot s p t R pc where
  safe := safe h
  slots := supplied ((slots h).stock.lower chips_le)
  amp := (((h.amp.mono faint_small).add (Sym.const (Dom.const 1))).congr
    (.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)))
  axis := Fits.postSym (fits_axis p t pc R) (hot_axis h).g.val.view
  plays := play h
  spot e hx := Warmth.spot ⟨retime h e, hx⟩
  chart e := chart_reg (retime h e) _ fun _ v => v.smooth_fwd
  back e := chart_reg (retime h e) _ fun _ v => v.smooth_back
  shines e := shines (retime h e)

/-! On a cold shell at a lit time, the aligned wave passes the comparison
tests by our near-axis estimates along the chord and exact alignment.
Unlike in Shell.Cribs we allow varying amplitude law here; unlike for a
fine background in those estimates we need just one, regular metric. -/

theorem spare : cfg.N+2 ≤ chips := by
  change Epoch.num alpha_stage + 2 ≤ Ep.root / 4
  price only

theorem one : 1 ≤ chips := le_trans (by omega) spare

theorem lift_regular {l} {f : ℋ (X n → X 4 → F)} {c : ℋ ℝ} (hr : Rate R)
    (h : ∀ y, (braise p pc c x).On y → (M p pc R).Stock l f y) :
    (braise p pc c x).Regular l f 1 := by
  refine ⟨fun y hy => (uc (h y hy)).lower le_top, fun y hy w hw =>
    ((supplied (h y hy)).sym _ (by simpa)).cost ?_⟩
  rintro (i|i)
  · change K.g.Dom (pc i) (H.val * pc i)
    simpa using (Scale.one_dom (P := K.g) H).mul_right (pc i)
  · change K.g.Dom R H.val
    exact hr.hi.trans (by dominance only)

variable {c : ℋ ℝ}

structure Cold (s : ℋ (X n → Stage)) (p : ℋ (X n)) (pc : ℋ (X n)) (R c : ℋ ℝ)
    (x : ℋ (X 4)) : Prop where
  lit : Lit s p (x 0) R pc
  ok : (braise p pc c x).Ok
  cold : ¬ (braise p pc c x).Warm

namespace Cold
variable (h : Cold s p pc R c x)
include h

theorem near (hy : (braise p pc c x).On y) : Near y := by
  have a := h.ok.cold hy h.cold
  change ¬ K.g.Dom (1 : ℋ ℝ) (dist y (X.cons (x 0) focus)) at a
  have b := Ev.all (X.norm_tail_le (y - X.cons (x 0) focus))
  simp only [X.tail_sub, X.tail_cons] at b
  unfold Near Wick
  vdom [a, b]

theorem warm (hy : (braise p pc c x).On y) : Warmth s p y pc R :=
  ⟨retime h.lit hy.time, h.near hy⟩

omit h in
theorem pays {T : Shell n} (hok : T.Ok) :
    T.G.Dom (1 * T.d ^ αs T.b 0) T.gain := by
  unfold Shell.gain shellGain
  dominance! only [hok.depth, hok.base_pos, T.d_pos]

theorem wave :
    (braise p pc c x).WaveInput (fun q => (s q).geom) (fun q => (s q).geom)
      (fun q => (s q).aligned) (fun q => (s q).pole) := by
  let T := braise p pc c x
  have main : T.Main (fun q => (s q).geom) :=
    ⟨lift_regular h.lit.rate (fun _ hy => (h.warm hy).geom.lower spare),
     fun _ hy => ⟨(h.warm hy).geom_good, (h.warm hy).geom_safe.dom_of_continuousOn
       (fun _ ht => (Temporal.temporalSize_cont ht).continuousWithinAt)⟩,
     T.aligns_of_eventually (h.lit.aligned.mono fun a => a.mono fun _ b => b.2.2.2)⟩
  have reg : T.Regular 1 (fun q y => ((s q).aligned y).low) 1 :=
    lift_regular h.lit.rate fun _ hy =>
      ((h.warm hy).wave.lower one).clm (.snd ℝ _ _)
  refine ⟨main.input _, (h.warm T.on_y).principal, ?_, reg.time,
    (reg.advance h.ok).mono (pays h.ok)⟩
  evt [(hot_axis h.lit).principal, (fits_axis p (x 0) pc R).uc.continuous] with e a
  exact a.eventually e

theorem lab_width :
    K.g.Drift ⊤ (uncurry (fun q => (s q).lab c)) (p, x) (M p pc R).cost R⁻¹ := by
  -- Here run map_fits with cap R rather than H.
  let T := { braise p pc c x with R := R, cap := fun _ => R }
  have ok : T.Ok := ⟨h.ok.rates, h.ok.depth, h.ok.position, Rate.one h.lit.rate,
    fun _ => Dom.refl⟩
  exact (h.warm (Shell.on_y _)).stride.drift.comp
    (f := fun z : X n × X 4 => (z.1, T.map z.2))
    (.prodMk .fst_proj (ok.map_fits.comp (f := Prod.snd) (x := (p, x)) .snd_proj))

theorem inv_width :
    K.g.Drift ⊤ (uncurry fun q => (s q).labInv c) (p, (s p).lab c x)
      (M p pc R).cost ((depth rates c (x 0))⁻¹ * R⁻¹) := by
  let y : ℋ (X 4) := (s p).lab c x
  have hs : ordinary.Dom (X.tail y) 1 := (h.warm (Shell.on_y _)).loc.space
  have b := (shines (x := y) h.lit hs).2
  have hr : Rate R := h.lit.rate
  let d : ℋ ℝ := depth rates c (x 0)
  have a : K.g.Fits ⊤ (uncom focus rates c) ((s p).back y) (fun _ => R) (fun _ => R*d) :=
    uncom_fits_flat (fun i => Set.Ioc_subset_Icc_self (Fuel.rates.weights.wt_mem i))
      (fun i => ((b.space.sub (.const focus)).clm (Axes.coord i)).of_ordinary)
      h.ok.depth hr.one (by simpa using! h.ok.depth.mul_left R) (fun _ => Dom.refl)
  have g := a.comp (f := uncurry fun q => (s q).back) (x := (p, y)) b.drift.fits_inv
  simpa only [mul_inv_rev] using!
    g.drift (hr.ne.mono fun h => mul_ne_zero h (depth_pos ..).ne')

theorem inv_jac :
    K.g.Sym ⊤ (uncurry fun q => jac ((s q).labInv c) ∘ (s q).lab c)
      (p, x) (M p pc R).cost (depth rates c (x 0))⁻¹ := by
  let y : ℋ (X 4) := (s p).lab c x
  let d : ℋ ℝ := (depth rates c (x 0))⁻¹
  have f := h.inv_width
  have j : K.g.Sym ⊤ (uncurry fun q => jac ((s q).labInv c)) (p, y) (M p pc R).cost d := by
    refine Sym.pi fun i => Sym.pi fun r => ((f.pd_fiber (M := ⊤) r le_top).apply i).mono ?_
    change K.g.Dom (d * R⁻¹ * R) d
    exact Dom.of_le ((Rate.ne h.lit.rate).mono fun a => by simp [a])
  exact Fits.postSym (Shell.fits_fst.prodMk h.lab_width.fits_inv) j

end Cold

theorem braised (h : Lit s p (x 0) R pc) (hx : K.Bd 0 (X.tail x))
    (hd : ¬ K.Lo 0 (depth rates c (x 0))) : Braised s p R pc c x := by
  have b : Cold s p pc R c x :=
    ⟨h, ⟨Fuel.rates,
      show K.g.Dom (depth rates c (x 0)) 1 by vdom [hd],
      show K.g.Dom (X.tail x) 1 by vdom [hx],
      H.one_dom, fun _ => Dom.refl⟩,
     show ¬ K.g.Dom (1 : ℋ ℝ) (depth rates c (x 0)) by vdom [hd]⟩
  refine ⟨b.ok, b.wave, b.inv_jac, b.lab_width, b.near (Shell.on_y _), b.inv_width, ?_⟩
  let T := braise p pc c x
  have r : T.Regular 1 (fun q => (s q).g ∘ (s q).chart) 1 :=
    lift_regular h.rate fun _ hy => (b.warm hy).g.lower one
  exact r.advance b.ok

/-! Safety and damping exactly on the axis. -/

abbrev event (t : ℋ ℝ) : ℋ (X 4) := hearth.chart (X.cons t focus)

theorem test (t : ℋ ℝ) : Lit (n := 0) (fun _ => hearth) 0 t RI 0 := lit_hearth ri

theorem inside (t : ℋ ℝ) : Ev (event t ∈ tube 1) :=
  (hot_axis (test t)).loc.inside

theorem first : 1 ≤ kHost := by unfold kHost; price only

theorem low (t : ℋ ℝ) : ordinary.Sym (1 : ℕ) hearth.g (event t) 1 1 :=
  (tapes.part.low_lab (hot_axis (test t)).loc.zone).lower (Nat.cast_le.mpr first)

/-- Transfer closeness to station from the host via axial tape agreement. -/
theorem event_zero (t : ℋ ℝ) :
    Cv (tape 1 (hearth.g - station.g .inner) (event t)) 0 := by
  let x : ℋ (X 4) := event t
  have q : 1 ≤ stationLevel .inner := by
    change 1 ≤ 65 * Ep.root / 100; price only
  have hs := (StationBounds.g .inner x (inside t)).uc 1 (Nat.cast_le.mpr q)
  have i := (raw.raw.host.close_tube x (inside t)).lower (Nat.cast_le.mpr first)
  have d : K.g.Dom (tape 1 (hearth.g - station.g .inner) x) (H.val ^ (-0.55 : ℝ)) := by
    refine (i.tape_difference hs).congr ?_
    evt [hs, tapes.part.axis_tape, (low t).uc 1 le_rfl] with s e h
    refine Eq.trans (congrArg (· - _) (congrArg (fun a => Tape.trunc a first) (e t))) ?_
    exact (tape_sub h s).symm
  change Cv (tape 1 _ x) _
  rw [cv_zero_iff]
  dominance only [d]

theorem event_damp (t : ℋ ℝ) :
    Ev (hearth.fr.Damped hearth.g (flatDamp .inner) (event t)) := by
  obtain ⟨δ, pos, h⟩ := Fuel.damp
  have d : K.g.Dom (event t - station.orbit.ray t) (H.val ^ (-0.55 : ℝ)) :=
    (raw.raw.maps.close_chart (X.cons t focus)).val
  have le : Ev (dist (event t) (station.orbit.ray t) ≤ δ) := by
    vdom [d, pos]
  exact h (event t) ((inside t).and le) _
    ((low t).uc 1 le_rfl) (event_zero t) _ (.all rfl)

/-- The flat norm pair is compact positive definite in the chamber. -/
theorem norm_safe (t : ℋ ℝ) :
    ordinary.Safe {b : Norms | Mat.PosDef (unpack b.1) ∧ Mat.PosDef (unpack b.2)}
      (flatDamp .inner (event t)) := by
  have pos : 0 < Δ := Fuel.period ▸ Fuel.flat.bg.geometry.geo.pos
  obtain ⟨im, sub⟩ := Fuel.cool.compact pos .inner
  exact (Safe.of_compact im ((inside t).mono fun ht =>
    Set.mem_image_of_mem _ ht)).mono sub

theorem plays : Ev (∀ t, hearth.conductor.Plays t) :=
  Ev.forall_iff.mpr fun t =>
    (play (test t)).mono fun h => h.self_of_nhds

theorem safety (t : ℋ ℝ) :
    Source.Conductor.Safety ordinary hearth.conductor (flatDamp .inner) t := by
  have grad : ordinary.Dom (grad4 hearth.g (event t)) 1 :=
    Dom.pi fun i => (low t).bound_one [i] le_rfl
  refine ⟨?_, (hot_axis (test t)).safe, norm_safe t, grad.safe_univ_ord,
    (StationBounds.aux _ _ (inside t)).val.safe_univ_ord⟩
  exact (safe (test t)).map continuous_fst.continuousOn (fun _ h => h)

theorem mu_zero (t : ℋ ℝ) : Ev (hearth.conductor.mu t = 0) := by
  -- velocity law and unit amplitude
  evt [plays] with h
  have a : HasDerivAt (fun _ => (1 : ℝ)) (hearth.conductor.mu t * 1) t := (h t).amp
  simpa using a.unique (hasDerivAt_const _ _)

theorem secure {s t : ℋ ℝ} (hle : Ev (s ≤ t)) :
    Source.Conductor.Secure ordinary hearth.conductor (flatDamp .inner) s t where
  le := hle
  runs := plays.mono fun h _ _ => Source.Conductor.runs_of_plays (Eventually.of_forall h)
  damped := Ev.forall_iff.mpr fun u => by
    evt [event_damp u, inside u] with hd hu
    exact fun _ => ⟨hd, (Fuel.cool.smooth _ _ hu).lower le_top⟩
  safe := fun u _ => safety u

/-! Lighting by virtual alignment, and assembly. -/

theorem wick_lab {z : ℋ (X 3)} (t : ℋ ℝ) (hz : Wick z) : Lab (chart (X.cons t z)) :=
  lab (by simpa only [Near, X.tail_cons] using hz) (.all rfl)

theorem trim_faint : K.g.Dom trimOut faint := by
  unfold trimOut faint
  dominance only

theorem stage_eq {s t : Stage} (h : s.fr = t.fr) (g : s.g = t.g)
    (d : s.slots = t.slots) (a : s.amp = t.amp) : s = t := by
  cases s; cases t; simp_all

-- Lighting on virtual stages: the estimates are designed as direct corollaries
-- of the virtual estimates, using the trimmed tuned data exactly at plot center.

theorem done : Kiln where
  hearth_lit _ _ _ _ := lit_hearth
  hot := hot
  braised := braised
  virtual {S n p pc s t d B start b} ok hr plot N ht at_p e ea glow a := by
    have V := Fuel.virt.virtual ok plot N
    have center : Ev ((d p).trim.slots = hearth.slots ∧ (d p).piece (B p) = hearth.g) := by
      evt [at_p, tapes.part.trim] with v h
      rw [v.1, v.2, h, Draft.piece, Draft.trimPart_fixed h]
      exact ⟨rfl, rfl⟩
    refine ⟨hr, ?_, ?_, ?_, a, ?_, ?_⟩
    · evt [N.center, e, ea, center] with n e ea c
      refine stage_eq n.2 ?_ ?_ ea
      · rw [(e _).1, Draft.virtualLab, n.1, add_zero]
        exact c.2
      · rw [(e _).2, n.1, n.2, Draft.virtual_zero, c.1]
    · evt [glow, V.germ, ht, e] with g v ht e
      filter_upwards [g, v t ht] with z gz hz
      unfold Stage.Aligned Stage.chart
      rw [(e _).1, (e _).2]
      exact ⟨hz.1.valid, gz, hz.2.1, hz.2.2.1⟩
    · refine ((V.slot_dev t ht).mono trim_faint).congr ?_
      evt [e, center] with e c
      exact Eventually.of_forall fun z => by simp only [uncurry, (e _).2, c.1]
    · intro z hz
      have hy := wick_lab t hz
      refine ((V.lab_dev _ ?_).mono trim_faint).congr ?_
      · evt [at_p, hy.zone] with v h
        rw [v.1]
        exact h
      · evt [e, center] with e c
        exact Eventually.of_forall fun y => by simp only [uncurry, (e _).1, c.2]
    · intro z hz
      exact (N.setting _ (wick_lab t hz).inside).mono (by unfold faint; dominance only)

end Heat

-- end internal

public section

theorem kiln : Usually Kiln := /-impl-/ by
  refine (ladder.and Heat.Fuel.usually).mono ?_
  rintro _ ⟨l, f⟩
  exact Heat.done

/-- The regular hearth inherits axial damping. -/
theorem hearth_secure :
    Usually (Ev (∀ t, hearth.conductor.mu t = 0) ∧
      ∃ n : ℋ (X 4 → Norms), ∀ s t : ℋ ℝ, Ev (s ≤ t) →
        Source.Conductor.Secure ordinary hearth.conductor n s t) := /-impl-/ by
  refine (ladder.and Heat.Fuel.usually).mono ?_
  rintro _ ⟨l, f⟩
  exact ⟨Ev.forall_iff.mpr Heat.mu_zero, _, fun _ _ => Heat.secure⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
