module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensRoad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensPlumbing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensViewing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneFree
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitMatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings

/-!
# Caustic-free ducts from the lens estimates

Duct theorem `built_now` at epoch zero. Recipe `frame` in Plumbing.

* Timetable: supports of gate and lens contributions to the clock;
  price ranges.
* Launch and arrival estimates (free flights from gates).
* Splicing: prepend a clear flight to an observation in adapted clock.
* Wire cut platforms; end of line; along intermediate leg.
* Full schedule, handling special prices and gates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Plant

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

noncomputable section

-- The internal estimates in this file are made in a running experiment;
-- include that context (and the exponent ladder explicitly for price
-- tactics), even when not all ingredients are needed.

set_option linter.unusedSectionVars false
open scoped Accelerate

open Ep Filter Topology Gauge

open scoped Dominance Epoch EvRW VDom
open Kit

epoch_bundle Running where
  view := Viewing.usually
  gates := gatePatches
  free := freeStems
  plans := txMatches
  plan_ok := designed

attribute [local instance] Running.view Running.gates Running.free Running.plans Running.plan_ok

section
open StableAttractors.Extensions
open scoped Est Price
variable [Epoch]

/-! ### Timetable: the tuned wire, cuts and clocks

Work on route `p` (birth epoch 0), cylinder time `t`.
`Dock` is a port (can also be a receiving port; we also want
some estimates at other epochs for the destination), `Link`
is an outgoing wired port, `Step` a leg of such a wire. Use
the clock `civil p` across the whole route. Near the two gates
it gives the blend `face` (gate to cylinder clock); elsewhere
within each leg it gives exactly that leg's clock. For unwired
ports just the blend for the birth gate.
-/

abbrev Dock (p : ℋ Port) := Ev (board.HasPort p)

abbrev Link (p : ℋ Port) := Ev (board.IsWire p)

structure Step (p : ℋ Port) (j : ℋ ℕ) : Prop where
  link : Link p
  valid : Ev (j < (W p).n)

def Here [Cur] (p : Port) (j : ℕ) :=
  Set.Icc ((W p).cut j) ((W p).cut (j+1))

variable [Running] [Ladder] {p : ℋ Port} {j k : ℋ ℕ} {t : ℋ ℝ} {x : ℋ (X 4)}

namespace Dock
variable (d : Dock p)
include d

lemma time (i : ℋ ℤ) : Ev ((sillAt p.gate i).time = gateTime + mark i) :=
  (FreeStems.good i d).time.mono fun a => a.2

lemma birth : Ev ((gate p).time = gateTime) := by
  simpa only [mark_zero, add_zero] using! d.time 0

lemma gap (i : ℋ ℤ) :
    Ev ((sillAt p.gate i).time < (Cast.stem p i).stop 50) ∧
    K.Lo 0 ((Cast.stem p i).stop 50 - (sillAt p.gate i).time) := by
  evrw [(FreeStems.good i d).time.mono fun a => a.1]
  obtain ⟨C, g⟩ := Bench.kit.atlas
  have pos : 0 < C := Ev.const_iff.mp (g.mono fun g => g.pos)
  have e : Ev ((Cast.stem p i).u + C⁻¹ ≤ (Cast.stem p i).stop 50) := by
    evt [g, d]
    exact ((g.flight (c := Cast.stem p i) d).exit ⟨by norm_num, by norm_num⟩).start
  constructor <;> vdom [e, inv_pos.mpr pos]

end Dock

namespace Link
variable (w : Link p)
include w

lemma dock : Dock p := w.mono fun h => .inr h.1

lemma arrives : Ev (board.HasIn (board.dst p)) := by
  evt [w, board_wf] with w f
  exact f.target _ w

lemma dest : Dock (board.dst p) := w.arrives.mono Or.inl

lemma not_dst : Ev (¬ board.HasOut (board.dst p)) := by
  evt [w.arrives, board_wf] with h f
  exact f.separate _ h

lemma regular_dst : Ev (board.Regular (board.dst p)) :=
  (w.arrives.and board_wf).mono fun h => h.1.regular h.2

lemma regular : Ev (board.Regular p) := w.mono fun h => h.regular

lemma trial : TxTrial tuned.1 p :=
  TxTrials.trial (Test.norm (.all tuned_norm)) w

lemma stride : TxStride p (W p) := w.trial.stride

lemma ok : Ev ((W p).Ok stationI) := w.stride.ok

lemma start : Ev ((W p).cut 0 = (gate p).time) := by
  evrw [w.dock.birth]; exact w.stride.start

lemma finish : Ev ((W p).cut (W p).n = (dst p).time) := by
  unfold dst
  evrw [w.dest.time (board.shift p)]
  exact w.stride.stop

lemma cover (a : Ev ((gate p).time ≤ t)) (b : Ev (t ≤ (dst p).time)) :
    ∃ j : ℋ ℕ, Step p j ∧ Ev (t ∈ Here p j) := by
  have h : Ev (∃ j < (W p).n, t ∈ Here p j) := by
    evt [w.ok, w.start, w.finish, a, b] with o s f a b
    obtain ⟨j, d, r⟩ := o.covers (t := t) ⟨by rwa [s], by rwa [f]⟩
    rw [Wire.start d, o.stop _ d] at r
    exact ⟨j, d, r⟩
  obtain ⟨j, d⟩ := Ev.exists_iff.mp h
  obtain ⟨m, t⟩ := Ev.and_iff.mp d
  exact ⟨_, ⟨w, m⟩, t⟩

end Link

namespace Step
variable (s : Step p j)
include s

lemma slot : Slot p j := Slot.mk s.link s.valid

lemma start : Ev (((W p).leg j).start = (W p).cut j) :=
  s.valid.mono fun h => Wire.start h

lemma stop : Ev (((W p).leg j).stop = (W p).cut (j+1)) := by
  evt [s.valid, s.link.ok] with v o; exact o.stop _ v

lemma ok : Ev (((W p).leg j).Ok stationI) := by
  evt [s.valid, s.link.ok] with v o; exact o.ok _ v

lemma started : Ev ((gate p).time ≤ (W p).cut j) := by
  evrw [←s.link.start]
  evt [s.valid, s.link.ok] with v o
  exact o.cut_le (Nat.zero_le _) v.le

lemma ends : Ev ((W p).cut (j+1) ≤ (dst p).time) := by
  evrw [←s.link.finish]
  evt [s.valid, s.link.ok] with v o
  exact o.cut_le v le_rfl

/-- Power-near bend time implies strictly within this leg and away
from both gate epochs, since each side of a leg has length with
subpower inverse. -/
lemma middle (h : ¬ K.Lo 0 (t - ((W p).leg j).t)) :
    Ev (t ∈ Set.Ioo ((W p).cut j) ((W p).cut (j+1))) ∧
    K.Lo 0 (t - (gate p).time) ∧
    K.Lo 0 (t - (dst p).time) := by
  let := Lens.atlas p j
  have m₁ : K.Lo 0 (((W p).leg j).t - ((W p).leg j).start) :=
    s.slot.ready.span1
  have m₂ : K.Lo 0 (((W p).leg j).stop - ((W p).leg j).t) :=
    s.slot.ready.span2
  have d₁ := s.ok.mono fun a => a.lt₁
  have d₂ := s.ok.mono fun a => a.lt₂
  refine ⟨Ev.and_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    vdom [h, d₁, d₂, m₁, m₂, s.start, s.stop, s.started, s.ends]

lemma flat (m : K.Lo 0 (x 0 - ((W p).leg j).t)) :
    Ev (localClock p j =ᶠ[𝓝 x] fun y => y 0) := by
  let := Lens.atlas p j
  have := s.slot.ready
  exact Lab.clock_flat m

lemma unique (u : Step p k) (t' : Ev (t ∈ Here p j))
    (near : ¬ K.Lo 0 (t - ((W p).leg k).t)) :
    Ev (k = j) := by
  evt [(u.middle near).1, t', s.link.ok, s.valid, u.valid] with a b o v d
  rcases lt_trichotomy k j with e | e | e
  · exact False.elim (not_lt_of_ge ((o.cut_le e v.le).trans b.1) a.2)
  · exact e
  · exact False.elim (not_lt_of_ge (b.2.trans (o.cut_le e d.le)) a.1)

end Step

lemma Link.span (w : Link p) :
    Ev ((gate p).time < (dst p).time) ∧
    K.Lo 0 ((dst p).time - (gate p).time) := by
  have s : Step p 0 := ⟨w, w.ok.mono fun o => o.pos⟩
  obtain ⟨h, m, _⟩ := s.middle (t := ((W p).leg 0).t) (by vdom)
  constructor <;> vdom [m, s.started, s.ends, h.mono fun a => a.1, h.mono fun a => a.2]

lemma Link.silent (w : Link p) {I : ℋ (Finset ℕ)} (d : Ev (I ⊆ Finset.range (W p).n))
    (h : ∀ k : ℋ ℕ, Step p k → Ev (k ∈ I) → K.Lo 0 (x 0 - ((W p).leg k).t)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ k ∈ I, localClock p k y - y 0 = 0) := by
  simp only [eventually_all_finset]
  refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun a => ?_
  have s : Step p k := ⟨w, (d.and a).mono fun b => Finset.mem_range.mp (b.1 b.2)⟩
  evt [s.flat (h k s a)] with e
  exact e.mono fun _ => sub_eq_zero.mpr

lemma Link.flat (w : Link p)
    (h : ∀ k : ℋ ℕ, Step p k → K.Lo 0 (x 0 - ((W p).leg k).t)) :
    Ev (localSum p =ᶠ[𝓝 x] fun _ => 0) := by
  evt [w.silent (.all (fun e => e)) (fun k s _ => h k s)] with e
  exact e.mono fun _ => Finset.sum_eq_zero

lemma Step.sum (s : Step p j) (t : Ev (x 0 ∈ Here p j)) :
    Ev (localSum p =ᶠ[𝓝 x] fun y => localClock p j y - y 0) := by
  have h := s.link.silent (.all (fun e => Finset.erase_subset j _ e)) (x := x)
    (fun k u e => by
      by_contra a
      exact (Ev.not_iff.mp (e.mono fun a => (Finset.mem_erase.mp a).1)) (s.unique u t a))
  evt [s.valid, h] with v h
  exact h.mono fun _ a => Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr v)
    (fun k m d => a k (Finset.mem_erase.mpr ⟨d, m⟩))

variable {g : ℋ Sill}

lemma margin_pos : Ev (0 < margin) := by dominance

lemma face_off (h : Ev (2*margin < |x 0 - g.time|)) :
    Ev (face g =ᶠ[𝓝 x] fun y => y 0) := by
  evt [margin_pos, h] with p h
  apply blend_outer p
  rintro ⟨a, b⟩
  rcases lt_abs.mp h with d | d <;> linarith only [a, b, d]

lemma face_flat (h : K.Lo 0 (x 0 - g.time)) :
    Ev (face g =ᶠ[𝓝 x] fun y => y 0) := by
  exact face_off (by vdom [h])

lemma face_on (h : H.Bd (-0.3) (x 0 - g.time)) :
    Ev (face g =ᶠ[𝓝 x] g.clock) := by
  have e : Ev (g.time-margin < x 0 ∧ x 0 < g.time+margin) := by
    rw [Ev.and_iff]
    constructor <;> vdom [h]
  evt [margin_pos, e] with p e
  exact blend_inner p e

lemma Step.civil_eq (s : Step p j) (t : Ev (x 0 ∈ Here p j))
    (a : K.Lo 0 (x 0 - (gate p).time)) (b : K.Lo 0 (x 0 - (dst p).time)) :
    Ev (civil p =ᶠ[𝓝 x] localClock p j) := by
  evt [s.link, s.sum t, face_flat a, face_flat b] with w e a b
  filter_upwards [e, a, b] with y e a b
  rw [civil, ite_eq_left w, e, a, b]
  abel

abbrev Free (p : ℋ Port) := Ev (¬ board.IsWire p)

lemma Free.clock (f : Free p) (x : ℋ (X 4)) :
    Ev (civil p =ᶠ[𝓝 x] face (gate p)) := by
  evt [f]
  exact Eventually.of_forall fun _ => by rw [civil, ite_eq_right f, add_zero]

lemma birth_clock (a : ¬ K.Lo 0 (x 0 - (gate p).time)) :
    Ev (civil p =ᶠ[𝓝 x] face (gate p)) := by
  by_cases w : Link p
  · have b : K.Lo 0 (x 0 - (dst p).time) := by vdom [a, w.span.2]
    have h := w.flat (x := x) (fun k s => by
      by_contra d
      exact a (s.middle d).2.1)
    evt [w, h, face_flat b] with w h b
    filter_upwards [h, b] with y h b
    rw [civil, ite_eq_left w, h, b]
    abel
  · exact Free.clock (Ev.not_iff.mpr w) _

def Tail (p : ℋ Port) (t : ℋ ℝ) :=
  ¬ K.Lo 0 (max ((dst p).time - t) 0)

lemma Link.clock (w : Link p) (a : Tail p (x 0)) :
    Ev (civil p =ᶠ[𝓝 x] face (dst p)) := by
  unfold Tail at a
  have b : K.Lo 0 (x 0 - (gate p).time) := by vdom [a, w.span.1, w.span.2]
  have h := w.flat (x := x) (fun k s => by
    by_contra d
    obtain ⟨m, _, l⟩ := s.middle d
    exact a (by vdom [l, s.ends, m.mono fun e => e.2]))
  evt [w, h, face_flat b] with w h b
  filter_upwards [h, b] with y h b
  rw [civil, ite_eq_left w, h, b]
  abel

lemma Link.stop (w : Link p) :
    Ev ((frame p).stop = (Cast.stem (board.dst p) (board.shift p)).stop 50) := by
  evt [w]; simp [frame, w]

lemma Free.stop (f : Free p) :
    Ev ((frame p).stop = (Cast.stem p 0).stop 50) := by
  evt [f]; simp [frame, f]

lemma Link.gap (w : Link p) : Ev ((dst p).time < (frame p).stop) ∧
    K.Lo 0 ((frame p).stop - (dst p).time) := by
  evrw [w.stop]; exact w.dest.gap _

lemma Dock.birth_stop (d : Dock p) : Ev ((gate p).time < (frame p).stop) ∧
    K.Lo 0 ((frame p).stop - (gate p).time) := by
  by_cases w : Link p
  · constructor <;> vdom [w.span.1, w.span.2, w.gap.1]
  · evrw [Free.stop (Ev.not_iff.mpr w)]
    exact d.gap _

lemma lo_clock (h : Ev (x 0 = (gate p).time - padding)) :
    Ev (civil p =ᶠ[𝓝 x] fun y => y 0) := by
  have a : ¬ K.Lo 0 (x 0 - (gate p).time) := by vdom [h]
  evt [birth_clock a, face_off (g := gate p) (x := x) (by vdom [h])] with a b
  exact a.trans b

lemma Dock.hi_clock (d : Dock p) (h : Ev ((frame p).stop ≤ x 0)) :
    Ev (civil p =ᶠ[𝓝 x] fun y => y 0) := by
  by_cases w : Link p
  · have a : Tail p (x 0) := by unfold Tail; vdom [h, w.gap.1]
    have b : K.Lo 0 (x 0 - (dst p).time) := by vdom [h, w.gap.1, w.gap.2]
    evt [w.clock a, face_flat b] with a b
    exact a.trans b
  · have b : K.Lo 0 (x 0 - (gate p).time) := by
      vdom [h, d.birth_stop.1, d.birth_stop.2]
    evt [Free.clock (Ev.not_iff.mpr w) x, face_flat b] with a b
    exact a.trans b

/-! ### Range of prices

`H^(−debit p)` is the official duct radius, `K^(fee p)` an
affordable label derivative cost (`cost p`). On wires,
`hole p` is the single-leg aperture L, with reciprocal paid
by `cost`.

Work at any radius R in `Band`: at least ≳ 1/H (to absorb
central offsets), but beating even the reciprocal cost by a
power. This allows smaller (for sharper tracking) and larger
(for the `Spare` openness argument) radii than the official one.
`Tag`: launch labels in that aperture.
-/

def debit (p : ℋ Port) : ℝ :=
  open Classical in if Link p then gaugeH p + 0.005 else 0.75

@[price_unfold] def fee (p : ℋ Port) : ℝ := (debit p - 0.002) * a

@[price_unfold] def cost (p : ℋ Port) : ℋ ℝ := K.val ^ fee p

@[price_unfold] def hole (p : ℋ Port) : ℋ ℝ := aperture (gaugeH p)

lemma debit_range (p : ℋ Port) : 0.75 ≤ debit p ∧ debit p ≤ 0.985 := by
  unfold debit gaugeH
  split_ifs <;> norm_num

lemma fee_cap (p : ℋ Port) : fee p ≤ 0.99*a := by dominance only [(debit_range p).2]

lemma debit_eq (p : ℋ Port) :
    Ev ((frame p).radius = H.val ^ (-debit p)) := by
  change Ev (ductRadius p = _)
  unfold debit gaugeH
  split_ifs with w m
  · evt [w, m]
    rw [ductRadius, ite_eq_left w, ite_eq_left m]; norm_num
  · evt [w, Ev.not_iff.mpr m] with w m
    rw [ductRadius, ite_eq_left w, ite_eq_right m]; norm_num
  · evt [Ev.not_iff.mpr w] with w
    rw [ductRadius, ite_eq_right w]

lemma Link.debit (w : Link p) : debit p = gaugeH p + 0.005 := ite_eq_left w

lemma fee_thick (h : Ev (board.IsWire p ∧ board.thick p)) : fee p ≤ 0.81*a := by
  obtain ⟨w, m⟩ := Ev.and_iff.mp h
  rw [fee, Link.debit w, gaugeH, ite_eq_left m]
  dominance

lemma fee_pos (p : ℋ Port) : 0 < fee p := by
  dominance only [(debit_range p).1]

lemma hole_pos (p : ℋ Port) : Ev (0 < hole p) := by dominance

lemma cheap (p : ℋ Port) :
    H.val ^ (0.7:ℝ) ≲ cost p := by
  dominance only [(debit_range p).1]

lemma cost_big (p : ℋ Port) :
    (1 : ℋ ℝ) ≲ cost p := by
  dominance only [cheap p]

lemma Link.cost (w : Link p) : (hole p)⁻¹ ≲ cost p := by
  dominance only [w.debit, Lab.epsilon.1, Lab.epsilon.2]

structure Band (p : ℋ Port) (R : ℋ ℝ) : Prop where
  pos : Ev (0 < R)
  lo : H.val ^ (-1:ℝ) ≲ R
  hi : ¬ K.Lo 0 (R * cost p)

lemma band (p : ℋ Port) : Band p (frame p).radius := by
  evrw [debit_eq p]
  constructor <;> dominance only [(debit_range p).2]

lemma broader (p : ℋ Port) :
    ∃ R : ℋ ℝ, (¬ K.Lo 0 ((frame p).radius/R)) ∧ Band p R := by
  evrw [debit_eq p]
  refine ⟨H.val ^ (0.001 - debit p), ?_, ?_, ?_, ?_⟩ <;>
    dominance only [(debit_range p).2]

structure Tag (p : ℋ Port) (R : ℋ ℝ) (y : ℋ (X 3)) : Prop extends Band p R where
  bd : y ≲ R

variable {R : ℋ ℝ} {y : ℋ (X 3)}

lemma tag_zero (p : ℋ Port) : Tag p (H.val ^ (-1:ℝ)) 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> dominance only [(debit_range p).2]

namespace Band
variable (r : Band p R)
include r

lemma upper : H.Bd (-0.7) R := by
  dominance only [cheap p, r.hi]

lemma tiny : ¬ K.Lo 0 R := by
  dominance only [r.upper]

lemma room : ¬ K.Lo 0 (R/padding) := by
  dominance only [r.upper]

lemma small (w : Link p) : ¬ K.Lo 0 (R/hole p) := by
  dominance only [w.cost, r.hi]

end Band

lemma Tag.tiny (m : Tag p R y) : ¬ K.Lo 0 y := by
  dominance only [m.toBand.tiny, m.bd]

/-! ### At a gate: clock reading

On the blending width (margin), near-gate flights are clear.
If also spatially within margin, clock change fits nicely,
owing to agreement with cylinder clock through first order
at gate center.
-/

namespace Watch
open scoped PD

def hand (g : Sill) (x : X 4) := (g.coframe.inv.mv (g.coords x)) 0

variable (h : Sill.Solid g gFinal)
include h

lemma zero : Ev (hand g g.x = 0) := by
  evt [h.normal] with h
  rw [hand, h.center]; simp

lemma d_zero : Ev (∀ v, fderiv ℝ (hand g) g.x v = v 0) := by
  have i : Ev (g.coframe.det ≠ 0) := by
    unfold Sill.coframe; dominance only [h.regular.det]
  evt [h.normal, i] with n i
  intro v
  let T : X 4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp g.coframe.inv.clm
  change fderiv ℝ (T ∘ g.coords) g.x v = _
  rw [(T.hasFDerivAt.comp _ (n.coords.diff (by decide)).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ← jac_mv]
  change g.coframe.inv.mv (g.coframe.mv v) 0 = _
  rw [Mat.inv_mv_mv i]

lemma sym (d : ¬ K.Lo 0 (x-g.x)) :
    K.g.Sym ⊤ (hand g) x (fun _ => 1) 1 := by
  have a := h.coords (z := x) (cv_zero_iff.mpr (by dominance only [d]))
  exact Sym.of_ordinary ((((Sym.const h.coframe_inv).mv a).apply 0).mono (by dominance))

variable (r : ¬ K.Lo 0 R) (d : x-g.x ≲ R)
include r d

lemma gap : g.clock x - x 0 ≲ R*R := by
  refine (dom_taylor2 d (fun z e => (sym h (by dominance only [e, r])).lower le_top)).congr ?_
  evt [zero h, d_zero h] with h i
  rw [i, h, Pi.sub_apply]
  change _ = g.x 0 + hand g x - x 0
  abel

lemma d_gap {v : ℋ (X 4)} (c : v ≲ 1) :
    fderiv ℝ (hand g) x v - v 0 ≲ R := by
  have a := (mates_one d (fun z e => (sym h (by dominance only [e, r])).D_one 1)).diff
  refine ((a.eval c).congr ?_).trans (by dominance)
  evt [d_zero h] with i
  rw [sub_apply, i]

omit r d

variable {A : ℋ ℝ} {z : ℋ Pose}
variable (f : ClearFlight gFinal g.time t z A) (a : margin⁻¹ ≲ A)
include f a

lemma noon (d : Shot.pt gFinal g.time (t, z) - g.x ≲ margin) :
    Noon g.clock gFinal g.time (t, z) margin⁻¹ := by
  have tiny : ¬ K.Lo 0 margin := by dominance
  have s := sym h (x := Shot.pt gFinal g.time (t, z)) (by dominance only [d, tiny])
  have e := f.event (by dominance only [a])
  have v : pd ticker (Shot.pt gFinal g.time) (t, z) ≲ 1 :=
    ((e.pd ticker (l := 0) le_top).val).trans (by dominance)
  have rate : pd ticker (Shot.read gFinal g.time g.clock) (t, z) - 1 ≲ margin := by
    refine (d_gap h tiny d v).congr ?_
    evt [s.uc.ev_one le_top, e.uc.ev_one le_top] with s e
    change _ = pd ticker (fun q => g.time + (hand g ∘ Shot.pt gFinal g.time) q) _ - _
    have j : pd ticker (fun q => Shot.pt gFinal g.time q 0) (t, z) = 1 := by
      change pd ticker Prod.fst (t, z) = 1
      pdiff; rfl
    pdiff at j
    unfold pd at j ⊢
    rw [(((s.diff le_rfl).hasFDerivAt.comp _ (e.diff le_rfl).hasFDerivAt).const_add g.time).fderiv]
    rw [j]; rfl
  have b := (Drift.add (Drift.const g.time) s.drift)
  constructor
  · exact b.raise_unit (by dominance)
  · exact ⟨b.uc.comp e.uc, by vdom [rate], by vdom [rate]⟩
  · have r : g.clock (Shot.pt gFinal g.time (t, z)) - (t, z).1 ≲ margin*margin :=
      gap h tiny d
    dominance only [r]

lemma bright
    (close : t-g.time ≲ margin →
      Shot.pt gFinal g.time (t, z)-g.x ≲ margin) :
    Bright gFinal (face g) g.time t z A A := by
  have b : (1 : ℋ ℝ) ≲ margin⁻¹ := by dominance
  by_cases d : t-g.time ≲ margin
  · exact ((noon h f a (close d)).blended _ _ (by dominance)).bright f b a
  · exact f.flat (b.trans a) (face_off (by change Ev (_ < |t-g.time|); vdom [d]))

end Watch

/-! ### Launch data and free flight at gates

We consider any gate (departure/arrival) and the TX pose map
`txPose` there: given three small labels, this returns a launch pose
on gate time slice. We need:

* `Dock.taut`: pullback of tautological to last label covector.
* `Dock.tangent`: differential roughly tangent to nominal phase
  plane (graph of `seed`).
* `Dock.lit`: hence nonfocusing even on continuing by a free
  flight; its differential takes such a plane to one transverse to
  the vertical, by the `frontD` test.
* `Slip.bright` (using `Watch`) for a free flight alone (regular
  or near start).

Even for arrival gates this is a *forward* estimate (restarting
from arrival pose and continuing to exit, also allowing a small
backstep).
-/

open Tune

section
variable [Cur]

def seat (p : Port) (i : ℤ) := sillAt p.gate i
def center (p : Port) (i : ℤ) := (seat p i).center (optic.label p)
def seed (p : Port) (i : ℤ) :=
  frontSeed gFinal (seat p i).time (center p i)

def labels (p : Port) (i : ℤ) :=
  (seat p i).labels (optic.label p) (optic.chirp p)

/-- Spatial covector field on gate slice. -/
def graph (p : Port) (i : ℤ) (x : X 3) := jac (labels p i) x 2

end

/-- Roughly tangent, spatial part significant. -/
def Tilt (p : ℋ Port) (i : ℋ ℤ) (z : ℋ Pose) : Prop :=
  ∃ v : ℋ (X 3), K.Mag 0 v ∧ ¬ K.Lo 0 (z - (v, (seed p i).mv v))

variable (i : ℋ ℤ) {route : ℋ Port} {v : ℋ (X 3)} {z : ℋ Pose}

namespace Dock
variable (d : Dock p)
include d

lemma ready : Sill.Ready (seat p i) gFinal (optic.label p) (optic.chirp p) :=
  GatePatches.ready i d

lemma drift (m : ¬ K.Lo 0 y) :
    K.g.Drift ⊤ (txPose p i) y (fun _ => 1) 1 :=
  .of_ordinary ((d.ready i).pose (cv_zero_iff.mpr (by dominance only [m])))

lemma D (m : ¬ K.Lo 0 y) :
    K.g.Sym ⊤ (fderiv ℝ (txPose p i)) y (fun _ => 1) 1 :=
  (d.drift i m).D_shift le_top (fun _ => by dominance)

lemma diff (m : Tag route R y) :
    txPose p i y - txPose p i 0 ≲ R := by
  refine (dom_diff (s := 1) (by simpa using m.bd) ?_).trans (by dominance)
  intro x a
  simp only [sub_zero] at a
  have t : ¬ K.Lo 0 x := by dominance only [a, m.toBand.tiny]
  exact ⟨(d.drift i t).uc.diff le_top, (d.D i t).val⟩

lemma D_close (m : Tag route R y) :
    fderiv ℝ (txPose p i) y - fderiv ℝ (txPose p i) 0 ≲ R := by
  apply Mates.diff
  apply mates_one (k := ⊤) (by simpa using m.bd)
  intro x a
  simp only [sub_zero] at a
  exact (d.D i (by dominance only [a, m.toBand.tiny])).lower le_top

lemma offset (m : Tag route R y) : txPose p i y - center p i ≲ R :=
  (d.diff i m).via
    ((Dom.of_ordinary (d.ready i).pose_center).trans (by dominance only [m.lo]))

variable {q : ℋ (X 3)}

lemma label_drift (h : ¬ K.Lo 0 (q-(center p i).1)) :
    K.g.Drift ⊤ (labels p i) q (fun _ => 1) 1 := by
  have e : Cv (q-(center p i).1) 0 := cv_zero_iff.mpr (by dominance only [h])
  exact .of_ordinary ((d.ready i).labels.drift e)

lemma cov_sym (h : ¬ K.Lo 0 (q-(center p i).1)) :
    K.g.Sym ⊤ (graph p i) q (fun _ => 1) 1 :=
  Sym.pi fun j => (((d.label_drift i h).pd j le_top).apply 2).mono (by dominance)

lemma jac_sym (h : ¬ K.Lo 0 (q-(center p i).1)) :
    K.g.Sym ⊤ (jac (graph p i)) q (fun _ => 1) 1 :=
  Sym.pi fun j => Sym.pi fun k =>
    (((d.cov_sym i h).pd k le_top).apply j).mono (by dominance)

lemma seat_hess :
    jac (graph p i) (center p i).1 - seed p i ≲ K.val ^ (-0.999:ℝ) :=
  Dom.of_ordinary (d.ready i).hess_label

lemma seed_bd : seed p i ≲ 1 := by
  have a := (d.jac_sym i (q := (center p i).1) (by vdom)).val
  dominance only [a, d.seat_hess i]

variable (m : Tag route R y)
include m

lemma near_base : (txPose p i y).1 - (center p i).1 ≲ R :=
  (d.offset i m).fst

lemma near : ¬ K.Lo 0 ((txPose p i y).1 - (center p i).1) := by
  dominance only [d.near_base i m, m.toBand.tiny]

lemma hessian :
    jac (graph p i) (txPose p i y).1 - seed p i ≲ R := by
  exact (mates_one (d.near_base i m) (fun q e =>
    d.jac_sym i (by dominance only [e, m.toBand.tiny]))).diff.via
      ((d.seat_hess i).trans (by dominance only [m.lo]))

lemma inverse :
    Ev (labels p i ∘ (fun x => (txPose p i x).1) =ᶠ[𝓝 y] id) := by
  refine near_ev m.pos fun q e => (d.ready i).right ?_
  rw [cv_zero_iff]
  dominance only [e, m.tiny, m.toBand.tiny]

lemma inverseD : Ev (∀ v, fderiv ℝ (labels p i) (txPose p i y).1
    (fderiv ℝ (txPose p i) y v).1 = v) := by
  evt [d.inverse i m, (d.drift i m.tiny).uc.diff le_top,
    (d.label_drift i (d.near i m)).uc.diff le_top] with e a b
  have c := ((b.hasFDerivAt.comp y a.hasFDerivAt.fst).congr_of_eventuallyEq e.symm).fderiv
  rw [fderiv_id] at c
  exact DFunLike.congr_fun c.symm

lemma taut : Ev (∀ v, Ray.taut (txPose p i y) (fderiv ℝ (txPose p i) y v) = v 2) := by
  evt [d.inverseD i m] with e
  intro v
  have h := e v
  rw [← jac_mv] at h
  exact congrFun h 2

lemma tangent {v : ℋ (X 3)}
    (h : K.Mag 0 (fderiv ℝ (txPose p i) y v).1) :
    Tilt p i (fderiv ℝ (txPose p i) y v) := by
  let z : ℋ Pose := fderiv ℝ (txPose p i) y v
  have e := (d.hessian i m).mv (Scale.Bd.zero_iff.mp h.1)
  suffices a : z - (z.1, (seed p i).mv z.1) ≲ R*1 from
    ⟨z.1, h, by change ¬ K.Lo 0 (z - _); dominance only [a, m.toBand.tiny]⟩
  refine (Dom.self_pair z.1).prodMk (e.congr ?_)
  evt [(d.drift i m.tiny).uc.diff le_top,
    (d.cov_sym i (d.near i m)).uc.diff le_top] with a b
  rw [Mat.sub_mv, jac_mv]
  apply congrArg (· - _)
  have h := b.hasFDerivAt.comp y a.hasFDerivAt.fst
  exact DFunLike.congr_fun (h.unique a.hasFDerivAt.snd) v

lemma tilt (v' : K.Mag 0 v) :
    Tilt p i (fderiv ℝ (txPose p i) y v) := by
  have e := ((d.D i m.tiny).val.eval (Scale.Bd.zero_iff.mp v'.1)).fst
  refine d.tangent i m ⟨Scale.Bd.zero_iff.mpr (by simpa using e), ?_⟩
  have b := ((d.label_drift i (d.near i m)).D_shift (l := ⊤) (r := 1)
    le_top (fun _ => by dominance)).val
  have e := b.eval (Dom.self_norm (x := (fderiv ℝ (txPose p i) y v).1))
  evrw [(d.inverseD i m).mono fun a => a v] at e
  vdom [e, v']

end Dock

variable {s A : ℋ ℝ}

lemma slice (h : ClearFlight gFinal s t z A) :
    K.g.Drift ⊤ (Ray.flow gFinal 0 s t) z (fun _ => A) A⁻¹ :=
  (fits_time _ _ _ _).then_drift h.pose

lemma slice_D (h : ClearFlight gFinal s t z A) :
    fderiv ℝ (Ray.flow gFinal 0 s t) z ≲ 1 :=
  ((slice h).D_shift (l := 0) le_top (by intro; dominance)).val

lemma loosen {B : ℋ ℝ} (h : ClearFlight gFinal s t z A) (d : A ≲ B) :
    ClearFlight gFinal s t z B :=
  ⟨h.toTraces, h.pose.raise_iso d, h.par.cost (fun _ => d), h.metric.cost (fun _ => d)⟩

section
omit [Epoch] [Running] [Ladder]

lemma front_mv (g : Field) (s t : ℝ) (z : Pose) (B : Mat 3) (v : X 3) :
    (frontD g s z t B).mv v = (fderiv ℝ (Ray.flow g 0 s t) z (v, B.mv v)).1 := by
  let L := ContinuousLinearMap.fst ℝ (X 3) (X 3) |>.comp
    (fderiv ℝ (Ray.flow g 0 s t) z) |>.comp
    ((ContinuousLinearMap.id ℝ (X 3)).prod B.clm)
  have e : frontD g s z t B = Mat.ofCLM L := by
    funext i j
    change _ = (fderiv ℝ (Ray.flow g 0 s t) z (axis _ j, B.mv (axis _ j))).1 i
    rw [show B.mv (axis _ j) = B.tp j from funext (B.mv_axis_apply j)]
    rfl
  rw [e, Mat.mv_ofCLM]
  rfl

lemma eval_close {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : ℋ (E →L[ℝ] F)} (b : M ≲ 1) {x y : ℋ E} (t : ¬ K.Lo 0 (x-y)) :
    ¬ K.Lo 0 (M x - M y) := by
  simp_rw [← map_sub]
  vdom [t, b.eval (Dom.self_norm (x := x-y))]

lemma mv_lo {M : ℋ (Mat 3)} (b : M ≲ 1) (h : K.Lo 0 M.det)
    (d : K.Lo 0 v) : K.Lo 0 (M.mv v) := by
  have e := (b.mat_inv (b := 1) (by dominance only [h])).mv
    (Dom.self_norm (x := M.mv v))
  have i : Ev (M.inv.mv (M.mv v) = v) := by
    evt [show Ev (M.det ≠ 0) by dominance only [h]] with h
    rw [Mat.inv_mv_mv h]
  vdom [d, e, i]

end

lemma Tilt.close {u w : ℋ Pose} (h : Tilt p i w) (a : ¬ K.Lo 0 (u-w)) :
    Tilt p i u :=
  let ⟨v, m, b⟩ := h
  ⟨v, m, by vdom [a, b]⟩

lemma Dock.lit (d : Dock p) (f : FreeEnd p i t z)
    {u : ℋ Pose} (h : Tilt p i u) :
    K.Lo 0 (fderiv ℝ (Ray.flow gFinal 0 (seat p i).time t) z u).1 := by
  have b : fderiv ℝ (Ray.flow gFinal 0 (seat p i).time t) z ≲ 1 :=
    slice_D f.clear
  have m : frontD gFinal (seat p i).time z t (seed p i) ≲ 1 := by
    unfold frontD
    est [b, d.seed_bd i]
    simp only [abs_one, max_self, mul_one]
    dominance
  obtain ⟨_, g, c⟩ := h
  have lo := mv_lo m f.det g.2
  simp_rw [front_mv] at lo
  have aux {x y : ℋ Pose} (e : ¬ K.Lo 0 (x-y)) : ¬ K.Lo 0 (x.1-y.1) := by
    change ¬ K.Lo 0 (x-y).1
    vdom [e]
  vdom [lo, aux (eval_close b c)]

variable {i : ℋ ℤ}

/-- A flight launched near the gate center. -/
structure Slip (route p : ℋ Port) (i : ℋ ℤ) (R : ℋ ℝ) (z : ℋ Pose) :
    Prop extends Band route R where
  dock : Dock p
  close : z-center p i ≲ R

namespace Slip
variable (l : Slip route p i R z)
include l

lemma stem : FreeStem p i := FreeStems.good i l.dock

lemma small : ¬ K.Lo 0 (z-center p i) := by
  dominance only [l.close, l.toBand.tiny]

lemma near (m : ¬ K.Lo 0 (t-(seat p i).time)) :
    FreeEnd p i t z :=
  l.stem.near m l.small

lemma exit (f : Free p) (m : ¬ K.Lo 0 (max ((seat p i).time-t) 0))
    (s : Ev (t ≤ (Cast.stem p i).stop 50 + padding)) :
    FreeEnd p i t z := by
  by_cases t' : Ev ((seat p i).time ≤ t)
  · exact l.stem.exit f t' (by vdom [s]) l.small (fun _ => by
      change H.Bd _ (z-center p i)
      vdom [l.close, l.toBand.upper])
  · exact l.near (by vdom [m, t'])

lemma localize (m : ¬ K.Lo 0 A) (a : R ≲ A)
    (d : t-(seat p i).time ≲ A) :
    Shot.pt gFinal (seat p i).time (t, z) - (seat p i).x ≲ A := by
  have e := dom_diff (s := 1) (f := Shot.pt gFinal (seat p i).time)
    (y := (t, z)) (x := ((seat p i).time, center p i))
    (d.prodMk (l.close.trans a)) (fun q g => by
      have x : q.1-(seat p i).time ≲ A := g.fst
      have y : q.2-center p i ≲ A := g.snd
      have b : FreeEnd p i q.1 q.2 := l.stem.near
        (by change ¬ K.Lo 0 (q.1-(seat p i).time); dominance only [x, m])
        (by change ¬ K.Lo 0 (q.2-center p i); dominance only [y, m])
      have d := b.clear.event (by dominance)
      exact ⟨d.uc.diff le_top, (d.D_shift (l := 0) le_top (by intro; dominance)).val⟩)
  have h : Ev (Shot.pt gFinal (seat p i).time ((seat p i).time, center p i) =
      (seat p i).x) := by
    evt []
    unfold Shot.pt Shot.pose
    dsimp only
    rw [Ray.flow_self]
    exact X.cons_tail _
  evrw [h] at e
  simpa using e

lemma bright (f : FreeEnd p i t z)
    (a : Ev (board.Regular p) ∨ ¬ K.Lo 0 (t-(seat p i).time)) :
    Bright gFinal (face (seat p i)) (seat p i).time t z (cost route) (cost route) := by
  exact Watch.bright (l.dock.ready i).toSolid
    (loosen (f.regular a) (by dominance only [cheap route]))
    (by dominance only [cheap route])
    (l.localize (by dominance) (by dominance only [l.toBand.upper]))

end Slip

lemma Dock.launch (d : Dock p) (m : Tag p R y) : Slip p p 0 R (launch p y) :=
  ⟨m.toBand, d, d.offset 0 m⟩

/-! ### Prepending a clear flight to any bright observation -/

def go [Cur] (s u : ℝ) := Ray.flow gFinal 0 s u

structure Splice (s u t : ℋ ℝ) (z : ℋ Pose) : Prop where
  left : Ev (Ray.Flows gFinal 0 s u z)
  right : Ev (Ray.Flows gFinal 0 u t (go s u z))

/-- Feed new launch pose through the prefix, leaving end-time slot untouched. -/
def feed [Cur] (s u : ℝ) (q : Shot) : Shot := (q.1, go s u q.2)

variable {u : ℋ ℝ}

namespace Splice
variable (c : Splice s u t z)
include c

lemma flows : Ev (Ray.Flows gFinal 0 s t z) := by
  evt [c.left, c.right] with l r; exact l.trans r

lemma germ : Ev (∀ᶠ q in 𝓝 (t, z),
    Shot.pose gFinal s q = Shot.pose gFinal u (feed s u q) ∧
    Shot.par gFinal s q =
      (Shot.par gFinal u (feed s u q)).mm (Shot.par gFinal s (u, q.2))) := by
  evt [c.left, c.flows] with l r
  have a : ContinuousAt (fun q : Shot => (s, u, q.2)) (t, z) := by fun_prop
  have b : ContinuousAt (fun q : Shot => (s, q)) (t, z) := by fun_prop
  filter_upwards [a.eventually l.eventually, b.eventually r.eventually]
    with q l r using ⟨(l.flow_change r).symm, (l.transport_change r).symm⟩

lemma pose : Ev (go s t z = go u t (go s u z)) :=
  c.germ.mono fun a => a.self_of_nhds.1

lemma pt_germ : Ev (Shot.pt gFinal s =ᶠ[𝓝 (t, z)] Shot.pt gFinal u ∘ feed s u) := by
  evt [c.germ] with g
  exact g.mono fun q h => congrArg (Ray.event q.1) h.1

lemma point : Ev (Shot.pt gFinal s (t, z) = Shot.pt gFinal u (t, go s u z)) :=
  c.pt_germ.mono fun a => a.self_of_nhds

lemma jac (v : ℋ Pose) : Ev (fderiv ℝ (go s t) z v =
    fderiv ℝ (go u t) (go s u z) (fderiv ℝ (go s u) z v)) := by
  evt [c.left, c.right, c.germ] with l r g
  have b : go s t =ᶠ[𝓝 z] go u t ∘ go s u := by
    have a : ContinuousAt (Prod.mk t) z := by fun_prop
    exact (a.eventually g).mono fun _ e => e.1
  rw [b.fderiv_eq]
  exact DFunLike.congr_fun (fderiv_comp z r.differentiableAt l.differentiableAt) v

end Splice

variable {Y : ℋ ℝ} {C : ℋ (X 4 → ℝ)}

lemma feed_caps (r : ℋ ℝ) (l : ClearFlight gFinal s u z Y)
    (pos : Ev (Y ≠ 0)) (d : Y ≲ A) :
    K.g.Fits ⊤ (feed s u) (r, z) (Shot.rates A Y) (Shot.rates A Y) ∧
    (∀ i, K.g.Sym ⊤ (pd i (feed s u)) (r, z) (Shot.rates A Y) 1) ∧
    K.g.Sym ⊤ (fun q : Shot => Shot.par gFinal s (u, q.2)) (r, z) (Shot.rates A Y) 1 := by
  have h : K.g.Drift ⊤ id (r, z) (fun _ => Y) Y⁻¹ := Fits.id.drift pos
  have f : K.g.Drift ⊤ (feed s u) (r, z) (fun _ => Y) Y⁻¹ :=
    h.fst.prodMk (h.snd.fits_inv.then_drift (slice l))
  have d' (i) : Y ≲ Shot.rates A Y i := by
    cases i
    · exact d
    · exact Dom.refl
  have c : K.g.Fits ⊤ id (r, z) (Shot.rates A Y) (Shot.rates A Y) := Fits.id
  exact ⟨c.fst.prodMk ((f.cost d').snd.fits_inv),
    fun i => ((f.pd i le_top).mono (by dominance)).cost d',
    c.snd.then_sym ((fits_time _ _ _ _).then_sym l.par)⟩

lemma splice_section (l : ClearFlight gFinal s u z Y)
    (r : Bright gFinal C u t (go s u z) A Y)
    (pos : Ev (Y ≠ 0)) (d : Y ≲ A) :
    ∃ (L : ℋ (Shot → Shot)) (q : ℋ Shot),
      Ev (L q = (t, z)) ∧ Resection gFinal C s L q A Y := by
  have c : Splice s u t z := ⟨l.flows, r.flows⟩
  let v : ℋ ℝ := Shot.read gFinal u C (t, go s u z)
  obtain ⟨F, g, k⟩ := r.section_at (q := feed s u (v, z)) (.all rfl)
  obtain ⟨f, j, n⟩ := feed_caps v l pos d
  let L : ℋ (Shot → Shot) := fun x => ((F (feed s u x)).1, x.2)
  have uL : UCAt ⊤ L (v, z) := by
    intro m e
    evt [(k.uc.comp f.uc) m e] with h
    exact h.fst.prodMk (show CAt _ Prod.snd _ from by est)
  have sL : Ev (L (v, z) = (t, z)) := g.mono fun a =>
    Prod.ext (show (F (feed s u (v, z))).1 = (t, go s u z).1 from congrArg Prod.fst a) rfl
  have facts : Ev (∀ᶠ x in 𝓝 (v, z),
      Shot.read gFinal s C (L x) = x.1 ∧
      Shot.pt gFinal s (L x) = Shot.pt gFinal u (F (feed s u x)) ∧
      Shot.pose gFinal s (L x) = Shot.pose gFinal u (F (feed s u x)) ∧
      Shot.par gFinal s (L x) =
        (Shot.par gFinal u (F (feed s u x))).mm (Shot.par gFinal s (u, x.2))) := by
    evt [f.uc.continuous, uL.continuous, k.ok, c.germ, c.pt_germ, sL] with h a ok r p g
    rw [← g] at r p
    filter_upwards [h.eventually ok, a.eventually r, a.eventually p] with x o r p
    have b : feed s u (L x) = F (feed s u x) := Prod.ext rfl o.2.symm
    rw [Function.comp_apply, b] at p
    rw [b] at r
    exact ⟨(congrArg C p).trans o.1, p, r.1, r.2⟩
  refine ⟨_, _, sL, (facts.mono fun e => e.mono fun _ a => ⟨a.1, rfl⟩), uL, fun i => ?_, ?_, ?_, ?_⟩
  · have p : UCAt ⊤ (Shot.pt gFinal u) (F (feed s u (v, z))) := by
      evrw [g]; exact r.pt_uc
    have b : Ev (Shot.pt gFinal s ∘ L =ᶠ[𝓝 (v, z)] (Shot.pt gFinal u ∘ F) ∘ feed s u) :=
      facts.mono fun e => e.mono fun _ a => a.2.1
    exact (f.pd_chain (p.comp k.uc) k.jac (j i)).congr (b.mono fun b => pd_congr_ev i b)
  · exact (f.then_sym k.cov).congr
      (facts.mono fun e => e.mono fun _ a => congrArg Prod.snd a.2.2.1)
  · exact (f.then_sym k.metric).congr
      (facts.mono fun e => e.mono fun _ a => congrArg gFinal a.2.1)
  · exact (((f.then_sym k.par).mm n).mono (by dominance)).congr
      (facts.mono fun e => e.mono fun _ a => a.2.2.2)

/-- Prepend a clear flight to a bright one keeping the caps. The observations
stay the same (in particular the clock rate), except for transport: prepend
transport through the prefix. On germs, feed the varied launch pose through the
prefix (fits the caps) and take the same end time that the second flight would. -/
lemma splice (l : ClearFlight gFinal s u z Y)
    (r : Bright gFinal C u t (go s u z) A Y)
    (pos : Ev (Y ≠ 0)) (d : Y ≲ A) :
    Bright gFinal C s t z A Y := by
  have c : Splice s u t z := ⟨l.flows, r.flows⟩
  have h := (feed_caps t l pos d).1.uc
  have germ : Ev (Shot.read gFinal s C =ᶠ[𝓝 (t, z)] Shot.read gFinal u C ∘ feed s u) :=
    c.pt_germ.mono fun e => e.mono fun _ => congrArg C
  have b : Ev (Shot.read gFinal s C (t, z) = Shot.read gFinal u C (t, go s u z)) :=
    germ.mono fun a => a.self_of_nhds
  have read : UCAt ⊤ (Shot.read gFinal u C) (feed s u (t, z)) := r.read
  have uc := (read.comp h).congr germ
  have e : Ev (pd ticker (Shot.read gFinal s C) (t, z) =
      pd ticker (Shot.read gFinal u C) (t, go s u z)) := by
    evt [germ, uc.diff le_top, r.read.diff le_top] with g a b
    have c : ContinuousAt (fun x => (x, z)) t := by fun_prop
    exact a.along_left.unique (b.along_left.congr_of_eventuallyEq (c.eventually g))
  refine ⟨⟨c.flows, ?_, ?_⟩, ?_, ?_, ?_, uc, ?_, splice_section l r pos d⟩
  · evrw [c.point]; exact r.temporal
  · change K.Mag 0 (Ray.freq (go s t z))
    evrw [c.pose]; exact r.freq
  · evrw [b]; exact r.clock
  · evt [r.pos, e] with p e; exact e.symm ▸ p
  · evrw [e]; exact r.rate
  · have pose : UCAt ⊤ (Shot.pose gFinal u) (feed s u (t, z)) := r.pose
    exact (pose.comp h).congr
      (c.germ.mono fun g => g.mono fun _ b => b.1)

end

/-! ### Taking the route: at every cut -/

variable [Epoch] [Running] [Ladder]
variable {p : ℋ Port} {j : ℋ ℕ} {y v : ℋ (X 3)} {R t : ℋ ℝ}

section
variable [Cur]

/-- Flight from the departure gate, at time t with launch labels y. -/
def taxi (p : Port) (y : X 3) (t : ℝ) := go (gate p).time t (launch p y)

/-- Differential in labels. -/
def delta (p : Port) (y : X 3) (t : ℝ) (v : X 3) :=
  fderiv ℝ (go (gate p).time t) (launch p y) (fderiv ℝ (launch p) y v)

end

/-- Estimates at a cut, coming from `Chain`. Pose lands near the
planned center; differential recovers the planned frame to small error
(since launch frame agrees to small error). -/
structure Platform (p : ℋ Port) (P : ℋ Wire.Plan)
    (R : ℋ ℝ) (y : ℋ (X 3)) (t : ℋ ℝ) (j : ℋ ℕ) : Prop where
  clear : ClearFlight gFinal (gate p).time t (launch p y) (cost p)
  close : taxi p y t - P.ctr j ≲ R
  D {v : ℋ (X 3)} : K.Mag 0 v → ¬ K.Lo 0 (delta p y t v - P.pl j v)

variable {P : ℋ Wire.Plan} {z u : ℋ Pose}

lemma plan (w : Link p) (a : TxMatch p P) :
    Wire.Chain (W p) gFinal P (hole p) := by
  have h := chain w a.matched
  evrw [aperture_eq p] at h; exact h

namespace Link
variable (w : Link p) (a : TxMatch p P) (m : Tag p R y)
include w

lemma through (b : Band p R) (d : z-u ≲ R) :
    ∃ r : ℋ Pose, (¬ K.Lo 0 r) ∧ Ev (z = u+hole p • r) := by
  refine ⟨(hole p)⁻¹ • (z-u), by vdom [d, b.small w], ?_⟩
  evt [hole_pos p] with h; rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]; abel

include a m

lemma departs (g : K.Mag 0 v) :
    ¬ K.Lo 0 (fderiv ℝ (launch p) y v - P.pl 0 v) := by
  evrw [a.pl_start]
  have b := (w.dock.D_close 0 m).eval (Scale.Bd.zero_iff.mp g.1)
  simp_rw [sub_apply] at b
  change ¬ K.Lo 0 (fderiv ℝ (txPose p 0) y v - _)
  vdom [b, m.toBand.tiny]

lemma close : launch p y - P.ctr 0 ≲ R := by
  evrw [a.start]; exact w.dock.diff 0 m

lemma first : Platform p P R y (gate p).time 0 := by
  have h : ¬ K.Lo 0 ((gate p).time-(gate p).time) := by vdom
  have f := (w.dock.launch m).near h
  constructor
  · exact loosen (f.regular (.inr h)) (by dominance only [cheap p])
  · simpa [taxi, go] using w.close a m
  · intro v g
    unfold delta go
    have e : Ev (Ray.flow gFinal 0 (gate p).time (gate p).time = id) :=
      .all (funext fun _ => Ray.flow_self)
    evrw [e]
    simpa using w.departs a m g

lemma platform_cut (j' : Ev (j ≤ (W p).n)) :
    Platform p P R y ((W p).cut j) j := by
  by_cases e : Ev (j = 0)
  · evrw [e, w.start]; exact w.first a m
  have g : Ev (0 < j) := by
    evt [Ev.not_iff.mpr e] with g; omega
  have q := plan w a
  have clear (z : ℋ Pose) (d : z-P.ctr 0 ≲ R) :
      ClearFlight gFinal (gate p).time ((W p).cut j) z (Plant.cost p) := by
    obtain ⟨r, k, e⟩ := w.through m.toBand d
    evrw [e, ← w.start]; exact loosen (q.clear g j' k) w.cost
  have d := w.close a m
  have h := clear _ d
  refine ⟨h, ?_, ?_⟩
  · have s := q.ctr g j'
    evrw [w.start] at s
    unfold taxi go
    refine ((dom_diff (s := 1) d fun z b =>
      ⟨(slice (clear z b)).uc.diff le_top, slice_D (clear z b)⟩).trans
        (b := R) (by dominance)).via ?_
    dominance only [s, m.lo]
  · intro v gv
    have b := eval_close (slice_D h) (w.departs a m gv)
    obtain ⟨u, k, e⟩ := w.through m.toBand d
    have n := q.pl g j' k gv.1
    evrw [←e, w.start] at n
    unfold delta go
    vdom [n, b]

end Link

/-- Bright and nonfocal; always here with label cap `cost p`. -/
structure Lamp (p : ℋ Port) (y : ℋ (X 3)) (t : ℋ ℝ) (T : ℝ) :
    Prop extends Bright gFinal (civil p) (gate p).time t (launch p y)
      (K.val ^ T) (cost p) where
  lit {v : ℋ (X 3)} : K.Mag 0 v → K.Lo 0 (delta p y t v).1

/-- At a target on a regular route, a generally sufficient pair of caps,
plus improved time cap for rural events (macroscopically away from bends). -/
def Service (p : ℋ Port) (y : ℋ (X 3)) (t : ℋ ℝ) :=
  Lamp p y t (2*a) ∧
    (rural ((frame p).point t y) → Lamp p y t (fee p))

lemma cost_two (p : ℋ Port) : cost p ≲ K.val ^ (2*a) := by
  dominance only [(debit_range p).2]

lemma service (h : Lamp p y t (fee p)) : Service p y t :=
  ⟨⟨h.toBright.cost (cost_two p) .refl, h.lit⟩, fun _ => h⟩

/-! ### Arrival and continuation on the final stem

At arrival the platform gives a `Slip` and the differential sends
unit vectors to `Tilt` vectors, by phase-graph matching. So we can
continue using the free estimates. Brightness by splicing, rank by
`Dock.lit`.
-/

lemma Link.target (w : Link p) (b : Band p R) :
    Tag p R (txTarget p 0) := by
  refine ⟨b, ?_⟩
  simp only [txTarget, Mat.mv_zero, zero_add]
  have e : Ev (‖txOffset p - H.val⁻¹ • (optic.tx p).d‖ ≤ 2*Real.pi/K.val) :=
    .all (txOffset_error p)
  vdom [e, b.lo, (wire_tx p w).offset]

lemma Link.last_tilt (w : Link p) (a : TxMatch p P) (h : K.Mag 0 v) :
    Tilt (board.dst p) (board.shift p) (P.pl (W p).n v) := by
  have j : Ev ((W p).n ≤ (W p).n) := .all le_rfl
  have g : K.Mag 0 (P.pl (W p).n v).1 :=
    ⟨by
      have b := (Scale.Bd.zero_iff.mp (a.matched.pl j)).eval (Scale.Bd.zero_iff.mp h.1)
      exact Scale.Bd.zero_iff.mpr (by simpa using b.fst),
      a.matched.pos j h⟩
  have m := w.target (band p)
  have e : Ev (P.pl (W p).n v =
      fderiv ℝ (txPose (board.dst p) (board.shift p)) (txTarget p 0)
        (fderiv ℝ (txTarget p) 0 v)) := by
    unfold W
    evt [a.pl_stop, (w.dest.drift (board.shift p) m.tiny).uc.diff le_top] with a d
    rw [a]
    have t : DifferentiableAt ℝ (txTarget p) 0 :=
      (optic.tx p).A.clm.differentiableAt.add_const _
    unfold txOutPose
    rw [zero_add]
    exact DFunLike.congr_fun (fderiv_comp _ d t) v
  evrw [e] at g; evrw [e]
  exact w.dest.tangent _ m g

lemma Link.last (w : Link p) (a : TxMatch p P) (m : Tag p R y) :
    Platform p P R y (dst p).time (W p).n := by
  evrw [←w.finish]; exact w.platform_cut a m (.all le_rfl)

lemma Link.arrival (w : Link p) (m : Tag p R y) :
    Slip p (board.dst p) (board.shift p) R (taxi p y (dst p).time) := by
  obtain ⟨P, a⟩ := TxMatches.exists_plan w
  refine ⟨m.toBand, w.dest, (w.last a m).close.via ?_⟩
  unfold W
  evrw [a.stop]
  unfold txOutPose
  simp only [zero_add]
  exact w.dest.offset _ (w.target m.toBand)

lemma Link.tail (w : Link p) (m : Tag p R y)
    (at' : Tail p t) (end' : Ev (t ≤ (frame p).stop + padding)) :
    follows (board.dst p) (board.shift p) t (taxi p y t) ∧
    Lamp p y t (fee p) := by
  obtain ⟨P, a⟩ := TxMatches.exists_plan w
  have d := w.arrival m
  have c := w.last a m
  evrw [w.stop] at end'
  have f := d.exit (w.not_dst.mono fun e g => e g.1) at' end'
  have b : Splice (gate p).time (dst p).time t (launch p y) :=
    ⟨c.clear.flows, f.clear.flows⟩
  constructor
  · unfold taxi
    evrw [b.pose]; exact f.track
  have j := d.bright f (.inl w.regular_dst)
  have r := splice c.clear j (by dominance) .refl
  constructor
  · exact r.congr_clock (w.clock at')
  · intro v gv; unfold delta; evrw [b.jac (fderiv ℝ (launch p) y v)]
    exact w.dest.lit _ f ((w.last_tilt a gv).close _ (c.D gv))

/-! ### Within a leg -/

omit [Epoch] [Running] [Ladder] in
lemma dir_close (f : K.Mag 0 (Ray.freq z)) (c : ¬ K.Lo 0 (z-u)) :
    ¬ K.Lo 0 (Ray.dir z-Ray.dir u) := by
  have d := Dom.self_norm (G := K.g) (x := z-u)
  have lo : (1 : ℋ ℝ) ≲ Ray.freq z := by dominance only [f]
  have e : Ray.dir z-Ray.dir u ≲ ‖z-u‖ :=
    d.fst.prodMk (d.snd.bearing_left lo)
  vdom [c, e]

section
variable [Cur]

def seg (p : Port) (j : ℕ) := (W p).leg j

def boardAt (p : Port) (j : ℕ) (y : X 3) :=
  taxi p y (seg p j).start

end

namespace Step
variable (s : Step p j)
include s

lemma sweep :
    Leg.Sweep (seg p j) gFinal stationI (hole p) (localClock p j) := by
  let := atlas p j
  have : Lab.Ready := s.slot.ready
  exact Lab.survey

lemma platform (a : TxMatch p P) (m : Tag p R y) :
    Platform p P R y (seg p j).start j := by
  unfold seg; evrw [s.start]
  exact s.link.platform_cut a m (s.valid.mono fun h => h.le)

lemma stable : Leg.Stable (seg p j) ((wire p).leg j) txScale :=
  s.link.trial.near (Test.index s.slot)

lemma scope_ok : Ev (scope p j).Ok :=
  s.link.and (Test.index s.slot)

variable (m : Tag p R y)
include m

lemma boards : ∃ v : ℋ Pose, (¬ K.Lo 0 v) ∧
    Ev (boardAt p j y = (seg p j).z + hole p • v) := by
  obtain ⟨P, a⟩ := TxMatches.exists_plan s.link
  refine s.link.through m.toBand ((s.platform a m).close.via ?_)
  have e : K.Negl (P.ctr j - (seg p j).z) := a.matched.start s.valid
  dominance only [e, m.lo]

section
variable (t' : Ev (t ∈ Set.Icc (seg p j).start (seg p j).stop))
include t'

lemma fast :
    Bright gFinal (localClock p j) (seg p j).start t (boardAt p j y)
      (K.val ^ (2*a)) (cost p) := by
  obtain ⟨v, k, e⟩ := s.boards m; evrw [e]
  exact (s.sweep.bright (by dominance only [k]) t').cost (by dominance) s.link.cost

lemma shadows :
    ∃ u θ : ℋ ℝ, Leg.Shadows (seg p j) gFinal stationI (boardAt p j y) t u θ := by
  obtain ⟨v, k, e⟩ := s.boards m; evrw [e]
  exact s.sweep.shadows k t'

lemma splice : Splice (gate p).time (seg p j).start t (launch p y) := by
  obtain ⟨P, a⟩ := TxMatches.exists_plan s.link
  exact ⟨(s.platform a m).clear.flows, (s.fast m t').flows⟩

lemma pose : Ev (taxi p y t = go (seg p j).start t (boardAt p j y)) :=
  (s.splice m t').pose

/-- By shadows estimate, differential testing launch labels gives
spatial output close to that for a planned frame vector propagated
in the ideal aperture; nonfocusing by `Matched.stage`. -/
lemma lit (h : K.Mag 0 v) :
    K.Lo 0 (delta p y t v).1 := by
  obtain ⟨P, a⟩ := TxMatches.exists_plan s.link
  obtain ⟨u, θ, g⟩ := s.shadows m t'
  have b := (Scale.Bd.zero_iff.mp
    (a.matched.pl (s.valid.mono fun e => e.le))).eval (Scale.Bd.zero_iff.mp h.1)
  have d := g.dx (Scale.Bd.zero_iff.mpr (by simpa using b)) ((s.platform a m).D h)
  unfold delta
  evrw [(s.splice m t').jac (fderiv ℝ (launch p) y v)]
  have aux {x y : ℋ (X 3)} (h : ¬ K.Lo 0 (x-y)) (g : K.Lo 0 y) : K.Lo 0 x := by vdom [h, g]
  exact aux d (a.matched.stage s.valid h g.stage)

lemma slow (b : K.Lo 0 (t-(seg p j).t)) :
    Bright gFinal (localClock p j) (seg p j).start t (boardAt p j y)
      (cost p) (cost p) := by
  obtain ⟨w, k, e⟩ := s.boards m; evrw [e]
  obtain ⟨h, g⟩ := s.sweep.slow (v := w) (by dominance only [k]) t' b
  exact (loosen h s.link.cost).flat (cost_big p) g

lemma follows_step :
    followsLeg ((wire p).leg j) t (taxi p y t) := by
  evrw [s.pose m t']
  obtain ⟨u, θ, g⟩ := s.shadows m t'
  obtain ⟨r, d⟩ := s.slot.can.nominal g.stage
  refine ⟨u, θ, r, by vdom [g.close], dir_close (s.fast m t').freq ?_⟩
  change ¬ K.Lo 0 (Ray.flow gFinal 0 (seg p j).start t (boardAt p j y) - _)
  change ¬ K.Lo 0 ((seg p j).pose stationI u θ - ((wire p).leg j).pose stationI u θ) at d
  vdom [g.pose, d]

/-- Rural implies even the time is macroscopically away from this bend,
so the slow cap applies. -/
lemma rural_far (r : rural ((frame p).point t y)) : K.Lo 0 (t-(seg p j).t) := by
  by_contra h
  obtain ⟨u, θ, g⟩ := s.shadows m t'
  let := atlas p j
  let x : ℋ (X 4) := (frame p).point t y
  have a : Lab.Halo x := by
    have e : taxi p y t - (seg p j).pose stationI u θ ≲ shutter := by
      evrw [s.pose m t']
      exact g.pose
    refine ⟨u, θ, g.stage, ?_⟩
    have d : x - Ray.event u (Lab.design.pose Lab.model u θ) ≲ shutter :=
      (g.close.switch.cons e.fst).congr (by evt []; funext i; cases i using Fin.cases <;> rfl)
    vdom [d]
  have d : Kit.Close x (scope p j).pt :=
    s.slot.can.halo_tip a (by change Kit.Close t (seg p j).t; vdom [h])
  have l : K.Lo 0 (x - (scope p j).pt) := r _ s.scope_ok
  vdom [d, l]

end

/-- Mid-leg continuation, away from gate zones. -/
lemma lamp (t' : Ev (t ∈ Here p j))
    (b : K.Lo 0 (t-(gate p).time)) (d : K.Lo 0 (t-(dst p).time)) :
    Service p y t := by
  obtain ⟨P, k⟩ := TxMatches.exists_plan s.link
  have f : Ev (t ∈ Set.Icc (seg p j).start (seg p j).stop) := by
    unfold seg; evrw [s.start, s.stop]; exact t'
  have c := (s.platform k m).clear
  have e : Ev (civil p =ᶠ[𝓝 ((frame p).point t y)] localClock p j) :=
    s.civil_eq t' b d
  have cp : Ev (cost p ≠ 0) := by dominance
  exact ⟨⟨(Plant.splice c (s.fast m f) cp (cost_two p)).congr_clock e, s.lit m f⟩,
    fun r => ⟨(Plant.splice c (s.slow m f (s.rural_far m f r)) cp .refl).congr_clock e,
      s.lit m f⟩⟩

end Step

lemma wire_zero : Ev (wireAt p 0 = wire p) := by simp [wireAt, Wire.shift_zero]

/-! ### Full schedule -/

open Pipe

/-- Any target on the route to be covered. We need a day (to get
`Pipe.Open`); on regular routes and near gates also the specific
lamps giving the desired caps. -/
structure Ride (p : ℋ Port) (R t : ℋ ℝ) (y : ℋ (X 3)) : Prop where
  dock : Dock p
  tag : Tag p R y
  time : Ev (t ∈ (frame p).span)

lemma fee_two (p : ℋ Port) : fee p ≤ 2*a := by
  dominance only [(debit_range p).2]

lemma two_z : 2*a ≤ Ep.z := by
  dominance

namespace Ride
variable (r : Ride p R t y)
include r

lemma early : Ev ((gate p).time - padding ≤ t) := r.time.mono fun e => e.1
lemma late : Ev (t ≤ (frame p).stop + padding) := r.time.mono fun e => e.2

lemma free (f : Free p) :
    FreeEnd p 0 t (launch p y) := by
  have s := r.late; evrw [f.stop] at s
  exact (r.dock.launch r.tag).exit f
    (by change ¬ K.Lo 0 (max ((gate p).time-t) 0); vdom [r.early]) s

lemma road : Road p 0 t (taxi p y t) := by
  constructor
  · intro h; evrw [←r.dock.time 0] at h
    exact ((r.dock.launch r.tag).near h).track
  · exact fun f => (r.free f).track
  · intro j w
    evrw [wire_zero (p := p)]
    intro i t'
    have s : Step p j := by
      refine ⟨w, ?_⟩; unfold W; evrw [(Link.trial w).n]; exact i
    exact s.follows_step r.tag (by evrw [s.stable.start, s.stable.stop]; exact t')
  · intro w
    simp only [zero_add]
    evrw [← (Link.dest w).time (board.shift p)]
    exact fun h => (Link.tail w r.tag h r.late).1

lemma rank (f : FreeEnd p 0 t (launch p y)) (h : K.Mag 0 v) :
    K.Lo 0 (delta p y t v).1 :=
  r.dock.lit 0 f (r.dock.tilt 0 r.tag h)

lemma birth (d : ¬ K.Lo 0 (t-(gate p).time)) : Lamp p y t (fee p) := by
  have l := r.dock.launch r.tag
  have f := l.near d
  exact ⟨(l.bright f (.inr d)).congr_clock (birth_clock d), r.rank f⟩

lemma regular (reg : Ev (board.Regular p)) : Service p y t := by
  by_cases w : Link p
  · by_cases b : K.Lo 0 (t-(gate p).time)
    · by_cases d : Tail p t
      · exact service (w.tail r.tag d r.late).2
      unfold Tail at d
      obtain ⟨j, s, e⟩ := w.cover (t := t) (by vdom [r.early, b]) (by vdom [d])
      exact s.lamp r.tag e b (by vdom [d])
    · exact service (r.birth b)
  · have f : Free p := Ev.not_iff.mpr w
    have e := r.free f
    exact service ⟨((r.dock.launch r.tag).bright e (.inl reg)).congr_clock
      (f.clock _), r.rank e⟩

lemma low (f : Free p) (d : K.Lo 0 (t-(gate p).time)) :
    Low ((frame p).widen R) t y where
  two := (r.free f).low.lower (by decide)
  flat := by
    evt [f.clock ((frame p).point t y),
      face_flat (x := (frame p).point t y) (g := gate p) d] with a b
    exact a.trans b

lemma day_lamp {T : ℝ} (h : Lamp p y t T) (b : fee p ≤ T) :
    Day ((frame p).widen R) t y T (fee p) :=
  ⟨h.toBright, h.lit, (fee_pos p).le, b, .inl r.tag.hi⟩

lemma day : ∃ T B : ℝ, Day ((frame p).widen R) t y T B ∧ T ≤ Ep.z := by
  by_cases w : Link p
  · exact ⟨_, _, r.day_lamp (r.regular w.regular).1 (fee_two p), two_z⟩
  by_cases d : K.Lo 0 (t-(gate p).time)
  · have f : Free p := Ev.not_iff.mpr w
    have l := r.low f d
    have e := r.free f
    exact ⟨_, _, ⟨e.clear.flat (by dominance) l.flat, r.rank e, by dominance, le_rfl, .inr l⟩, le_rfl⟩
  · exact ⟨_, _, r.day_lamp (r.birth d) le_rfl, (fee_two p).trans two_z⟩

end Ride

/-! ### At gates, and duct assembly

At either terminal (departure or arrival) we have lamps in a whole
zone and also an `anchor` at the exact gate time: labels ≲ R map to
points within ≲ R of the gate center, thus also with clock error
≲ R (even ≲ R², by `Watch.gap`).

This is the last ingredient for `Open`; we can now use the plumbing
results for the duct, transferring estimates to points `Here` via
`ride`. And the tighter radius 1/H at the terminals gives the
centering accuracy and so `Gated`. -/

variable {x q : ℋ (X 4)} {g : ℋ Sill}

structure Terminal (p : ℋ Port) (g : ℋ Sill) : Prop where
  dock : Dock p
  solid : Sill.Solid g gFinal
  span : Ev (g.time ∈ Set.Icc (frame p).birth (frame p).stop)
  anchor {R : ℋ ℝ} {y : ℋ (X 3)} : Tag p R y →
    (frame p).point g.time y - g.x ≲ R
  clock {x : ℋ (X 4)} : (¬ K.Lo 0 (x 0-g.time)) → Ev (civil p =ᶠ[𝓝 x] face g)
  lamp {R t : ℋ ℝ} {y : ℋ (X 3)} : Ride p R t y →
    (¬ K.Lo 0 (t-g.time)) → Lamp p y t (fee p)

lemma Dock.terminal (d : Dock p) : Terminal p (gate p) where
  dock := d
  solid := (d.ready 0).toSolid
  span := d.birth_stop.1.mono fun a => ⟨le_rfl, a.le⟩
  anchor m := (d.launch m).localize m.toBand.tiny .refl (.self_pair (gate p).time)
  clock := birth_clock
  lamp := Ride.birth

lemma Link.terminal (w : Link p) : Terminal p (dst p) where
  dock := w.dock
  solid := (w.dest.ready (board.shift p)).toSolid
  span := Ev.and_iff.mpr ⟨w.span.1.mono fun h => h.le, w.gap.1.mono fun h => h.le⟩
  anchor m := ((Dom.self_pair (dst p).time).cons (w.arrival m).close.fst).congr
    (by evt []; funext i; cases i using Fin.cases <;> rfl)
  clock h := w.clock (by unfold Tail; vdom [h])
  lamp r h := (w.tail r.tag (by unfold Tail; vdom [h]) r.late).2

lemma Terminal.on (t : Terminal p g) (h : H.Bd (-0.3) (x 0-g.time)) :
    Ev (civil p =ᶠ[𝓝 x] g.clock) := by
  evt [t.clock (x := x) (by dominance only [h]), face_on h] with a b
  exact a.trans b

lemma Terminal.now (t : Terminal p g) (m : Tag p R y) :
    (frame p).now y g.time - g.time ≲ R := by
  have d := t.on (x := (frame p).point g.time y)
    (by change H.Bd _ (g.time-g.time); simp only [sub_self]; dominance)
  change civil p _ - _ ≲ R
  evrw [d.mono fun a => a.self_of_nhds]
  exact (Watch.gap t.solid m.toBand.tiny (t.anchor m)).trans (by dominance only [m.toBand.tiny])

namespace Dock
lemma end_lo : Ev ((frame p).now y (frame p).lo = (frame p).lo) :=
  (lo_clock (p := p) (x := (frame p).point (frame p).lo y) (.all rfl)).mono
    fun a => a.self_of_nhds

variable (d : Dock p)
include d

lemma end_hi (h : Ev ((frame p).stop ≤ t)) :
    Ev ((frame p).now y t = t) :=
  (d.hi_clock (x := (frame p).point t y) h).mono fun a => a.self_of_nhds

lemma widening (r : Band p R) : Open ((frame p).widen R) where
  radius := r.pos
  tiny := r.tiny
  pad := by change Ev (0 < padding); dominance
  room := r.room
  stop := d.birth_stop.1
  launch {y} m := d.drift 0 (Tag.tiny (p := p) (y := y) ⟨r, m⟩)
  phase m := d.taut 0 ⟨r, m⟩
  ends _ := end_lo.and (d.end_hi (t := (frame p).hi)
    (by change Ev ((frame p).stop ≤ (frame p).stop+padding); vdom))
  start m := d.terminal.now ⟨r, m⟩
  finish _ := d.end_hi (.all le_rfl)
  day {t y} h m := by
    obtain ⟨_, _, a, _⟩ := Ride.day (t := t) (y := y) ⟨d, ⟨r, m⟩, h⟩
    exact ⟨_, _, a⟩

lemma up : Open (frame p) := d.widening (band p)

lemma spare : Spare (frame p) := by
  obtain ⟨R, e, b⟩ := broader p
  exact ⟨_, e, d.widening b⟩

lemma ride (m : Duct.Here (frame p).duct q) :
    Ride p (frame p).radius ((frame p).when q) (X.tail q) :=
  ⟨d, ⟨band p, m.labels⟩, d.up.on_span m⟩

lemma any : Duct.Clear (frame p).duct gFinal Ep.z Ep.z := by
  apply d.up.clear d.spare
  intro q m
  obtain ⟨_, _, a, b⟩ := (d.ride m).day
  exact (d.up.sound m a).cost b (a.ordered.trans b)

lemma main (g : Ev (board.Regular p)) :
    Duct.Clear (frame p).duct gFinal (2*a) (fee p) :=
  d.up.clear d.spare fun _ m =>
    d.up.sound m ((d.ride m).day_lamp ((d.ride m).regular g).1 (fee_two p))

lemma slow (m : Duct.Here (frame p).duct q)
    (g : Ev (board.Regular p)) (r : rural ((frame p).duct.emb q)) :
    Duct.Sound (frame p).duct gFinal q (fee p) (fee p) :=
  d.up.sound m ((d.ride m).day_lamp (((d.ride m).regular g).2 r) le_rfl)

lemma route (h : Duct.Inside (frame p).duct x) :
    Road p 0 (x 0) ((frame p).duct.pose x) := by
  suffices g : ∀ q : ℋ (X 4), Duct.Here (frame p).duct q →
      Road p 0 ((frame p).duct.emb q 0) ((frame p).duct.pose ((frame p).duct.emb q)) by
    evrw [←h.eq]; exact g _ h.here
  intro q m
  change Road p 0 _ ((frame p).duct.pose ((frame p).emb q))
  evrw [d.up.pose m]
  exact (d.ride m).road

lemma flat (f : Free p) (m : Duct.Here (frame p).duct q)
    (b : K.Lo 0 (q 0-(frame p).duct.birth)) :
    Ev ((frame p).duct.time =ᶠ[𝓝 ((frame p).duct.emb q)] fun x => x 0) ∧
    K.Bd 0 (fderiv ℝ (jac (frame p).duct.back) ((frame p).duct.emb q)) := by
  change K.Lo 0 (q 0-(gate p).time) at b
  have l : Low (frame p) ((frame p).when q) (X.tail q) :=
    (d.ride m).low f (by vdom [b, d.up.near m])
  exact ⟨l.flat, d.up.low_back m l⟩

end Dock

namespace Terminal
variable (bay : Terminal p g)
include bay

lemma sound (m : Duct.Here (frame p).duct q)
    (h : ¬ K.Lo 0 (q 0-g.time)) :
    Duct.Sound (frame p).duct gFinal q (0.99*a) (0.99*a) := by
  have r := bay.dock.ride m
  have e := r.day_lamp (bay.lamp r (by vdom [h, bay.dock.up.near m])) le_rfl
  exact (bay.dock.up.sound m e).cost (fee_cap p) (fee_cap p)

lemma here : Duct.Here (frame p).duct (X.cons g.time 0) :=
  bay.dock.any.here bay.span (by dominance)

lemma center : H.Bd (-1) ((frame p).duct.emb (X.cons g.time 0)-g.x) := by
  have u := bay.dock.up
  have h := u.fwd_here bay.here
  have e := u.emb_fwd bay.here
  simp only [X.tail_cons, X.cons_zero] at h e
  have b : (frame p).fwd g.time 0-X.cons g.time 0 ≲ H.val ^ (-1:ℝ) :=
    ((bay.now (tag_zero p)).cons
      (show (0 : ℋ (X 3)) ≲ _ from Dom.zero)).congr
      (by evt []; funext i; cases i using Fin.cases <;> simp [Pipe.fwd])
  have l := bay.dock.any.lip bay.here h
  change Ev ((frame p).duct.emb _ = _) at e
  evrw [e] at l
  vdom [l, b, bay.anchor (tag_zero p)]

lemma gated : Gated (frame p).duct g where
  visits := bay.here
  center := bay.center
  near {q} m h := by
    have a : X.tail q ≲ H.val ^ (-0.3:ℝ) :=
      m.labels.trans (by
        change (frame p).radius ≲ _
        dominance only [(band p).upper])
    have b : q-X.cons g.time 0 ≲ H.val ^ (-0.3:ℝ) :=
      ((show q 0-g.time ≲ _ from by dominance only [h]).cons a).congr
        (by evt []; funext i; cases i using Fin.cases <;> simp [X.tail])
    have c := bay.dock.any.lip bay.here m
    have d : (frame p).duct.emb q-g.x ≲ H.val ^ (-0.3:ℝ) := by
      vdom [b, c, bay.center]
    have e := bay.on (x := (frame p).duct.emb q) (by
      change H.Bd _ (((frame p).duct.emb q-g.x) 0)
      vdom [d])
    exact ⟨e, bay.sound m (by dominance only [h])⟩

end Terminal

omit [Running] [Ladder] in
lemma installed [Cur] (p : Port) : Ep.duct p 0 = (frame p).duct := by
  rw [Ep.duct, mark_zero, Duct.shift_zero]; rfl

lemma Dock.good (d : Dock p) : DuctGood p 0 := by
  constructor <;> simp only [installed, zero_add]
  · exact .all rfl
  · exact d.any
  · exact fun h => (d.main h).cost le_rfl (fee_cap p)
  · exact fun h => (d.main (Link.regular (h.mono And.left))).cost le_rfl (fee_thick h)
  · exact .all rfl
  · exact .all rfl
  · exact d.terminal.gated
  · exact fun w => (Link.terminal w).gated
  · exact fun f m b => (d.flat f m b).1
  · exact fun f m b => (d.flat f m b).2

omit [Running] [Ladder] [Epoch] in
/-- Duct construction at epoch zero. -/
public theorem built_now : Usually (∀ p : ℋ Port, Ev (board.HasOut p) → Built p 0) := by
  apply Running.usually.mono
  intro _ _ p out
  have d : Dock p := out.mono Or.inr
  refine ⟨d.good, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [installed, zero_add]
  · exact d.time 0
  · exact Free.stop
  · exact Link.stop
  · exact d.route
  · exact d.terminal.sound
  · exact fun m h r => (d.slow m h r).cost (fee_cap p) (fee_cap p)
  · exact fun m h r => (d.slow m (Link.regular (h.mono And.left)) r).cost (fee_thick h) (fee_thick h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Plant
