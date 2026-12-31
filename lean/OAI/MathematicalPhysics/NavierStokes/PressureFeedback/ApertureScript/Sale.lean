module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Bourse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Slice.Seal
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Sales
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Span
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Delivery
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
import OAI.Analysis.AsymptoticField.DifferentiatedBounds


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Beacon sales for a press

Buy the beacon fee directly with a pulse under a dial at the
probe. Applies both for EP & P and at the Q stations. In Q
the program has already been sliced by station and has a small
plane mismatch.

Clock pulses are controlled on slim caps; amp prices through
the fast caps. Use the wider height of continuation to pay
the energy residual. No pulse completion outside the low/high
interval.
-/

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set Orr LeadingFrame NonlinearStack MovingDomain StressInverse
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

section
variable {d : ProbeBudget}

omit [Params] in
lemma column_zero (s : AsymptoticVector3 → Seat) {V : Stress} {z} (h : V z = 0) :
    column s V z = 0 := by
  rw [column, h, Seat.read_zero]

namespace Press

variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
  {w : World I} {p : Press w J n}
variable {fee : Slot J → ℝ}

abbrev grade (d : ProbeBudget) := d.tier.fee 308 339 543
abbrev skewFee (d : ProbeBudget) := ‖d.tier.tall‖

/-- Offer of a beacon lane, through a score. -/
structure Beam (p : Press w J n) (d : ProbeBudget)
    (i : Fin n) (r : Song AsymptoticVector3) (P : ℝ)
      (ways : Set (AsymptoticVector3 → AsymptoticVector3)) : Prop where
  runway : Runway d
  plaza : Plaza d (p.land i)
  hot : p.hot i ⊆ MovingDomain.fibre d.K d.act
  direct : p.send = fun _ => id
  a : r.a = HarmonicTransfer.Slot.phi 0.001
  b : r.b = HarmonicTransfer.Slot.phi 0.40
  w : r.w = d.dial.beacon⁻¹
  h : r.h = d.tier.tall
  width : ‖r.w‖⁻¹ ≤ d.tier.fee 353 353 700.5
  covers : p.Covers i (fun x => (r.atLabel x).beats) (fun x => (r.atLabel x).licenses (p.seat i x))
  stamp : r.Green (fastRun d (p.land i)) d.U (p.seat i) p.c.mesh P (rateH d)
  watch : BeaconWatch (fastRun d (p.land i)) ways (p.seat i) (rateH d)
  directions : d.tier = .P → bars ⊆ ways

structure Bulb (p : Press w J n) (d : ProbeBudget) (i : Fin n)
    (ways : Set (AsymptoticVector3 → AsymptoticVector3)) (V : Stress) : Prop where
  reg : RegularOn V d.D
  hot : MovingDomain.Inside d.D (univ ×ˢ p.hot i) V
  symm : ∀ z ∈ d.D, (V z)ᵀ = V z
  trace : ∀ z ∈ d.D, (V z).trace = 0
  watch : Watch (fastRun d (p.land i)) ways V (grade d)
  off : Watch (fastRun d (p.land i)) ways (offAxis (p.seat i) V) (skewFee d)

variable [HarmonicTransfer.FarApart] {i : Fin n} {r : Song AsymptoticVector3}
  {P : ℝ} {ways : Set (AsymptoticVector3 → AsymptoticVector3)}

namespace Beam

variable (b : p.Beam d i r P ways)
include b

lemma price :
    r.price (d.tier.diagnose * ((rateH d) ^ 100 * grade d)) ≤ tab d := by
  rw [Song.price, div_eq_mul_inv, ← inv_pow]
  unfold rateH
  ratify d.tier [b.width]

lemma limit :
    (rateH d) ^ 1000 * d.tier.diagnose *
      max (‖r.h‖ * grade d) (skewFee d) * d.tier.G ≤ 1 / 2 := by
  rw [b.h]
  unfold rateH skewFee
  ratify d.tier [smallTwo]

variable [HarmonicTransfer.Return.Baseline]
variable {V : Stress} {wave : 𝓡 → 𝓡}

theorem sell [StressInverse.Law] (o : p.Open d fee) (hd : d.World)
    (hv : p.Bulb d i ways V) (hf : RayPacket d wave) :
    p.Sells d fee (Slice.pulse wave V) := by
  have h := hd.toClimate
  have ho := hd.office
  have k := b.runway
  have sub := fast_inside h k b.plaza
  obtain ⟨f, s, he⟩ := buyFast b.stamp
    (A := d.tier.diagnose) (wave := wave) (e := low) (g := d.high)
    (by rw [b.w, b.h]; exact hf)
    (b.a.symm ▸ k.margins.1) k.margins.2.1 (b.b.symm ▸ k.margins.2.2)
    (b.a.symm ▸ k.gaps.1) (b.b.symm ▸ k.gaps.2) hv.watch b.watch.grad b.watch.X b.watch.N b.watch.Q
    (fun _ hz => hv.symm _ (sub hz)) (fun _ hz => hv.trace _ (sub hz)) hv.off
  have bt := b.covers.bottle b.stamp.run.land s.volume b.price (fun x hx hn =>
    s.silent x hx fun t ht => column_zero _ <|
      hv.hot.eq_zero (sub ⟨ht, hx⟩) (fun hz => hn hz.2))
  obtain ⟨T, hv', ha⟩ := o.direct hd bt b.direct b.covers.match_
  have hr := hv'.1
  have hp := pulse_reg h hf hv.reg
  have inside := (o.market i).inside
  have supp : MovingDomain.Inside d.D (scan ×ˢ p.hot i) (T - Slice.pulse wave V) := by
    rintro ⟨t, x⟩ hz hn
    have ht := h.time hz
    rw [Pi.sub_apply, Slice.pulse] at hn
    have hot : x ∈ p.hot i := by
      by_contra nx
      rw [(ha x t ht).2 nx, hv.hot.eq_zero hz (fun hm => nx hm.2),
        smul_zero, sub_self] at hn
      contradiction
    refine ⟨fast_scan k (not_not.mp fun nt => hn ?_), hot⟩
    rw [hf.support _ nt, zero_smul, sub_zero, (ha x t ht).1 (inside hot)]
    exact s.compact x (inside hot) t ht nt
  refine ⟨hp, Isle.Sells.carry ho (Motor.Carry.covered ho hr ?_) hv'⟩
  rw [← ho.stress_sub hr hp]
  rw [b.w] at he
  refine rebateFast h ho k b.plaza (hr.sub hp) ?_
    (supp.weaken (prod_mono subset_rfl inside)) he ?_ b.limit b.directions
  · intro z hz hn
    obtain ⟨ht, hx⟩ := supp hz hn
    exact ⟨(h.layout.omega _ (k.days ht)).2.ge (b.hot hx), scan_late k ht, trivial⟩
  · rintro ⟨t, x⟩ hz
    rw [Pi.sub_apply, (ha x t (k.days hz.1).1).1 hz.2]; rfl

end Beam

end Press

end

open PortEnvironment Motor Press

/-!
## Ordinary sales

From estimates on a slow window, together with silence of
the supply. In both P and Q we can take the deviator of the
window error; this doesn't change the receipt or cost extra.
-/

section

variable [HarmonicTransfer.Return.Baseline]

structure Demand (d : ProbeBudget) (land hot : Set AsymptoticVector3) (V : Stress) : Prop where
  world : d.World
  plaza : Plaza d land
  subset : hot ⊆ land
  body : hot ⊆ d.body
  reg : RegularOn V d.D
  inside : MovingDomain.Inside d.D (d.late ×ˢ hot) V

namespace Demand

variable {d : ProbeBudget} {land hot : Set AsymptoticVector3} {V : Stress}
variable (m : Demand d land hot V)
include m

lemma mem {z} (hz : z ∈ (slowRun d land).sheet.dom) : z ∈ d.D :=
  m.world.era_sub hz.1.1 (m.plaza.subset hz.2)

lemma quiet {x t} (hx : x ∈ land) (hn : t ∉ d.late) :
    Silent (slowRun d land) V x t :=
  fun _ h le => m.inside.eq_zero (m.mem ⟨h, hx⟩) (fun a => hn (ProbeBudget.late_upper le a.1))

lemma cold {x} (hx : x ∈ land) (hn : x ∉ hot) :
    ∀ t ∈ (slowRun d land).time.dom, V (t, x) = 0 :=
  fun _ h => m.inside.eq_zero (m.mem ⟨h, hx⟩) (fun a => hn a.2)

lemma sell [HarmonicTransfer.FarApart] [StressInverse.Law]
    {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
    {w : World I} {p : Press w J n} {fee}
    {T U : Stress} (hs : p.Sells d fee T)
    (e : ∀ x t, t ∈ d.U →
      (x ∈ land → T (t, x) = U (t, x)) ∧ (x ∉ hot → T (t, x) = 0))
    (causal : ∀ x ∈ land, ∀ t ∈ d.U, Silent (slowRun d land) V x t → U (t, x) = 0)
    (err : MovingDomain.LineExtensionBound (slowRun d land).sheet (deviator ∘ (U - V)) (1 / 2)) :
    p.Sells d fee V := by
  have h := m.world.toClimate
  have ho := m.world.office
  refine ⟨m.reg, Isle.Sells.carry ho (Carry.dev ho hs.1 m.reg ?_) hs⟩
  have ht : MovingDomain.Inside d.D (d.late ×ˢ hot) T := by
    rintro ⟨t, x⟩ hz hn
    obtain ⟨eu, ec⟩ := e x t (h.time hz)
    have hx := not_not.mp (fun nx => hn (ec nx))
    have hl := m.subset hx
    exact ⟨not_not.mp (fun nt =>
      hn ((eu hl).trans (causal x hl t (h.time hz) (m.quiet hl nt)))), hx⟩
  have hi : MovingDomain.Inside d.D (d.late ×ˢ hot) (deviator ∘ (T - V)) := by
    intro z hz hn
    exact (ht.sub m.inside) hz fun he => hn ((congrArg deviator he).trans deviator_zero)
  refine rebateFloor h ho
    ((Window.slow h m.plaza).pay h (Asymptotic.RegOn.deviator (hs.1.sub m.reg)) ?_ err ?_)
    (hi.weaken (prod_mono subset_rfl m.body))
  · intro z hz hn
    obtain ⟨ht', hx⟩ := hi hz hn
    exact ⟨⟨h.time hz, ProbeBudget.late_active ht'⟩, m.subset hx⟩
  · rintro ⟨t, x⟩ hz
    rw [Function.comp_apply, Pi.sub_apply, (e x t hz.1.1).1 hz.2]; rfl

end Demand
end

/-!
## Sales of P actuators

The beacon instruction runs twice (EP and RP).
The P-alone ordinary instruction involves both clearances, so
instead of buying lane by lane we buy the combined output under
transmission and directly levy a stress refund on the deviator.
-/

section
variable [Badge] [HarmonicTransfer.FarApart]

section I

variable {d : ProbeBudget}

omit [Badge] [HarmonicTransfer.FarApart] in
lemma spin (x) : (frameI x).d = O2.spin x :=
  show _ + (0 : 𝓡) • PolarPhase.P.A x = _ by rw [zero_smul, add_zero]

omit [HarmonicTransfer.FarApart] in
lemma blank (s : StampI d) (hn : d.tier ≠ .K)
    {M} (a : Armor d chiP M) :
    Watch (fastRun d landI) bars (offAxis (seatI d) M) (skewFee d) := by
  have hz : EqOn (offAxis (seatI d) M) 0 (scan ×ˢ landI) := by
    rintro ⟨t, x⟩ p
    apply Seat.plane_read ((s.stamp.scene x p.2).valid t (s.stamp.active p.1))
    change M (t, x) *ᵥ (MovingDomain.frame d.Y (t, x) *ᵥ (frameI x).d) = 0
    rw [spin, a.plane hn]
  have op := s.stamp.run.time.open_dom.prod s.stamp.run.land.open_dom
  have h := (LineExtensionBound.zero (Y := AsymptoticVector3)
    (fastRun d landI).sheet).mono (norm_nonneg d.tier.tall)
  refine ⟨h.congr hz, fun v _ => h.congr fun p hp => ?_⟩
  rw [dirDerivWithin_congr_open op hp hz]
  exact dirDerivWithin_const _ _

lemma watchI (h : d.Climate) (hn : d.tier ≠ .K)
    {M} (a : Armor d chiP M) :
    Watch (fastRun d landI) bars M (grade d) := by
  have f := fast_thick d landI
  have k : d.tier.G ≤ grade d := by ratify d.tier []
  refine ⟨(a.loan.restrict f).mono k, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (((a.anchor i).loan.restrict f).mono k).congr fun z _ => by
    rw [ProbeBudget.anchored, ProbeBudget.basis, h.columns.simple hn,
      jacobianWithin_id, inv_one, Matrix.one_mulVec]

variable [HarmonicTransfer.Return.Baseline] [StressInverse.Law]

theorem saleI
    {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    {w : World I} {a B} {u : Isle w J} {clk prb}
    (h : d.World) (s : StampI d) (hn : d.tier ≠ .K)
    {speed : Slot J → ℝ}
    (o : (Press.mk scoreI a B u clk prb (fun _ => landI)
      (fun _ => hotI) (fun _ => seatI d) (fun _ => id)).Open d speed)
    (clock : (chirpI d).w = d.dial.beacon⁻¹)
    (hot : d.act ∈ d.U → hotI ⊆ MovingDomain.fibre d.K d.act)
    {m : Masks} (hm : d.Masked m) (ha : ∀ i, Armor d chiP (m i))
    {f} (hf : d.Fast f) :
    u.Shell B {prb} d speed (d.stress (broadcast m f)) := by
  refine (Isle.Sells.waves o.portfolio h.office (fun i => ?_)).2
  refine Beam.sell (i := 0) (r := chirpI d) (P := price 354) (ways := bars)
    ?_ o h ?_ (hf i)
  · refine ⟨s.runway, s.plaza, hot h.timing.act_days.1, rfl,
      rfl, rfl, clock, rfl, ?_, ⟨rfl, ?_⟩, s.stamp, s.toBeaconWatch, fun _ => subset_rfl⟩
    · change ‖(cpowN _)⁻¹‖⁻¹ ≤ _
      ratify d.tier []
    · intro x hx b hb p hp
      change |(p - 0) / widthP| ≤ _
      simpa only [sub_zero] using s.reaches x hx b hb p hp
  · refine ⟨(hm i).loan.reg (h.toClimate.ok.sheet), ?_, fun z _ => (ha i).symm z,
      fun z _ => (ha i).trace z, watchI h.toClimate hn (ha i), blank s hn (ha i)⟩
    intro z hz nm
    have ht := ((ha i).support nm).2
    rw [ite_eq_right hn] at ht
    exact ⟨trivial, (by norm_num : (0.74 : 𝓡) ≤ 3 / 4).trans ht⟩

end I

section O

wvariable StampsP BourseP RP.Hosted StressInverse.Law

theorem saleO (body : RP.desk.body = hotO) {V} (hv : RP.desk.Slow V) :
    steady.Sells RP.desk speedRP V := by
  have o := BourseP.steady
  have g := StampsP.stamp
  have p := StampsP.plaza
  have h := RP.Hosted.desk_world.toClimate
  have m : Demand RP.desk landO hotO V :=
    ⟨RP.Hosted.desk_world, p, (o.market 0).inside, body.ge,
      hv.loan.reg h.ok.sheet, hv.inside.weaken (prod_mono subset_rfl body.le)⟩
  have sub := slow_paid h p
  obtain ⟨f, s⟩ := buyPier (R := RP.desk.tier.smooth * RP.desk.tier.issue) g
    ⟨(hv.paid.restrict sub).mono (by ratify RP.Hosted.tier []), hv.dot.restrict sub⟩
    (fun _ hz => hv.symm _ (sub.dom hz).1)
    (fun _ hx => m.quiet hx (ProbeBudget.Climate.before_act le_rfl))
  have bot (i) : steady.Bottle RP.desk i (f i) := by
    refine Covers.bottle ⟨rfl, ?_⟩ (g.stamp i).run.land (s.volume i) ?_ ?_
    · intro x hx b hb r hr
      change |(r - 0) / widthP| ≤ _
      simpa only [sub_zero] using StampsP.reaches i x hx b hb r hr
    · simp only [Scroll.price, pierO, scrollO, flowO, rateH]
      ratify RP.Hosted.tier []
    · intro x hx nh
      exact s.silent x hx (m.cold hx nh) i
  obtain ⟨T, hT, e⟩ := freight RP.Hosted.desk_world bot
  refine m.sell hT e s.support (s.deviator.mono ?_)
  simp only [Scroll.error, pierO, scrollO, flowO, rateH]
  ratify RP.Hosted.tier [smallTwo]

end O

omit [Scale] [Params] [Badge] [HarmonicTransfer.FarApart] in
public theorem billP :
    WStep (HarmonicTransfer.FarApart Lamp StressInverse.Law
      CoupledStages.Assigned CoupledStages.Hosted RP.Assigned RP.Hosted
      StampsP BourseP) (CounterEP : CounterRP) := by
  filter_upwards with p
  intros
  have hot : hotI ⊆ yard 6.23 := fun _ hx =>
    (Lamp.landI (Or.inl ((by norm_num : (0.25 : 𝓡) ≤ 0.74).trans hx))).1
  refine ⟨⟨fun m hm ha _ hf => ?_⟩, ?_⟩
  · refine saleI (CoupledStages.Hosted.desk_world .duo) StampsP.ep
      (by rw [CoupledStages.Hosted.tier]; decide) BourseP.early ?_ ?_ hm ha hf
    · rw [CoupledStages.Assigned.assignment]; rfl
    rw [CoupledStages.Assigned.assignment]
    exact fun ht _ hx =>
      ⟨ht, yard_mono (by norm_num : (6.23 : ℝ) ≤ 6.28) (hot hx)⟩
  refine ⟨fun m hm ha _ hf => ?_, fun _ hv =>
    (saleO (by rw [RP.Assigned.assignment]; rfl) hv).2⟩
  refine saleI RP.Hosted.desk_world StampsP.rp
    (by rw [RP.Hosted.tier]; decide) BourseP.focus ?_ ?_ hm ha hf
  · rw [RP.Assigned.assignment]; rfl
  rw [RP.Assigned.assignment]
  exact fun ht _ hx =>
    ⟨ht, yard_mono (by norm_num : (6.23 : ℝ) ≤ 7) (hot hx)⟩

end

/-!
## Sales of K actuators

Here lane locations depend on the slice:
transactions take the already sliced commands. The plane is
accurate at actuator widths, as is the energy identity needed to
use ordinary sales despite a mismatch.

Buy beacon and ordinary independently; across lane and channel
we merge tickets at one probe slot and add the carried receipts,
without accumulating a candidate change in this step.
-/

open FinalInsertion
open PolarPhase (pr)

section

variable {dark : Bool}

wvariable InsertionBounds Badge StampsQ

lemma runway : Runway (desk dark) := { StampsQ.runway with }

lemma plaza (i) : Plaza (desk dark) (landQ i) := { StampsQ.plaza i with }

end

section
wvariable Settled

lemma bodyQ (dark) : (desk dark).body = yard 6.38 := by rw [station_eq]; rfl

end

section

wvariable StationLaw InsertionBounds
variable {dark : Bool} {V : Stress}

lemma offAxisRate (h : (desk dark).Climate) (i : Fin 6)
    {k : Run AsymptoticVector3} {a}
    (L : Light k a (seatQ i) (rateH (desk dark)))
    (sub : k.sheet.dom ⊆ (desk dark).D)
    (sg : ∀ x ∈ k.land.dom, (seatQ i x).Good (desk dark).U)
    (hl : MovingDomain.LineExtensionBound k.sheet (Slice.mismatch (desk dark) i V) (pr 556)⁻¹) :
    MovingDomain.LineExtensionBound k.sheet (offAxis (seatQ i) V)
      (rateH (desk dark) * (pr 556)⁻¹) := by
  refine (L.iD.smul hl).neg.congr ?_
  rintro ⟨t, x⟩ hz
  have Ω : ((seatQ i x).frame t).Ω = -1 := by
    change ((frameQ i).push (MovingDomain.frame (desk dark).Y (t, x))).Ω = _
    rw [GramTriple.push_Ω, h.move.vol _ (sub hz), one_mul, frameQ_orientation]
  rw [offAxis, Seat.off_axis ((sg x hz.2).valid t (h.time (sub hz))), Ω,
    neg_one_smul]
  rfl

end

section

wvariable FinalInsertion.Room Radio InsertionBounds Stage Gates Badge HarmonicTransfer.Material.Farm
  LaunchLabels.Address HarmonicTransfer.BufferedCylinder.Day
  Cadence.Act Collars

lemma beats_fast (i) (x) : (pressQ.lane (cyan i)).beats x =
    ((airQ (cyan i)).atLabel x).beats := by
  change Beats.mk (topQ _) (fun b => rateQ _ b x) = _
  simp only [topQ, rateQ, both_cyan]
  rfl

lemma beats_slow (i) (x) : (pressQ.lane (ord i)).beats x = scrollQ.beats := by
  change Beats.mk (topQ _) (fun b => rateQ _ b x) = _
  simp only [topQ, rateQ, both_ord]
  rfl

wvariable Settled StationLaw Lamp StampsQ
variable [HarmonicTransfer.FarApart] {dark : Bool}

lemma beam (h : (desk dark).Climate) (i) :
    pressQ.Beam (desk dark) (cyan i) (airQ (cyan i)) (speeds 2) ∅ := by
  have g := StampsQ.fast i
  refine ⟨runway, plaza _, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, g,
    ⟨⟨g.old.grad, by simp⟩, ⟨g.old.X_dir, by simp⟩, ⟨g.old.N, by simp⟩,
    ⟨g.old.Q, by simp⟩⟩, by rw [desk_tier]; simp⟩
  · intro x hx
    obtain ⟨hx, he⟩ := hx
    rw [both_cyan] at he
    have bright : x ∈ bright chiQ :=
      Or.inl ((by norm_num : (0.25 : 𝓡) ≤ 0.74).trans he)
    have ht := h.timing.act_days.1
    rw [station_eq] at ht ⊢
    exact ⟨ht, yard_mono (by norm_num : (6.44 : ℝ) ≤ 7.2) (Lamp.cyan bright).1,
      Or.inr (StationLaw.inner _ (StationLaw.mono _ (by norm_num) hx))⟩
  · rw [station_eq]; rfl
  · rw [desk_tier]; rfl
  · rw [desk_tier]
    change ‖(cpowN _)⁻¹‖⁻¹ ≤ _
    trop
  · exact ⟨funext (beats_fast i), StampsQ.reaches_fast i⟩

omit [Lamp] in
lemma bulb_ok (h : (desk dark).Climate) {i V} (hv : Slice.Beacon (desk dark) i V) :
    pressQ.Bulb (desk dark) (cyan i) ∅ V := by
  have g : (airQ (cyan i)).Green (fastRun (desk dark) (landQ (cyan i))) (desk dark).U
      (seatQ (cyan i)) meshQ (speeds 2) (rateH (desk dark)) := StampsQ.fast i
  have l := plaza (dark := dark) (cyan i)
  have s := fast_world h l
  refine ⟨hv.reg, ?_, hv.symm, hv.trace, ⟨(hv.size.restrict s).mono ?_, by simp⟩,
    ⟨(offAxisRate h _ g.old (fast_inside h runway l) g.scene
      (hv.mismatch.restrict s)).mono ?_, by simp⟩⟩
  · intro z hz hn
    obtain ⟨_, hx, hx'⟩ := hv.sleeve hz hn
    refine ⟨trivial, hx, ?_⟩
    rw [both_cyan]
    exact hx'
  · rw [grade, desk_tier]
  · unfold skewFee rateH budget
    rw [desk_tier]
    trop

end

section

wvariable StampsQ StationLaw BourseQ Settled HarmonicTransfer.FarApart StressInverse.Law
variable {dark : Bool}

theorem ordinary (h : (desk dark).World) {i V} (hv : Slice.Ordinary (desk dark) i V) :
    pressQ.Sells (desk dark) (fun _ => fee) V := by
  have o := BourseQ.active dark
  have hc := h.toClimate
  have l := plaza (dark := dark) (ord i)
  have sub := slow_world hc l
  have g : scrollQ.Green (slowRun (desk dark) (landQ (ord i))) (desk dark).U
      (seatQ (ord i)) meshQ (speeds 2) (rateH (desk dark)) := StampsQ.slow i
  let d := desk dark
  have hot : MovingDomain.Inside d.D (d.late ×ˢ hotQ (ord i)) V := by
    intro z hz hn
    obtain ⟨ht, hb, hx⟩ := hv.support hz hn
    refine ⟨ht, hx, ?_⟩
    rw [both_ord]
    exact (bodyQ dark).le hb
  have body : hotQ (ord i) ⊆ d.body := by
    rintro _ ⟨_, hx⟩
    rw [both_ord] at hx
    exact (bodyQ dark).ge hx
  have m : Demand d (landQ (ord i)) (hotQ (ord i)) V :=
    ⟨h, l, (o.market _).inside, body, hv.reg, hot⟩
  have off := offAxisRate hc _ g.old
    (fun _ hz => m.mem hz) g.scene (hv.mismatch.restrict sub)
  have cheap : rateH (desk dark) * (pr 556)⁻¹ ≤ (pr 555)⁻¹ := by
    unfold rateH budget
    rw [desk_tier]
    trop
  obtain ⟨f, s, he⟩ := buySlow g (hv.size.restrict sub) (hv.dot.restrict sub)
    (fun _ hz => hv.symm _ (m.mem hz))
    (fun _ hx => m.quiet hx (ProbeBudget.Climate.before_act le_rfl)) (off.mono cheap)
    ((hv.energy.restrict sub).mono (by trop))
  have cover : pressQ.Covers (ord i) (fun _ => scrollQ.beats)
      (fun x => scrollQ.licenses (seatQ (ord i) x)) :=
    ⟨funext (beats_slow i), StampsQ.reaches i⟩
  have bot : pressQ.Bottle (desk dark) (ord i) f := by
    refine cover.bottle g.run.land s.volume ?_ ?_
    · simp only [Scroll.price, scrollQ, flowQ, rateH, budget, tab, desk_tier]
      trop
    · exact fun x hx nh =>
        s.silent x hx fun _ ht => column_zero _ <|
          m.cold hx nh _ ht
  obtain ⟨T, hT, ee⟩ := o.direct h bot rfl cover.match_
  refine m.sell hT ee (fun x hx t ht q =>
    s.causal x hx t ht (fun u hu le => column_zero _ (q u hu le))) ((Loan.deviator he).mono ?_)
  simp only [scrollQ, flowQ, rateH, budget, desk_tier]
  trop [smallTwo]

variable [Lamp]

theorem bothSales (b : Slice.Deal (desk dark)) (h : (desk dark).World) {m : Masks} {S f}
    (hm : (desk dark).Masked m) (ha : ∀ j, Armor (desk dark) chiQ (m j))
    (hs : (desk dark).Slow S) (hf : (desk dark).Fast f) :
    Radio.isle.Shell (flag true) {1} (desk dark) (fun _ => fee)
      ((desk dark).stress S + (desk dark).stress (broadcast m f)) := by
  have h' := h.toClimate
  have ho := h.office
  have o := BourseQ.active dark
  refine Isle.Shell.add o.portfolio ho ?_ (Isle.Sells.waves o.portfolio ho (fun j => ?_)).2
  · obtain ⟨V, hV, g⟩ := b.ordinary S hs
    exact Isle.Sells.carry ho g (Isle.Sells.sum o.portfolio ho (fun i => ordinary h (hV i)))
  · obtain ⟨V, hV, g⟩ := b.beacon _ _ (ha j) (hm j).inside (hf j)
    refine ⟨pulse_reg h' (hf j) ((hm j).loan.reg h'.ok.sheet), ?_⟩
    exact Isle.Sells.carry ho g (Isle.Sells.sum o.portfolio ho
      (fun i => (beam h' i).sell o h (bulb_ok h' (hV i)) (hf j)))

end

omit [Scale] [Params] in
public theorem billQ :
    WStep (HarmonicTransfer.FarApart Badged Lamp StressInverse.Law StationLaw Settled Atlas.Publish
      StampsQ BourseQ YardLaws Cadence.GridOK HarmonicTransfer.BufferedCylinder.Dates
        HarmonicTransfer.BufferedCylinder.PaidOK ReferenceMotion.Days Cadence.Depth₁
      Atlas.Poster Atlas.Premium CollarLaw) (: Sales) := by
  filter_upwards with p
  intros
  constructor
  intro dark
  have h := Atlas.Publish.world dark
  have b := Slice.deal (Slice.Base.make h.toClimate (desk_tier dark) runway)
  obtain ⟨m, hm, ha⟩ := Atlas.Publish.loaded dark chiQ Badged.stationQ
  refine ⟨m, hm, ?_⟩
  intro S w hs hw
  exact bothSales b h hm ha hs hw

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
