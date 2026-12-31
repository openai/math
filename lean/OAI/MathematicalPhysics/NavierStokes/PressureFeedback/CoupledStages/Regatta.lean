module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Charter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Counter
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyRegister
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year

/-!
# EP island campaigns

Certify through the tray cuts for each of the formations.
This grants solver terms and leading marketing as well as
presence inside the core at any active gate.

Broker: E always sells slow; fast sale comes also from E
at first (Ghost and Proto) and then moves to I.
* Ghost boot: absolute coverage of the E bias plus circle
  receipt. Its deficit supplied in deviatoric terms.
* Proto boot: provisional bias for the Duo increment.
  At Duo this is an ordinary leadership price; here we must
  extend a temporal bill to wider widths using GiftEP.

Completion of the EP branch and tree guarantees.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open HarmonicTransfer (FarApart)

namespace CoupledStages

open Reserve
open Formation StressInverse

/-!
## A formation through any stage

Run through the requested cut; one different twist than P
is that support claims may be tighter in an earlier stage.
Namely in Ghost (and only there) we tighten the core.

`Regatta P s` licenses through stage `s`, with its core and
prices, including dressing for any earlier tray (but in
the same core and prices). Rigging is always legal, giving
admission through the initial reserve-only stage. For
later stages we'll need the seam estimates.
-/

section
variable [Scale] [Calendar] [StageGeometry]

/-- Ratchets disregard core tightening. -/
theorem flag_ratchet {s i f} :
    (flag s).Ratchet i f ↔ banner.Ratchet i f := by
  constructor <;> rintro ⟨⟨a, b, c⟩, d, e⟩ <;> exact ⟨⟨a, b, c⟩, d, e⟩

theorem flag_plays {s n x} (hx : banner.Plays n x) : (flag s).Plays n x :=
  fun i hi => ⟨flag_ratchet.mpr (hx i hi).toRatchet, (hx i hi).small⟩

theorem flag_wallet [Params] (s) :
    wallet s = (flag s).wallet (CoupledStages.speed s) := by
  simp only [wallet, Banner.wallet, flag_ratchet]
  rfl

end

section
variable [Scale] [p : Params]

lemma fund_reserve (s : Stage) : ∀ i ∈ wares .ghost, Reserve.speed ≤ CoupledStages.speed s i :=
  fun _ hi => (speed_early _ _ (Finset.mem_filter.mp hi).2).ge

variable [Calendar] [StageGeometry] [Circle]

abbrev coast (s : Stage) (u : Isle world 16) (_ : Slot 16) := u.shore ⊆ (flag s).core

abbrev Regatta (P : Parts) (s : Stage) :=
  P.arrangement.Launchpad (flag s) (pantry s) terms (p.B 363) (coast s) s.cut

omit [Circle] in
theorem stage_lane {u : Isle world 16} {s lo hi a}
    (r : u.Ready (flag s) (pantry s) terms a hi) (le : a ≤ p.B 363)
    (start : u.start = lo) (shore : u.shore ⊆ (flag s).core) :
    Lane (flag s) (pantry s) terms (p.B 363) (coast s) u lo hi where
  start := start
  also _ _ _ := shore
  ready i lo hi :=
    let step := r i lo hi
    { step with
      issue.bill := by
        obtain ⟨v, c, hk, hq, ha, cp, cm⟩ := step.issue.bill
        exact ⟨v, c, hk, hq, ha.trans le, cp, cm⟩ }

section
wvariable Anchored Shape HasStageBounds Datebook Reserve.Ready FarApart

theorem rigging (P : Parts) (s : Stage) :
    P.arrangement.Rigging (flag s) (pantry s) terms (p.B 363) (coast s) := by
  have d := Ready.deployment
  refine {
    setup := Shape.setup _
    pan := Shape.heading _
    ell := HasStageBounds.surface.ell
    budget i := Real.exp_le_exp.mp (PolarPhase.EP.step i).1
    plays h := flag_plays h.1
    order := by change cut < 13; decide
    sales := ?_
    first := stage_lane (d.ready s) (by tfast) d.start ?_
    pref := d.base.symm ▸ Shape.pref s
    cost := d.base.symm ▸ (Anchored.price s).mono (by tfast)
  }
  · intro t i hi
    cases t
    · have a : i.succ ≤ cut := (Finset.mem_filter.mp hi).2
      exact ⟨(ite_eq_left a).symm, a, fun e =>
        ((by decide : ¬ (13 : Node 16) < cut) (e.trans_le a)).elim⟩
    · exact (Finset.notMem_empty i hi).elim
    · obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨rfl, by change (13 : Node 16) ≤ 17; decide,
        fun e => (lt_irrefl _ e).elim⟩
  · simp only [Parts.arrangement, d.shore, flag, Datebook.core, HasStageBounds.core]
    split
    · exact Subset.rfl
    · exact yard_mono (by norm_num)

theorem start_regatta (P) : Regatta P .ghost :=
  (rigging P .ghost).first_stage

end

/-! ## Brokers -/

variable [Isle.Theory] [Return.Baseline] [FarApart]

lemma sale {P : Parts} {s t} (h : Regatta P s)
    {x fee R} (hx : P.program.Fine s x) (le : t ≤ s)
    (sell : (P.arrangement.island t).Shell banner (wares t) (desk s) fee R)
    (fund : ∀ i ∈ wares t, fee i ≤ CoupledStages.speed s i) :
    Motor.Deal (desk s) (wallet s) x s.radius (P.program.leader s) R := by
  obtain ⟨k, hk, paid⟩ := sell
  rw [flag_wallet]
  exact h.deal P.separated Playbill.cut_mono le hx (speed_nonneg s)
    ⟨k, fun i hi => ⟨flag_ratchet.mpr (hk i hi).1, (hk i hi).2⟩, paid⟩ fund _

variable [PantryAPI] [SolverTheory]
wvariable Reserve.Ready Hosted StressInverse.Law

theorem purpose {P s t} (h : Regatta P s) (le : t ≤ s) {fee m}
    (mask : (desk s).Masked m)
    (fast : ∀ w, (desk s).Fast w →
      (P.arrangement.island t).Shell banner (wares t) (desk s) fee
        ((desk s).stress (broadcast m w)))
    (fund : ∀ i ∈ wares t, fee i ≤ CoupledStages.speed s i) :
    Purpose s P.program := by
  have good : (wallet s).Good := flag_wallet s ▸ h.pan.ok.wallet_good (speed_nonneg s)
  exact {
    good := good
    mono le _ := Parts.mono le
    ball _ := Parts.ball
    shore i e _ hz active :=
      let a := h.pass i e
      a.also (a.step.shore (h.pan.fits.W.symm.subset hz.1) active)
    service {u} early := by
      rw [flag_wallet, ← Ready.deployment.base]
      refine (h.mono (Playbill.cut_mono early)).service (tariff u) _ (Real.exp_pos _).le ?_
      intro i e
      have v := ((h.pass i (e.trans (Playbill.cut_mono early))).step.issue.play .zero).loud
      rw [Reed.voice_zero] at v
      exact v
    broker hx := ⟨m, mask, fun _ w slow high =>
      Motor.Deal.add (Hosted.desk_world _).office good
        (sale h hx (Playbill.ghost_le _) (Ready.slow slow) (fund_reserve s))
        (sale h hx le (fast w high) fund)⟩
  }

theorem Regatta.early {P s} (h : Regatta P s) (ne : s ≠ .duo) :
    Purpose s P.program :=
  let ⟨_, mask, fast⟩ := Ready.fast ne
  purpose h (Playbill.ghost_le _) mask fast (fund_reserve s)

wvariable Harp Voucher ApertureScript.Badged ApertureScript.CounterEP

theorem Regatta.late (h : Regatta castParts .duo) : Purpose .duo castParts.program := by
  obtain ⟨_, mask, armor⟩ := Hosted.loaded .duo _ ApertureScript.Badged.stationP
  refine purpose h le_rfl mask (ApertureScript.CounterEP.focus _ mask armor) ?_
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact le_rfl

end

/-! ## Ghost boot -/

open MovingDomain

section
variable [Scale] [Params] [Return.Baseline] [StressInverse.Law]

/-- Lifting deviatoric rough credit to a full stress + circle call. -/
theorem circle {d : ProbeBudget} (hd : d.World)
    {S X r} (hs : RegularOn S d.D)
    (h : d.Rough (deviator ∘ (S - X • d.circleS)) X r) :
    Motor.Covered d ((0, X, 0) + d.stress S) r := by
  have g := Motor.Covered.circle hd.office h
  have reg : RegularOn (X • d.circleS) d.D := .smul (.const _) hd.office.circle
  rwa [hd.office.stress_add (h.loan.reg hd.layout.ok.sheet) reg,
    hd.office.stress_dev (S := S - X • d.circleS) (hs.sub reg),
    hd.office.stress_sub hs reg, sub_add_cancel] at g

wvariable Hosted Shape Motor.Canteen

omit [StressInverse.Law] in
theorem regular {s P} (h : Purpose s P)
    {t x} (le : t ≤ s) (hx : P.Fine t x) :
    RegularOn (P.take t x) (desk s).D :=
  let bill := (h.service le).item hx ⟨Shape.pref s, (pantry s).stock.F.refl⟩
  let world := Hosted.desk_world s
  let loan := ((Shape.matched s).service world.toClimate).loan
    (fun i j => (bill.locL i j).2) bill.cost
  loan.reg world.layout.ok.sheet

end

public theorem bud [Isle.Theory] [PantryAPI] [SolverTheory] :
    WStep (FarApart StressInverse.Law Motor.Canteen Datebook Hosted Anchored HasStageBounds Shape
      Reserve.Ready Circle Slot.Stress) (Branch BranchPlan : Bud) := by
  filter_upwards
  intros
  have purpose := (start_regatta blanks).early (by decide)
  have fine : blanks.program.Fine .ghost 0 := ⟨.zero, by simp⟩
  let b : Branch := ⟨blanks.program⟩
  refine ⟨b, ⟨rfl⟩, ?_⟩
  constructor
  · exact purpose
  · exact fine
  · exact circle (Hosted.desk_world _) (regular purpose le_rfl fine) Ready.bias
  · intro x hx F
    change Geo.Ghost.Quote (fun p => world.pathF p.2 (blanks.arrangement.F x cut) p.1)
    rw [Formation.before x (show cut ≤ blanks.arrangement.m from le_rfl)]
    exact Ready.deployment.geometry (hx.1.legal le_rfl)

/-!
## Cost of the EP seam

Narrow temporal gauge to Duo; compare actual
Ghost exit to the reserve reference at the voucher dial,
then to that reference at any dial in the final tray.
The **seam** is paid once (after I). Also certify G
as a base for the ordinary island; for true-rate
agreement use the actual Ghost run's motion, with
the yaw chosen separately at each site.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (front)

section
variable [Scale] [p : Params]

omit p in
theorem narrow {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (L : MovingDomain.Ledger X) (c : MovingDomain.Clock) (h : ∀ t, c.width t ⊆ L.clock.width t) :
    ({ L with clock := c } : MovingDomain.Ledger X).sheet.Sub L.sheet :=
  ⟨subset_rfl, fun _ _ v => Or.imp (fun a => ⟨a.1, h _ a.2⟩) id v⟩

wvariable Datebook

/-- Ghost→Duo temporal narrowing. -/
theorem shrink [FarApart] [PantryAPI]
    (hd : Playbill.ghost.dial.OK) (ok : ∀ s, (pantry s).OK)
    {F b} (h : (pantry .ghost).stock.F.B F b) :
    (pantry .duo).stock.F.B F b := by
  let g := pantry .ghost
  let d := pantry .duo
  have sub : Playbill.duo.dial.Sub Playbill.ghost.dial := PortEnvironment.Launch.step₂
  have sheet : d.ledger.sheet.Sub g.ledger.sheet := by
    unfold d g
    rw [Datebook.ledger, Datebook.ledger]
    exact narrow (Playbill.front .Ghost) (Playbill.front .Duo).clock (sub.width hd)
  have span (t) : d.ledger.clock.span t ≤ g.ledger.clock.span t := by
    unfold d g
    rw [Datebook.ledger, Datebook.ledger]
    exact sub.span hd t
  have day (t) : (d.ledger.day t).sheet.Sub (g.ledger.day t).sheet :=
    ⟨fun _ h => ⟨sheet.dom h.1, le_trans h.2 (span t)⟩, fun h => sheet.dir h.1⟩
  have shrink (a : ℤ) (f) (hf : (g.stock.test a 0).B f b) : (d.stock.test a 0).B f b := by
    have bal := (ok .ghost).kit.test.mp hf
    refine (ok .duo).kit.test.mpr {
      tame := Datebook.tame _ _
      lit := by rw [Datebook.stars]; simp
      filed := bal.filed.restrict sheet
      day t ht := ?_
    }
    have e : (pantry .duo).price a 0 b t = (pantry .ghost).price a 0 b t := by
      simp only [Pantry.price, Pantry.weight, Pantry.q, Datebook.r, Datebook.q0]
    exact e.symm ▸ (bal.day _ ht).restrict (day t)
  exact ⟨fun i j => shrink _ _ (h.1 i j), fun i j => shrink _ _ (h.2 i j)⟩

wvariable Playbill.Opened Budded Anchored

theorem exit_follows : Chamber.Follows G 0 := by
  apply AppointmentBook.follows_zero Anchored.world_ok
  intro x hx θ
  let ξ := θ - PolarPhase.EP.plan.theta x
  have run := (Playbill.Opened.ghost.journey ξ).tour le_rfl
  exact ⟨_, _, run.euler.move, fun t ht =>
    ⟨⟨Datebook.U ▸ ht, Datebook.W.subset hx⟩, Budded.reads (t, x, θ) ⟨ht, hx, trivial⟩⟩⟩

end

section
variable [Scale] [p : Params] [Isle.Theory] [PantryAPI]
wvariable FarApart Datebook Assigned Hosted Anchored Shape Reserve.Ready BranchPlan Budded Harp

lemma seam :
    (pantry .duo).stock.F.B G (p.B 362.4) ∧
    ∀ x, castParts.program.Fine .duo x →
      (pantry .duo).stock.F.B (isle.ref x cut - G) (-terms.a 13) := by
  have hd := (Hosted.desk_world .ghost).timing.dial
  rw [Assigned.assignment] at hd
  let y := Voucher.dial
  let cost := (pantry .duo).stock.F
  obtain ⟨F, hnear⟩ := Budded.near
  rw [BranchPlan.recipe] at hnear
  have near : cost.B (G - isle.ref y cut) (-p.B 366) :=
    shrink hd Anchored.pantry_ok hnear
  have tide := (Ready.deployment.ready .duo).tide (Shape.heading .duo)
  have hy : isle.Legal (flag .duo) cut y :=
    fun i _ e => plays_voucher Budded.paid i (e.trans (by decide))

  have price : cost.B G (p.B 362.4) := by
    rw [← sub_add_cancel G (isle.ref y cut)]
    refine (near.mono (by tfast)).add ?_
    rw [Isle.ref, Ready.deployment.base]
    exact ((Anchored.price _).mono (by tfast)).add ((tide.F hy).mono (by tfast))

  refine ⟨price, ?_⟩
  intro x hx
  have play : banner.Plays Stage.duo.cut x := hx.1
  have close : castParts.Close x := hx.2 rfl
  have diff : cost.B (isle.ref x cut - isle.ref y cut) (-p.B 367 + p.B 330) := by
    rw [Isle.ref, Isle.ref, add_sub_add_left_eq_sub]
    apply tide.lip (fun i _ e => play i (e.trans (by decide))) hy
    intro i _ e z hz
    refine (close i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩) z hz).trans ?_
    unfold Reserve.speed
    rw [show Stage.proto.radius = _ from Playbill.rc_eq]
    tfast

  rw [← sub_sub_sub_cancel_right (isle.ref x cut) G (isle.ref y cut)]
  change cost.B _ (-((7 - (2 : ℕ) : ℝ) * p.B 364.01))
  exact (diff.mono (by tfast)).sub (near.mono (by tfast))

end

public theorem concert [Chamber.Theory] [Isle.Theory] [PantryAPI] :
    WStep (FarApart Datebook Assigned Hosted Anchored Shape Reserve.Ready BranchPlan
      Playbill.Opened Budded CastTicket OnStage) (: Concert) := by
  filter_upwards with p
  intros
  have tax : 1000000 ^ (16 + 1) * p.B 362.4 ≤ p.B 362.5 := by separate
  have tu (i) : p.B 362.5 ≤ terms.p i :=
    le_trans (show _ ≤ p.B 363 by separate) (Real.exp_le_exp.mp (PolarPhase.EP.step i).1)
  have tv : p.B 362.5 ≤ terms.q := by rw [PolarPhase.EP.q_eq]; separate
  have price s : (pantry s).stock.F.B A (p.B 362.4) :=
    (Anchored.price s).mono (by separate)
  exact {
    prelude := Chamber.playP (Shape.wide_banner _) (Datebook.q0 _) (Datebook.tame _) tax tu tv
      CastTicket.f_ticket OnStage.prelude (by decide)
      CastTicket.f_base Anchored.follows (price _) (Shape.pref .duo) (Fin.zero_le _)
    focus := Chamber.playP (Shape.wide_banner _) (Datebook.q0 _) (Datebook.tame _) tax tu tv
      CastTicket.f_ticket OnStage.focus le_rfl
      CastTicket.f_base Anchored.follows (price _) (Shape.pref .duo) (Fin.zero_le _)
    halo := Chamber.playP (Shape.wide_banner _) (Datebook.q0 _) (Datebook.tame _) tax tu tv
      CastTicket.h_ticket OnStage.halo le_rfl
      CastTicket.h_base exit_follows seam.1 Budded.pref
      (by rw [CastTicket.h_start]; decide)
  }

/-! ## Full splice -/

section
variable [Scale] [p : Params] [Isle.Theory] [PantryAPI]
wvariable FarApart Datebook Assigned Hosted Anchored Shape Reserve.Ready BranchPlan Budded
wvariable HasStageBounds Concert CastTicket

theorem regatta (s : Stage) : Regatta castParts s := by
  have hi : castParts.isleI.shore = yard 6.23 \ yard 6.21 := CastTicket.f_shore
  have ho : castParts.isleO.shore = yard 6.16 := CastTicket.h_shore
  have base : castParts.isleO.base = G := CastTicket.h_base
  have late : ∀ t : Stage, 13 ≤ t.cut → t = .duo := by decide
  have room : p.B 362.5 ≤ p.B 363 := by tfast
  refine { rigging castParts s with middle := ?_, last := ?_, drift := ?_ }
  · intro e
    refine ⟨stage_lane ?_ room CastTicket.f_start ?_,
      CastTicket.f_base.trans Ready.deployment.base.symm, ?_⟩
    · cases s with
      | ghost => exact (lt_irrefl _ e).elim
      | proto => exact Concert.prelude.ready
      | duo => exact Concert.focus.ready
    · have ne : s ≠ .ghost := by rintro rfl; exact lt_irrefl _ e
      change castParts.isleI.shore ⊆ _
      rw [hi, flag, ite_eq_right ne]
      exact fun _ hz => HasStageBounds.core.symm.subset (yard_mono (by norm_num) hz.1)
    · change Disjoint castParts.isleI.shore isle.shore
      rw [hi, Ready.deployment.shore]
      exact disjoint_left.mpr fun _ hz hx => hz.2 (yard_mono (by norm_num) hx)

  · intro e
    obtain rfl := late s e
    have pref := DifferentialLayer.DPred.mono Budded.pref (fun _ =>
      DifferentialLayer.Stack.Structure.pref_mono
        ((Shape.setup .duo)).toStructure (by decide : (11 : Node 16) ≤ 13))
    refine ⟨stage_lane Concert.halo.ready room CastTicket.h_start ?_,
      base.symm ▸ pref, base.symm ▸ seam.1.mono (by tfast), ?_⟩
    · change castParts.isleO.shore ⊆ _
      rw [ho]
      exact (yard_mono (by norm_num : (6.16 : ℝ) ≤ 6.28)).trans HasStageBounds.core.symm.subset
    · change Disjoint castParts.isleO.shore castParts.isleI.shore
      rw [hi, ho]
      exact disjoint_right.mpr fun _ hz hx => hz.2 (yard_mono (by norm_num) hx)
  · intro t x le e hx
    obtain rfl := late s (e.trans le)
    obtain rfl := late t e
    change (pantry .duo).stock.F.B (isle.ref x cut - castParts.isleO.base) (-terms.a 13)
    rw [base]
    exact seam.2 _ hx

end

/-! ## Agreement between stages

Business through Ghost doesn't notice the remaining
parts; no Proto leadership; the Duo leadership is already
fixed (at Probe dial zero) when budgeting through Proto.
-/

namespace Parts

variable [Scale] [Params] [Calendar] [StageGeometry] [Circle] (P : Parts)

theorem null (x) : P.program.take .proto x = 0 := by
  simp [Parts.program, Volley.take, Formation.program, arrangement, Isle.lot, wares]

theorem take_duo (x) :
    P.program.take .duo x =
      world.draw ((banner.ell 12) ^ 2 • P.isleI.offer 12 (x 12)) := by
  rw [Volley.take]
  change world.draw (P.isleI.lot banner {12} x) = _
  rw [Isle.lot, Finset.sum_singleton]
  rfl

variable [Isle.Theory]

theorem bill (h : Regatta P .duo)
    {x y r r'} (hy : (wallet .ghost).B y r)
    (hx : (wallet .proto).B (x - y) r') :
    P.program.take .duo x = P.program.take .duo 0 := by
  have f := h.facts (t := (Stage.duo : Tray)) 12 (by exact Finset.mem_singleton_self _)
  have rat : banner.Ratchet 12 (x 12) := by
    rw [← sub_add_cancel x y]
    exact (hx 12).1.add (hy 12).1
  have zero : banner.Ratchet 12 0 := .zero
  have eq : P.isleI.offer 12 (x 12) = P.isleI.offer 12 ((0 : Dial) 12) := by
    refine f.congr rat.toNice zero.toNice ?_
    intro z hz
    have a : ‖y 12 z‖ ≤ 0 * r := (hy 12).2 _ hz
    have b : ‖x 12 z - y 12 z‖ ≤ 0 * r' := (hx 12).2 _ hz
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at a b
    exact b.trans a
  rw [take_duo, take_duo, eq]

end Parts

/-! ## Renewing Duo credit in Proto -/

/-- Changing only clock widths (on an E desk):
to renew the rough stress budget,
a timely fare on the new clock suffices. -/
theorem renew [Scale] [Params] {d d' : ProbeBudget}
    (width : ∃ a b, d' = { d with dial.beacon := a, dial.load := b })
    (tier : d.tier = .E) {S r}
    (h : d.Rough S 0 r) (ok : d.L.OK) (ok' : d'.L.OK) (gift : MovingDomain.Timely d'.L S r) :
    d'.Rough S 0 r := by
  obtain ⟨_, _, rfl⟩ := width
  exact {
    loan := LineExtensionBound.of_both ok' h.loan.nonneg h.loan.ni gift
      (fun _ hp _ => h.loan.space_fare ok hp)
    alpha := ⟨h.alpha.size, h.alpha.zero⟩
    inside := h.inside
    late := h.late
    weighted := h.weighted
    small := fun e => ((tier.trans_ne (by decide)) e).elim
  }

section
variable [Scale] [p : Params] [Isle.Theory]
wvariable Assigned Hosted Anchored Shape Motor.Canteen
  StressInverse.Law FarApart ApertureScript.GiftEP Circle Voucher

theorem proto_boot (g : Regatta castParts .duo) :
    Motor.Covered (desk .proto)
      ((desk .proto).stress (castParts.program.take .duo 0)) Stage.proto.radius := by
  have proto := Hosted.desk_world .proto
  have duo := Hosted.desk_world .duo
  let S := world.draw (castParts.isleI.offer 12 0)
  have f := g.facts (t := (Stage.duo : Tray)) 12 (by exact Finset.mem_singleton_self _)
  have offer := f.offer .zero
  have narrow : (desk .duo).Rough S 0 (PolarPhase.pr 424) :=
    ((Shape.matched .duo).service duo.toClimate).rough (Hosted.tier _)
      (fun i j => (offer.loc i j).2) (offer.bound.mono (by tfast))
  have wide : (desk .proto).Rough S 0 (PolarPhase.pr 424) := by
    refine renew ?_ (Hosted.tier _) narrow duo.layout.ok proto.layout.ok ?_
    · refine ⟨(desk .proto).dial.beacon, (desk .proto).dial.load, ?_⟩
      rw [Assigned.assignment .proto, Assigned.assignment .duo]; rfl
    intro p hp a
    have h := (Anchored.floor .proto).symm.subset hp
    exact ApertureScript.GiftEP.bias _ ((Shape.wide_banner .duo).W.subset h.2)
      _ ((Anchored.U .proto).subset h.1) a
  rw [Parts.take_duo, map_smul]
  have laws := proto.office.rough
  refine Motor.Covered.rough proto.office (laws.mono (laws.smul wide _) ?_)
  have ell : banner.ell = CoupledStages.terms.ell := g.ell
  rw [norm_pow, ell, PolarPhase.EP.terms_ok.norm_ell, Stage.radius, PolarPhase.P.norm_ell]
  tfast

end

public theorem bloom [Isle.Theory] [PantryAPI] [SolverTheory] :
    WStep (FarApart StressInverse.Law Motor.Canteen
      Datebook Assigned Hosted Anchored HasStageBounds Shape
      Reserve.Ready BranchPlan Budded CastTicket Concert
      ApertureScript.Badged ApertureScript.GiftEP ApertureScript.CounterEP)
        (Tree TreePlan : Bloom) := by
  filter_upwards
  intros
  have paid := Budded.paid
  have final := regatta .duo
  let t : Tree := ⟨castParts.program⟩
  refine ⟨t, ⟨rfl⟩, ?_⟩
  have agree := blanks.arrangement.agree_reserve castParts.arrangement banner
    rfl rfl (score .ghost)
  constructor <;> try rw [BranchPlan.recipe]
  · exact (regatta .proto).early (by decide)
  · exact final.late
  · exact ⟨(plays_voucher paid).mono (by decide), by simp⟩
  · exact carryDuo paid
  · exact wallet_mono
  · exact fun s x => (agree x).1 (score s).core
  · intros
    constructor <;> intros <;> rfl
  · exact fun x => (agree x).2
  · exact Parts.null _
  · exact proto_boot final
  · exact Parts.bill _ final paid

end CoupledStages
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
