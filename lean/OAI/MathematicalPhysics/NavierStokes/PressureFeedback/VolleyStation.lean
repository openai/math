module

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyRegister
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Stations

Installing the layer calendars and matching solver setups.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

open Filter Set
open scoped Topology

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open HarmonicTransfer (FarApart)
open Material (Farm)

/-!
## EP
Install the three stages together at a common temporal
box normalization and workspace world. Same reference Y,
given by installer. Richer pantry charges use day geometry.
-/

namespace CoupledStages

open PortEnvironment AppointmentBook Cadence
open BufferedCylinder (Day Hall Appointment Signal)

private theorem Stage.tier (s : Stage) : s.launch.tier = .E := by cases s <;> rfl

section
variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

private def worldAt (b : ℝ) : World PolarPhase.K where
  U := LaunchDepth.Track.screen t1 nodeN
  W := yard 8
  start := t1.start nodeN
  bt := b
  dx := PolarPhase.spatial 407 423
  da := PolarPhase.EP.plan.da

variable [Encore] [Act] [BufferedCylinder.Appointment]
  [BufferedCylinder.Signal] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [JoinedLayer.Page]

private def deskAt (s : Stage) := s.launch.desk cargoE

private theorem desk_tier (s) : (deskAt s).tier = .E := s.tier

private theorem capAt (s : Stage) (t v) :
    PolarPhase.spatial 407 423 * v = (deskAt s).L.cap t v := by
  rw [spatial_cap]
  cases s <;> rfl

variable [Return.Baseline] [ServiceE]

private theorem appoint [FarApart] [YardLaws] (b : ℝ) (s : Stage)
    (hb : Admits (deskAt s) b) :
    AppointmentBook.Appointment (deskAt s) (worldAt b) where
  climate := (ServiceE.served s.tier).world.toClimate
  tier := (desk_tier s).trans_ne (by decide)
  U := by cases s <;> rfl
  floor := by cases s <;> rfl
  start := by cases s <;> rfl
  cap := capAt s
  admits := hb
  da k := by cases k <;> apply cpowN_pos
  op := YardLaws.region _
  ne := YardLaws.nonempty (by norm_num)

end

section
variable [Scale] [p : Params] [FarApart]
    [Return.Baseline] [Motor.Canteen] [PantryAPI]

private theorem anchor_price {d : StressInverse.ProbeBudget} {w : World PolarPhase.K}
    (h : AppointmentBook.Appointment d w) (tier : d.tier = .E) :
    (AppointmentBook.pantry d w).stock.F.B (Motor.anchor d w) (p.B 309) := by
  have dep := h.climate.depth tier
  refine h.price (D := d.depth) (fun _ ht =>
    zero_lt_one.trans_le (dep.lo _ (h.U.subset ht))) h.arena.patch.ok
    (fun _ _ => ite_eq_left tier) (fun _ ht => dep.tape _ (h.U.subset ht)) ?_
  rw [tier]
  change max (PolarPhase.pr 307) (PolarPhase.pr 307 * PolarPhase.pr 307) ≤ _
  exact max_le (by tfast) (by tfast)
end

theorem station [PantryAPI] :
    WStep (FarApart YardLaws ServiceE Motor.Canteen)
      (CoupledStages.Calendar Assigned Hosted Datebook : Anchored) := by
  filter_upwards
  intros
  have served (s : Stage) := ServiceE.served s.tier
  obtain ⟨b, hb⟩ : ∃ b, ∀ s, Admits (deskAt s) b :=
    (eventually_all.mpr fun s => admits (served s).world.toClimate).exists
  let c : CoupledStages.Calendar := {
    world := worldAt b
    pantry := fun s => AppointmentBook.pantry (deskAt s) (worldAt b)
    ghostCore := yard 6.05
    desk := deskAt
    A := Motor.anchor (deskAt .ghost) (worldAt b)
  }
  have h (s) : AppointmentBook.Appointment (desk s) world := appoint b s (hb s)
  have eq (s) : A = Motor.anchor (desk s) world := by
    change Motor.anchor (desk .ghost) world = _
    have Y : (desk .ghost).Y = (desk s).Y := by cases s <;> rfl
    have tier : (desk .ghost).tier = (desk s).tier := by cases s <;> rfl
    unfold Motor.anchor
    rw [Y, tier]
  have date : Datebook := {
    U := rfl
    W := rfl
    start := rfl
    dx := rfl
    da := rfl
    core := rfl
    stars s := (h s).stars _
    tame _ _ := trivial
    q0 _ := rfl
    r s := by cases s <;> rfl
    ledger s := ((h s).ledger _).trans (by cases s <;> rfl)
  }
  refine ⟨c, ⟨fun _ => rfl⟩, ⟨fun s => (served s).world, fun s => (served s).loaded,
    desk_tier⟩, date, ?_⟩
  exact {
    cap s := (h s).cap
    start s := (h s).start
    floor s := (h s).floor
    U s := (h s).U
    ledger s := (h s).ledger _
    anchor := eq
    follows := (h .ghost).follows
    reads s := by rw [eq s]; exact (h s).reads
    price s := by rw [eq s]; exact anchor_price (h s) (desk_tier s)
    arena s := (h s).arena
  }

end CoupledStages

/-!
## Standalone P station

After the Ghost solve and new geometry billing, take the
reference root at the Star node. Although now the solver
pantry needs flat pricing, keep an auxiliary pantry with
depth weights.
-/

namespace RP

open PortEnvironment AppointmentBook Cadence Playbill.GhostID
open BufferedCylinder (Day Hall Appointment Signal)
open Real (log exp)

section
variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
    [GridOK] [Depth₁]

private theorem early (t s) (h : s ∈ uIcc (t1.start nodeStar) t) :
    d₁ nodeStar t ≤ d₁ nodeStar s := by
  rcases mem_uIcc.mp h with h | h
  · exact Depth₁.anti _ h.2
  · have hstar : nodeStar ≤ t1.m := GridOK.star.lt.le
    refine (Depth₁.line.ceiling hstar _).trans (Depth₁.line.toGate le_rfl hstar ?_)
    exact subset_thicken (Real.exp_pos _) (h.2.trans (GridOK.timed₁.laws.start_lt hstar).le)

end

section
variable [Scale] [p : Params] [FarApart]
    [Return.Baseline] [Motor.Canteen] [PantryAPI]
    [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]

private theorem anchor_price {d : StressInverse.ProbeBudget} {w : World PolarPhase.KP}
    (h : AppointmentBook.Appointment d w) (tier : d.tier = .P)
    (start : w.start = t1.start nodeStar)
    (tape : ∀ t ∈ d.U, Geo.Tape (d.L.day t) d.Y (d₁ nodeStar t) d.tier.G)
    (r : 𝓡 → ℝ) (hr : r = fun t => log (d₁ nodeStar t)) :
    (store d w r).OK ∧
    (store d w r).stock.F.B (Motor.anchor d w) (p.B 350) ∧
    (AppointmentBook.pantry d w).stock.F.B (Motor.anchor d w) (p.B 459) := by
  subst r
  have pos t := zero_lt_one.trans_le (one_d t)
  have ok : (store d w (fun t => log (d₁ nodeStar t))).OK :=
    h.store_ok (fun _ _ => Real.log_nonneg (one_d _))
      (fun _ _ _ hs => Real.log_le_log (pos _) (early _ _ (start ▸ hs)))
  refine ⟨ok, h.price (fun _ _ => pos _) ok (fun _ _ => rfl)
    (fun _ ht => tape _ (h.U.subset ht)) ?_, h.base.cost ?_⟩
  · rw [tier]
    change max (PolarPhase.pr 338) (PolarPhase.pr 338 * PolarPhase.pr 338) ≤ _
    exact max_le (by tfast) (by tfast)
  · rw [tier]
    tfast

end

section
variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

private def worldAt (b : ℝ) : World PolarPhase.KP where
  U := LaunchDepth.Track.screen t1 nodeStar
  W := yard 8
  start := t1.start nodeStar
  bt := b
  dx := PolarPhase.spatial 435 455
  da := PolarPhase.P.plan.da

end

theorem station [PantryAPI] :
    WStep (FarApart YardLaws ServiceP Motor.Canteen GridOK Depth₁
           Playbill.Opened Geo.Ghost.Premium)
      (RP.Calendar Assigned Hosted Datebook : Anchored) := by
  filter_upwards
  intros
  let d := launch.desk (cargoP (g.y 0 nodeStar))
  have res := Playbill.Opened.ghost.resident 0
  have bearing := Geo.Ghost.Premium.bearing 0
  have served := ServiceP.served res.cheap bearing
  obtain ⟨b, hb⟩ := (admits (d := d) served.world.toClimate).exists
  let c : RP.Calendar := {
    world := worldAt b
    pantry := AppointmentBook.pantry d (worldAt b)
    desk := d
    A := Motor.anchor d (worldAt b)
    depth_rate := fun t => log (d₁ nodeStar t)
  }
  have h : AppointmentBook.Appointment desk world := {
    climate := served.world.toClimate
    tier := show StressInverse.Tier.P ≠ .K by decide
    U := rfl
    floor := rfl
    start := rfl
    cap := fun _ v => spatial_cap 435 455 v
    admits := hb
    da := fun _ => cpowN_pos _
    op := YardLaws.region _
    ne := YardLaws.nonempty (by norm_num)
  }
  have date : Datebook := {
    U := rfl
    W := rfl
    start := rfl
    dx := rfl
    da := rfl
    stars := h.stars _
    tame _ := trivial
    q0 := rfl
    r := rfl
    depth := rfl
  }
  have tape : ∀ t ∈ d.U, Geo.Tape (d.L.day t) d.Y (d₁ nodeStar t) d.tier.G :=
    ServiceP.tape bearing
  obtain ⟨ok, price, flat⟩ := anchor_price h rfl rfl tape Calendar.depth_rate rfl
  exact ⟨c, ⟨rfl⟩, ⟨served.world, served.loaded, rfl⟩, date, {
    cap := h.cap
    basement_ok := ok
    start := h.start
    floor := h.floor
    U := h.U
    ledger := h.ledger _
    anchor := rfl
    follows := h.follows
    reads := h.reads
    price := price
    flat := flat
    arena := h.arena
  }⟩

end RP

/-!
## Fit banners to calendars

Stationary matches and solver setup. The score depth unit
here is 1. Vary the core to match support marker in Ghost operation.
-/

section
variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I]
    {J : ℕ} {w : World I} {b : Banner I J} {l : Pantry w} {d : StressInverse.ProbeBudget}

private theorem heading (ok : b.OK) (hl : l.OK)
    (ledger : l.ledger = (MovingDomain.Ledger.turn d.L) w.da)
    (W : w.W = b.W) (rates : ∀ i, ‖b.dx i‖ ≤ ‖w.dx i‖)
    (angles : w.da = b.da)
    (cap : ∀ t v, w.dx * v = d.L.cap t v) :
    b.Heading l := by
  have fit : b.Fits w := ⟨ok, hl.world, W, rates, angles⟩
  refine ⟨fit, hl, fun t _ z hz => (fit.cap_le z).trans ?_⟩
  rw [ledger] at hz
  rw [World.cap, cap t]
  exact hz

private theorem start_setup [PantryAPI]
    {t : Terms J} {H H' R cost} (head : b.Heading l)
    (quote : PolarPhase.Quote b t cost H H' R) (ok : t.OK)
    (ell : b.ell = t.ell)
    (tame : ∀ f, l.tame f)
    (rate : ∀ i, ‖w.dx i‖ ≤ H) :
    Setup (b.staff w).stack l.stock t := by
  have game := head.fits.score zero_lt_one
  have kit := head.pantry.kit
  refine game.setup ok kit.stockOK ell.symm fun i => ?_
  refine kit.cell game (head.fits.cost (quote.fast (by simp) i) ?_)
    (fun k j => head.grad_ready _ k j (tame _))
  refine quote.slow (by simp) (fun j => ?_) i
  simpa [Banner.diag] using rate j

end

private theorem rates [Scale] [Params] {v w : AsymptoticVector3} {a z c}
    (hv : v = PolarPhase.spatial a z) (hw : w = PolarPhase.spatial a c)
      (h : PolarPhase.pr z ≤ PolarPhase.pr c) (i) :
    ‖v i‖ ≤ ‖w i‖ := by
  rw [hv, hw, PolarPhase.norm_spatial, PolarPhase.norm_spatial]
  split
  · exact h
  · exact le_rfl

theorem RP.shaping [PantryAPI] :
    WStep (FarApart RP.Datebook RP.Assigned RP.Hosted RP.Anchored RP.Ink Motor.Canteen)
      (: RP.Shape) := by
  filter_upwards
  intros
  open RP in
    have W : world.W = banner.W := Datebook.W.trans Ink.W.symm
    have a : world.da = banner.da := Datebook.da.trans Ink.surface.uses.da.symm
    have r := PressureFeedback.rates (z := 440) Ink.surface.uses.dx Datebook.dx (by tfast)
    have head := heading Ink.facts.ok Anchored.pantry_ok Anchored.ledger W r a Anchored.cap
    have base := Anchored.arena.base Hosted.desk_world.toClimate
    refine {
      heading := head
      basement := heading Ink.facts.ok Anchored.basement_ok Anchored.ledger W r a Anchored.cap
      setup := start_setup head Ink.facts.toQuote PolarPhase.P.terms_ok Ink.surface.uses.ell
        Datebook.tame ?_
      pref := Anchored.anchor.symm ▸ base.loc
      matched := ⟨Anchored.arena, head.fits.score zero_lt_one, rfl,
        Anchored.start, ?_, ?_, fun hk => absurd hk (Hosted.tier.trans_ne (by decide))⟩
    }
    · intro i
      rw [Datebook.dx, PolarPhase.norm_spatial]
      split <;> tfast
    · change world.U ×ˢ banner.core ⊆ desk.K
      rw [Anchored.U, Assigned.assignment, Ink.core]
      exact Subset.rfl
    · rw [W]
      exact Ink.surface.annulus.inset

namespace CoupledStages

theorem shaping [PolarPhase.Kit] [PantryAPI] :
    WStep (FarApart YardLaws Datebook Assigned Hosted Anchored HasStageBounds Motor.Canteen)
      (: Shape) := by
  filter_upwards
  intros
  have W : world.W = banner.W := Datebook.W.trans HasStageBounds.W.symm
  have a : world.da = banner.da := Datebook.da.trans HasStageBounds.surface.uses.da.symm
  have r := PressureFeedback.rates (z := 412) HasStageBounds.surface.uses.dx Datebook.dx (by tfast)
  have edge (s) : (flag s).core = yard s.launch.edge := by
    cases s
    · exact Datebook.core
    · exact HasStageBounds.core
    · exact HasStageBounds.core
  have surf (s) : PolarPhase.Surface PolarPhase.EP.plan (flag s) := by
    obtain ⟨⟨j, e, t, g, x, y⟩, _, ⟨l, o, c⟩⟩ := HasStageBounds.surface
    refine ⟨⟨j, e, t, g, x, y⟩, ?_, ⟨l, o, c⟩⟩
    rw [edge, show (flag s).W = _ from HasStageBounds.W]
    exact annulus_yard (by cases s <;> norm_num [Stage.launch, PortEnvironment.Launch.edge])
  have facts (s) := PolarPhase.Kit.ep (surf s)
  have head (s) := heading (facts s).ok (Anchored.pantry_ok s) (Anchored.ledger s)
    W r a (Anchored.cap s)
  have ok (s) : (score s).OK := (head s).fits.score zero_lt_one
  refine {
    heading := head
    wide_banner s := heading HasStageBounds.facts.ok (Anchored.pantry_ok s) (Anchored.ledger s)
      W r a (Anchored.cap s)
    surface := surf
    setup s := start_setup (head s) (facts s).toQuote PolarPhase.EP.terms_ok (surf s).uses.ell
      (Datebook.tame s) ?_
    pref s := by
      rw [Anchored.anchor s]
      exact ((Anchored.arena s).base (Hosted.desk_world s).toClimate).loc
    matched s := ⟨Anchored.arena s, ok s, rfl, Anchored.start s, ?_, ?_,
      fun hk => absurd hk ((Hosted.tier s).trans_ne (by decide))⟩
  }
  · intro i
    rw [Datebook.dx, PolarPhase.norm_spatial]
    split <;> tfast
  · change world.U ×ˢ (flag s).core ⊆ _
    rw [edge, Anchored.U s, Assigned.assignment]
    cases s <;> exact Subset.rfl
  · rw [W]
    exact (surf s).annulus.inset

end CoupledStages
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
