module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Purpose
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules

/-! # Returning to station

This file collects geometry and solver input for the strip station (Star).

At the end, statements of two certificates for Paper III:

* `Recall`: the incumbent is back on station. It is in fact part of a
  run that our solver recognizes.
* `Ruling`: its frame geometry (via the leading ladder) is in order.

See [Affidavit](Affidavit.lean) for their proofs.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP

open Analysis.AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase
open SymbolAlgebra Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (FinalID GhostID Premiered Opened Semiplay)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (house duo ghost pAng through)
open Playbill.FinalID Playbill.GhostID

variable [Scale] [p : Params]

/-! ## The screen at Star -/

section
wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

abbrev screen := LaunchDepth.Track.screen Cadence.t1 Cadence.nodeStar

wvariable Cadence.GridOK

wvariable Cadence.Routes

lemma suffix : (LaunchDepth.Track.suffixBand Cadence.t1) Cadence.nodeJ ⊆
    (LaunchDepth.Track.path Cadence.t1) Cadence.nodeStar := by
  rw [Routes.routes₁.path star_le]
  exact (Routes.routes₁.suffix_anti (GridOK.star_n.trans GridOK.nj).le
    GridOK.j.lt.le).trans subset_union_right

lemma air_screen : VorticityClearance.air.dom ⊆ screen := inter_subset_inter_right _ suffix

end

section
wvariable Datebook

lemma site {t : 𝓡} (ht : t ∈ screen) {x} (hx : x ∈ yard 8) (θ) :
    (t, x, θ) ∈ world.S :=
  ⟨Datebook.U.symm ▸ ht, Datebook.W.symm ▸ hx, trivial⟩

end

section
wvariable Assigned

lemma floor : desk.D = screen ×ˢ Playbill.house := by rw [Assigned.assignment]; rfl

lemma desk_Y : desk.Y = g.y 0 Cadence.nodeStar := by rw [Assigned.assignment]; rfl

lemma desk_K : desk.K = screen ×ˢ yard 7 := by
  rw [Assigned.assignment]; rfl

lemma desk_launch : desk.launch =
    Cadence.t1.start Cadence.nodeStar := by rw [Assigned.assignment]; rfl
lemma desk_U : desk.U = screen := by rw [Assigned.assignment]; rfl

lemma clock : desk.L.clock = launch.clock := by rw [Assigned.assignment]; rfl

wvariable Anchored

lemma pantry_clock : pantry.ledger.clock = launch.clock := by
  rw [Anchored.ledger]
  exact clock

lemma clock_ok : launch.clock.OK := by
  rw [← pantry_clock]
  exact Anchored.pantry_ok.epoch.ok.clock

lemma page {t} (ht : t ∈ screen) {w} (hw : w ∈ launch.dial.width t)
    {z} (hz : z ∈ MovingDomain.slit) : t + z * w ∈ screen :=
  clock_ok.mem ht (clock_ok.same_slit ht hw hz)

end

/-! ## Using the full run up to Star -/

section
wvariable Cadence.GridOK

lemma toward : Cadence.nodeStar ≤ Cadence.nodeN := GridOK.star_n.le

end

section
wvariable HarmonicTransfer.Material.Farm

omit p in
lemma finale_room : yard Playbill.duo.edge ⊆ yard 7 :=
  yard_mono (show (6.28 : ℝ) ≤ 7 by norm_num)

wvariable YardLaws

lemma rim : MovingDomain.Inset Playbill.house (yard 7) :=
  YardLaws.margin (by norm_num) (by norm_num)

section
wvariable Playbill.Premiered

lemma incumbent (ξ) :
    SupplementaryPaths.Journey Playbill.stageRoll Playbill.house
      (yard 7) WindingPlacement.gate₁ (f.mint ξ) (f.yP ξ) f.x 0 :=
  have j : SupplementaryPaths.Journey _ _ (yard Playbill.duo.edge) _ (f.mint ξ)
    (f.yP ξ) _ _ := Premiered.finale.journey _
  { j with tour := fun hi => (j.tour hi).grow finale_room rim }

wvariable Cadence.GridOK

lemma jornada (ξ) : SupplementaryPaths.Tour Cadence.t1 Cadence.nodeStar Playbill.house
    (yard 7) WindingPlacement.gate₁
    (f.mint ξ) (f.yP ξ Cadence.nodeStar) f.x 0 :=
  (RP.incumbent ξ).tour RP.toward

end

wvariable Playbill.Opened Cadence.GridOK

lemma jornada_g : SupplementaryPaths.Tour Cadence.t1 Cadence.nodeStar Playbill.house
    (yard 7) WindingPlacement.gate₁
    g.seed (g.y 0 Cadence.nodeStar) g.x 0 :=
  ((Opened.ghost.journey _).tour toward).grow
    (yard_mono (show (6.05 : ℝ) ≤ 7 by norm_num)) rim

end

section
wvariable Playbill.Premiered Playbill.Semiplay

lemma view : Playbill.DuoView f := Semiplay.duo Premiered.finale.toStaged

end

/-! ## Feeding the solver -/

section

open Motor

abbrev clearance := Real.exp (p.B 464 - p.B 480)

wvariable Hosted

lemma climate : desk.Climate := Hosted.desk_world.toClimate

lemma eraLedger : desk.eraLedger = desk.L := by
  have era := (climate.layout.nonK (by rw [Hosted.tier]; decide)).2.1
  rw [StressInverse.ProbeBudget.eraLedger, ← era]
  rfl

lemma correction_eq (v) : correction desk v = 0 := by
  simp [correction, Hosted.tier]

/-- Hypothesis for the driving estimates. -/
abbrev Slow (v) := Mild desk v clearance

lemma clearance_speed [Separated p] :
    clearance * desk.tier.speed ^ 4 ≤ 1 := by rw [Hosted.tier]; trop

wvariable Shape

section
wvariable Canteen

lemma canteen : Service desk score pantry :=
  Shape.matched.service climate

lemma fed {v} (h : Slow v) : Fed desk score pantry v clearance :=
  canteen.feed h

end

abbrev rotor (v) := motor desk world v

wvariable Anchored Canteen
variable [Separated p]

lemma feed {v} (h : Slow v) : Volley.Feed banner pantry terms RP.A (rotor v) := by
  rw [Anchored.anchor]
  refine ⟨(fed h).loc, (fed h).near ?_⟩
  rw [Hosted.tier]
  change _ ≤ Real.exp (-P.gap 0)
  trop [P.rungs 0]

wvariable Purpose

/-- Batch at a dialing and a pose velocity. -/
def batch (x : Dial) (v) := tree.pack x (rotor v)

abbrev round (x : Dial) (v) (n : NonlinearStack.Node 5) :=
    NonlinearStack.solve score.stack (batch x v) n

theorem ready {t x v} (fine : tree.Fine t x) (h : Slow v) :
    NonlinearStack.Ready score.stack pantry.stock terms (batch x v) t.cut :=
  (Purpose.service t).ready fine (feed h)

theorem reward [NonlinearStack.SolverTheory] {t x v} (fine : tree.Fine t x) (h : Slow v) :
    NonlinearStack.Yield score.stack pantry.stock terms (batch x v) t.cut (round x v t.cut) :=
  Shape.setup.facts.yield (ready fine h)

end

/-! ## Certificates -/

section

wvariable Playbill.FinalID HarmonicTransfer.BufferedCylinder.Day
abbrev leaf := f.YP Cadence.nodeStar

end

section

/-- Velocity and dialing at the new center. -/
class Notch where
  velocity : StressInverse.Vec
  dial : Dial

wvariable Tree BannerID Notch

/-- Stress symbol at a cut. -/
def load (x) (v) (n : NonlinearStack.Node 5) := NonlinearStack.stress score.stack (batch x v) n

abbrev nominal := Motor.root desk Notch.velocity

wvariable Playbill.FinalID CoupledStages.StageGeometry Repinning.Base
  HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  HarmonicTransfer.Material.Farm Cadence.Encore Cadence.Act

class Recall : Prop where
  choir : f.mP = tree.choir Notch.dial
  fine : tree.Fine .O Notch.dial
  slow : Slow Notch.velocity
  paid : Glue.Active desk.U Playbill.house desk.launch desk.K
    (Function.uncurry (f.x.shorter Cadence.t1 Cadence.nodeStar))
    nominal (world.draw (load Notch.dial Notch.velocity Playbill.through))
      (StressInverse.vertical f.seed) 0
  lay : EqOn
    (score.lay (round Notch.dial Notch.velocity Playbill.through) nominal Playbill.through)
    RP.leaf world.S

end

wvariable Playbill.FinalID BannerID HarmonicTransfer.BufferedCylinder.Day
  HarmonicTransfer.BufferedCylinder.Hall HarmonicTransfer.Material.Farm

class Ruling : Prop where
  governing : ∃ l : Vertical.Ladder,
    Vertical.Mount banner l VorticityClearance.air ∧
    l.Grade banner VorticityClearance.air ∧
    Geo.Final.Quote (l 6) ∧
    Geo.Final.Check RP.leaf (l 6)

end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
