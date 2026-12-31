module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Campaign.Trade
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Force
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Hook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Badge
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account.Clearing

/-! # Reactivation on station with forcing

From recognition (`Recall`) and P pricing we get to `reactivate`.
Prepared RP.l. Without starting over from another nominal, run the
station to pay disturbances. Later we'll use the station leaf runs
to get whole deployments through earlier launches.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP.Campaign

open Analysis.AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase
open SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (house pAng through FinalID GhostID)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (Opened Premiered Semiplay)
open Playbill.FinalID Playbill.GhostID
open Motor
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning (Pack)
open BufferedCylinder (Day Hall Signal)
open Return (Baseline)
open HarmonicTransfer (FarApart)
open Material (Farm)

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths
  (Late Tour charge light₁)
open Glue

variable [Scale] [p : Params]

/-! ## The appeal -/

section

abbrev kickCost := -p.B 487

wvariable BannerID Tree

abbrev Kick := DifferentialLayer.Vec world.Sym

/-- Small compact push at the leaf. -/
structure Soft (j : Kick) : Prop where
  loc : DifferentialLayer.VPred (score.stack.compactAt Playbill.through) j
  bound : pantry.stock.shift.B j kickCost

/-- Force as read at the leaf. -/
def kickAt (j : Kick) (ξ : Playbill.pAng) := sample banner.theta ξ (world.padV j)

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

/-- Roll from any launch through the station. -/
abbrev route := Playbill.airing nodeStar

/-- A soft kick representing the appealing force
`F` (specified directly on frozen sections).
`F` stays quiet early, so compatible with the leg service. -/
structure Kicked (j : Kick) (F : Playbill.pAng → StressInverse.Vec) : Prop extends Soft j where
  late (z : 𝓡) (ξ) : SupplementaryPaths.Late route Playbill.house (z • F ξ)
  read (z : 𝓡) (ξ) : EqOn (kickAt (z • j) ξ) (z • F ξ) (screen ×ˢ Playbill.house)

end

/-! ## The response -/

section

wvariable BannerID Tree

/-- Station solver input before forcing (`PressureFeedback.RP.batch` at candidate dials and velocity). -/
abbrev plainBatch := tree.bindery desk

/-- Adjusted input, accounting for the propagation of the force. -/
def forcedBatch (x : Customer) (j : Kick) :=
  Force.batch score.stack (plainBatch x) j

/-- Force symbols at all levels. -/
def forces (x : Customer) (j : Kick) :=
  Force.field score.stack (plainBatch x) j

abbrev forcedRun (x : Customer) (j : Kick) :=
  solve score.stack (forcedBatch x j) Playbill.through

/-- Stress coming back at root. -/
def forcedLoad (x : Customer) (j : Kick) :=
  stress score.stack (forcedBatch x j) Playbill.through

/-- Actual root stress in the workspace, before sliding. -/
abbrev rootStress (x : Customer) (j : Kick) :=
  world.draw (forcedLoad x j)

abbrev rootForce (x : Customer) (j : Kick) :=
  mute (world.padV (forces x j 0))

/-- Workspace root motion. -/
abbrev rootMotion (x : Customer) := root desk x.1.v

/-- Station leaf, P angles free. -/
def station (x : Customer) (j : Kick) :=
  score.lay (forcedRun x j) (rootMotion x) Playbill.through

abbrev stationAt (x : Customer) (j : Kick) (ξ : Playbill.pAng) :=
  sample banner.theta ξ (station x j)

abbrev ana := Mark.analytic world.Sym

wvariable CoupledStages.StageGeometry Playbill.GhostID Playbill.FinalID Notch
  Repinning.Base BufferedCylinder.Day BufferedCylinder.Hall Material.Farm
wvariable BufferedCylinder.Signal Return.Baseline LaunchLabels.Address ReferenceMotion.Plate

/-- All accounts at station. In particular, actual Tour and emission
through every offset; note that the emission on the RHS doesn't
see the offset. -/
structure Restored (x : Customer) (j : Kick)
    (F : Playbill.pAng → StressInverse.Vec) (due : Repinning.Pack) : Prop where
  caught : Catch score pantry terms (forcedRun x j) (rootMotion x) Playbill.through
  claim : Claim desk x.1 0 due
  pin : Repinning.Pin launch.dial (pack x)
  tour (ξ) : SupplementaryPaths.Tour t1 nodeStar Playbill.house (yard 7) WindingPlacement.gate₁
    (openingSong x ξ) (stationAt x j ξ) (pack x) (F ξ)
  billed (ξ) : SupplementaryPaths.charge Playbill.house (stationAt x j ξ)
    (SupplementaryPaths.light₁ nodeStar) =
    SupplementaryPaths.charge Playbill.house desk.Y desk.fade + Repinning.emit (desk.selfField x.1)

/-- Station response on the disc, through the pilot.
The mark on solver output will let us get motion analyticity too. -/
structure Response (j : Kick) (F : Playbill.pAng → StressInverse.Vec) (q : Repinning.Pack)
    (X : 𝓡 → Customer) : Prop where
  plot : shop.Plot X
  pilot_eq : X 0 = pilot
  center : EqOn (station pilot 0) leaf world.S
  restored (z) : ‖z‖ < 1 → Campaign.Restored (X z) (z • j) (z • F) (order (X z) + z • q)
  mark : (ana.runs 5).ok (fun z => forcedRun (X z) (z • j))

end

/-! ## The kick surcharge

Feed the actual force through the solver at fixed candidate.
The resulting root force and change in stress are both tiny
and compactly supported (`tiny_price`). And solver outputs have analytic
dependence (`response_mark`). Thus
we get an affordable disturbance in the invoice, to add to
our earlier unforced pricing.
-/

-- Generic to avoid slow resolution on the symbol algebra
omit [Params] in
private lemma mark_kick {A : Type} [NormedAddCommGroup A] [NormedSpace 𝓡 A]
    {Z : 𝓡 → 𝓡} (dz : Disc Z) (v : DifferentialLayer.Vec A) :
    (Mark.analytic A).vec.ok (fun ζ => Z ζ • v) := fun i => dz.smul (.const (v i))

section
wvariable Shape

private lemma Soft.scale {j} (h : Soft j) {ζ : 𝓡} (hz : ‖ζ‖ ≤ 1) : Soft (ζ • j) where
  loc i := by
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Stack.Structure.compact_mul Shape.setup.toStructure (Shape.setup.constants ..) (h.loc i)
  bound i := (Shape.setup.stock.smul (hz.trans_eq Real.exp_zero.symm)
    (h.bound i)).mono (zero_add _).le

private lemma sealed [SolverTheory] {b}
    (h : Ready score.stack pantry.stock terms b Playbill.through) :
    DifferentialLayer.MPred score.Seal (stress score.stack b Playbill.through) :=
  fun i j => Score.Seal.mul _ ((Shape.setup.facts.yield h).region.S 0 i j).2

end

private lemma invoice_more [Return.Baseline] {d : StressInverse.ProbeBudget} (o : d.Office)
    (v F : StressInverse.Vec) (τ) {S T : StressInverse.Stress}
    (rs : RegularOn S d.D) (rt : RegularOn T d.D)
    (p q : Repinning.Pack) (ζ : 𝓡) :
    invoice d v 0 S τ p + ((d.raw F + d.stress (T - S)) + ζ • (0, 0, q)) =
      invoice d v F T τ (p + ζ • q) := by
  have : ((0, τ, p + ζ • q) : StressInverse.Receipt) = (0, τ, p) + ζ • (0, 0, q) := by simp
  rw [invoice, invoice, read_eq, read_eq, o.raw_zero, zero_add, o.stress_sub rt rs, this]
  abel

wvariable FarApart

private lemma small {c} (h : Real.exp c ≤ Real.exp (kickCost + p.B 485)) : Force.Small terms c := by
  intro i
  change c + P.w i.castSucc + 4 * P.gap 0 ≤ 0
  apply Real.exp_le_exp.mp; trop [h, P.rungs i.castSucc, P.rungs 0]

wvariable BufferedCylinder.Dates Cadence.Calendar Routes
wvariable GridOK Assigned Playbill.Opened Hosted YardLaws Playbill.Premiered Recall
wvariable Anchored Shape Purpose Canteen StressInverse.Law Motorway
variable [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol]
variable [SolverTheory]

private lemma plain_mark {X} (hp : shop.Plot X) :
    Family ana score.stack pantry.stock (plainBatch ∘ X) Playbill.through :=
  (Purpose.service .O).roll canteen highway (fun _ => fine) hp

private lemma kick_request {x j} (hx : shop.Here x) (hs : Soft j) :
    Force.Req score.stack pantry.stock terms (plainBatch x) j kickCost where
  ready := ready (fine hx) (highway.calm hx)
  const := plain_mark (X := fun _ => x) ⟨highway.toOK.budget.plot_const x, fun _ _ => hx⟩
  loc := hs.loc
  bound := hs.bound
  small := small (by trop)

section
variable [CellTheory]

private lemma result {x j} (hx : shop.Here x) (hs : Soft j) :
    Force.Result score.stack pantry.stock terms (plainBatch x) j kickCost :=
  Force.result Shape.setup (kick_request hx hs)

abbrev tiny := -p.B 484

/-- Stress surcharge. -/
def extra (x : Customer) (j : Kick) :=
  forcedLoad x j - stress score.stack (plainBatch x) Playbill.through

private lemma tiny_price {x j} (hx : shop.Here x) (hs : Soft j) :
    DifferentialLayer.VPred score.Seal (forces x j 0) ∧
    pantry.stock.shift.B (forces x j 0) tiny ∧
    DifferentialLayer.MPred score.Seal (extra x j) ∧ pantry.stock.S.B (extra x j) tiny := by
  have r := result hx hs
  have req := kick_request hx hs
  have s : Force.Small terms (kickCost + p.B 485) := small le_rfl
  refine ⟨fun i => (r.field_loc 0 i).2, (r.field_bound 0).mono ?_, fun i j => ?_,
    (Force.bill Shape.setup req s).mono ?_⟩
  · change kickCost + P.gap 0 ≤ tiny
    apply Real.exp_le_exp.mp; trop [P.rungs 0]
  · rw [extra, sub_eq_add_neg]
    exact (sealed r.ready i j).add (sealed req.ready i j).neg
  · change p.B 462 - 2 * P.w 0 - p.B 485 ≤ tiny
    apply Real.exp_le_exp.mp; trop [P.rungs 0]

private lemma response_mark {X} (hp : shop.Plot X)
    {Z : 𝓡 → 𝓡} (dz : Disc Z) (small : ∀ ζ : 𝓡, ‖ζ‖ < 1 → ‖Z ζ‖ < 1)
    {j : Kick} (hs : Soft j) :
    let J : 𝓡 → Kick := fun ζ => (Z ζ : 𝓡) • j
    (ana.runs 5).ok (fun ζ => forcedRun (X ζ) (J ζ)) ∧
      ana.vec.ok (fun ζ => forces (X ζ) (J ζ) 0) ∧
      ana.mat.ok (fun ζ => extra (X ζ) (J ζ)) := by
  intro J
  have kick : ana.vec.ok J := mark_kick dz j
  have req (ζ : 𝓡) (hζ : ‖ζ‖ < 1) :
      Force.Req score.stack pantry.stock terms ((plainBatch ∘ X) ζ) (J ζ) kickCost :=
    kick_request (hp.here ζ hζ) (hs.scale (small ζ hζ).le)
  have m := plain_mark hp
  obtain ⟨fam, field⟩ := Force.marked Shape.setup req m kick
  have old := Shape.setup.facts.marked (fun ζ hζ => (req ζ hζ).ready) m
  have new := Shape.setup.facts.marked
    (fun ζ hζ => (Force.result Shape.setup (req ζ hζ)).ready) fam
  exact ⟨new, field _, Mark.laws_analytic.mat.sub (Mark.stress score.stack 0 new)
    (Mark.stress score.stack 0 old)⟩

/-- Surcharge at the counter for a kick. -/
def surcharge (j : Kick) (x : Customer) : StressInverse.Receipt :=
  desk.raw (slide desk x.1.v (rootForce x j)) +
    desk.stress (slide desk x.1.v (world.draw (extra x j)))

private lemma charged {j} (hs : Soft j) : shop.Disturbance (fun ζ => surcharge (ζ • j)) := by
  refine canteen.disturbance (F := fun ζ x => forces x (ζ • j) 0)
    (S := fun ζ x => extra x (ζ • j)) highway
    (fun _ hz _ hx => tiny_price hx (hs.scale hz.le))
    (fun _ h k _ hp => (response_mark hp h k hs).2) ?_ ?_
  · intro x hx
    have h := result hx (hs.scale (ζ := 0) (by simp))
    rw [zero_smul] at h ⊢
    rw [extra, forcedLoad, forcedBatch, forces, (h.zero rfl).1, (h.zero rfl).2, sub_self]
    exact ⟨rfl, rfl⟩
  · rw [Hosted.tier]
    change _ ≤ limit / 2
    trop [Tray.halves, Tray.limit_low]

end

/-! ## Restoration with kick

When the perturbed invoice is paid, we get the station's
leaf run back with exactly the appealing force. Translate to
root PDE and then apply the forced restoration.
-/

section

variable {x : Customer} {j : Kick} (hx : shop.Here x)
variable (res : Force.Result score.stack pantry.stock terms (plainBatch x) j kickCost)
variable (run : Active desk.U Playbill.house desk.launch desk.K (air launch (pack x))
    (rootMotion x) (rootStress x j) (StressInverse.vertical f.seed) (rootForce x j))
include hx res run

/-- Root PDE in hand: get catch (weave and root identity)
and the launch/load licenses for propagation to leaf. -/
private lemma sails :
    Catch score pantry terms (forcedRun x j) (rootMotion x) Playbill.through ∧
      banner.Announced 1 (tree.choir x.2) Playbill.through (forcedRun x j) (forces x j) := by
  have s := Purpose.service .O
  have y : Yield score.stack pantry.stock terms (forcedBatch x j) Playbill.through (forcedRun x j) :=
    Shape.setup.facts.yield res.ready
  refine ⟨⟨y.weave Shape.setup, ?_⟩, ?_⟩
  · rw [← correction_eq x.1.v]
    refine (fed (highway.calm hx)).restore
      (y.root.trans (s.root _ _)) ?_
    rw [eraLedger]
    change ∀ _ ∈ desk.D, _
    rw [floor]
    intro q hq
    exact run.1.move.vol q (desk_U.symm ▸ hq)
  · have fit := Shape.heading.fits
    have fine := Campaign.fine hx
    have l (i : Slot 5) : Volley.Launch (plainBatch x) (tree.choir x.2) i :=
      s.launch fine _ _ (Fin.le_last _)
    have v := (s.loud fine).voices
    have cov (i) : score.stack.LaunchCov i ((plainBatch x).seed i).1 := by
      rw [(l i).seed]
      exact (fit.launch_one (v i (Fin.castSucc_lt_last _))).2
    obtain ⟨load, init⟩ := res.launch cov fun i =>
      y.of_latch (Fin.le_last _) (l i).fixed
    exact fit.forced v load fun i _ => (init i).trans (l i).seed

private lemma restore [Datebook]
    (echo : Echo desk Playbill.house x.1
      (air launch (pack x)) f.seed (rootStress x j) (rootForce x j))
    {due} (claim : Claim desk x.1 0 due) {F}
    (read : ∀ ξ, EqOn (kickAt j ξ) (F ξ) (screen ×ˢ Playbill.house)) :
    Campaign.Restored x j F due := by
  obtain ⟨c, a⟩ := sails hx res run
  have stage : Stage score Playbill.house desk.K :=
    ⟨Datebook.U.symm ▸ jornada_g.time, Datebook.W.symm ▸ jornada_g.op, Datebook.W.subset,
      Shape.matched.core, Shape.matched.inset⟩
  -- Propagate, using also root anchoring to ghost from Echo
  have anchor := echo.start
  have size := echo.size
  have run' := run
  simp only [desk_launch, desk_Y, desk_U, desk_K] at anchor size run' stage
  have step := Shape.heading.fits.restore c.weave a
    (U := screen) Datebook.U Datebook.start stage jornada_g.op c.root
    (anchor.trans jornada_g.anchor) size
    (π := f.seed) (H := (pack x).shorter t1 nodeStar) run'
  refine ⟨c, claim, ?_, ?_, ?_⟩
  · rw [← dial]; exact pin_g.add claim.pin
  · intro ξ
    have leaf : forces x j through = j := Force.leaf ..
    have run := (step ξ).1
    rw [leaf] at run
    exact { run with euler := run.euler.congr (eqOn_refl ..) (eqOn_refl ..) (read ξ).symm }
  · intro ξ
    -- Leaf emits as good as root (quiet exterior)
    rw [show SupplementaryPaths.light₁ nodeStar = desk.fade from by rw [Assigned.assignment]; rfl]
    have quiet := (step ξ).2
    rw [← desk_U] at quiet
    have incl : score.core ⊆ house := stage.inset.sub.trans stage.sub
    have e := echo.charge_eq claim.pin run (prod_mono subset_rfl incl) quiet
    rw [claim.alpha, zero_smul, add_zero] at e
    exact e

end

wvariable Datebook
variable [CellTheory]

/-- Paying both surcharges yields the true solver bill. Hence root PDE
and account identity by Echo; apply restoration. -/
private lemma paid {x} (hx : shop.Here x) {j} (hs : Soft j)
    {F} {q} {ζ : 𝓡}
    (read : ∀ ξ, EqOn (kickAt j ξ) (F ξ) (screen ×ˢ Playbill.house))
    (pay : desk.ρ x.1 = booking x + (surcharge j x + ζ • (0, 0, q))) :
    Campaign.Restored x j F (order x + ζ • q) := by
  have sp := tiny_price hx hs
  have launch : g.seed + x.1.p = f.seed := by
    have h : x.1.p - (f.seed - g.seed) = 0 :=
      hx.money.height.zero (by rw [Hosted.tier]; decide)
    rw [sub_eq_zero.mp h, add_sub_cancel]
  have r := result hx hs
  have hv := highway.calm hx
  have regs : RegularOn (rootStress x j) desk.D ∧
      RegularOn (slide desk x.1.v (rootStress x j)) desk.D :=
    r.ready.reg Shape.setup canteen climate hv
  have regf : RegularOn (rootForce x j) desk.D :=
    (canteen.force sp.1 sp.2.1).reg climate.layout.ok.sheet
  have echo := resonance (x := x) hv launch regs.1 regf
  rw [surcharge, extra, map_sub, slide_sub] at pay
  have posted := ((bid .O).reg hx le_rfl).2
  have eq := pay.trans (invoice_more highway.office _ _ _ posted regs.2 _ _ _)
  obtain ⟨ha, cl⟩ := (echo.law _ _).mp ⟨hx.valid highway.toOK, eq⟩
  exact restore hx r ha echo cl read

/-! ## Reactivation -/

wvariable Ink Playbill.Semiplay Repinning.Purses

/-- Fly from the pilot, responding both to force and to appeal
on the pack. -/
theorem reactivate (r : fleet.Open) {j F} (k : Campaign.Kicked j F)
    {q} (c : Covered desk (0, 0, q) limit) :
    ∃ X, Response j F q X := by
  have ok := highway.toOK
  have s := k.toSoft
  obtain ⟨X, p, e, pay⟩ := Account.family shop (quote r) ok.here
    settled.2 ((charged s).add ok (.signal ok c))
  refine ⟨X, p, e, ?_, fun z hz => paid (p.here _ hz) (s.scale hz.le) (k.read z) (pay z hz),
    (response_mark p .id (fun _ h => h) s).1⟩
  -- At disc center force disappears and we recognize the leaf
  have z := result (x := pilot) ok.here (s.scale (ζ := 0) (by simp))
  rw [zero_smul] at z
  rw [station, forcedRun, forcedBatch, (z.zero rfl).1]
  exact Recall.lay

end PressureFeedback.RP.Campaign

end

end OAI.MathematicalPhysics.NavierStokes
