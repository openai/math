module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Pieces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EchoOfStationSolution
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyRegister
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Hook
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Badge
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Steer
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Station pieces in EP

Establishing StationService. Kinematic and price estimates already for
candidates; restore the motion in a settled display.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback NonlinearStack
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open SupplementaryPaths Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (Stage Tray)
open HarmonicTransfer (FarApart)
open JoinedLayer (Page)
open Return (Baseline)
open Material (Farm)
open BufferedCylinder (Day Hall Signal Appointment)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

open CoupledStages Motor

/-!
## Operating on candidates

Kinematics through arbitrary cut, velocity identification, Ghost capture
against the leader (including translation of the stock frame price
into the day gauge).
-/

section

variable [Scale] [p : Params]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (now)

section

wvariable Datebook

lemma site : world.S = alcove dates := by
  change world.U ×ˢ (world.W ×ˢ univ) = _
  rw [Datebook.U, Datebook.W]
  ext
  exact and_congr_right (fun _ => and_iff_left trivial)

lemma site_mem {t x} (ht : t ∈ dates) (hx : x ∈ house) (θ) : (t, x, θ) ∈ world.S :=
  site.symm.subset ⟨ht, hx⟩

end

section

wvariable Shape

lemma phase (s) : (score s).phase.theta = PolarPhase.EP.plan.theta :=
  (Shape.surface s).uses.theta

end

section

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

lemma ReadsNow.station [Theatre]
    {Y Z f g} (h : ReadsNow dates Y f) (m : ReadsNow dates Z g)
    {s : Stage} {δ} (l : MovingDomain.LineExtensionBound (front s.launch) (f - g) δ)
    (ξ) {t} (ht : t ∈ dates) :
    Near s.launch (view Y ξ) (view Z ξ) t δ :=
  h.near m (Theatre.front _) rfl rfl l ξ ht

end

namespace Exposed

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm ReferenceMotion.Plate
  JoinedLayer.Page BufferedCylinder.Signal BufferedCylinder.Appointment Return.Baseline
  CoupledStages.Calendar StageGeometry

variable {s : Stage} {x : StressInverse.Pose} {b : StackData} {i k : Cut}
  (h : Exposed s x b k)
include h

lemma shorten (hi : i ≤ k) : Exposed s x b i :=
  ⟨h.money, h.ready.mono hi, h.root⟩

lemma ride [OnSet] [FarApart] [Motorway] : Ride (camera s) x.v float :=
  (mild_of_money h.money).ride (OnSet.climate _)

wvariable Shape SolverTheory

lemma yield : Yield (score s).stack (pantry s).stock terms b k (resolve s b k) :=
  (Shape.setup s).facts.yield h.ready

lemma weave :
    Glue.Weave (score s).stack (pantry s).stock terms (resolve s b k) k :=
  h.yield.weave (Shape.setup s)

wvariable OnSet FarApart Motorway Canteen

lemma caught : Catch (score s) (pantry s) terms (resolve s b k) (projector s x) k := by
  refine ⟨h.weave, ?_⟩
  have f := (service s).feed (mild_of_money h.money)
  exact f.restore (h.yield.root.trans h.root)
    (h.ride.sails.move (by rw [OnSet.era_dom]; exact h.money.valid.current.div)).vol

lemma reads [Datebook] :
    ReadsNow dates (stationFilm s x b k) (RP.now (stationFilm s x b k)) := by
  intro ξ t y ht _
  change sample PolarPhase.EP.plan.theta ξ (RP.now _) (t, y) =
    RP.now (sample PolarPhase.EP.plan.theta ξ _) _
  rw [← phase s]
  exact ((matched s).at_sample h.caught ξ (Datebook.U.symm.subset ht)).symm

end Exposed


/-! ### Ghost capture -/

namespace Capture

open Real (exp log)

section FramePrice

omit p

variable {I : Type} [Fintype I] [DecidableEq I] [PantryAPI]
  {w : World I} {l : Pantry w}

lemma norm_bar_le (h : l.OK) {F G c} (b : (l.stock.columns 0).B (F - G) c)
    {p : SymbolAlgebra.Pt I} (hp : p ∈ w.S) {d} (hd : 0 < d) (e : l.r p.1 = log d) :
    ‖Geo.bar d (w.pathM p.2 F p.1 - w.pathM p.2 G p.1)‖ ≤ exp c := by
  refine (Matrix.norm_le_iff (Real.exp_pos _).le).mpr fun i j => ?_
  rw [Geo.bar, Geo.scale, Matrix.mul_diagonal, norm_mul, diagonal_rate hd]
  have mem := h.dom.symm.subset hp
  have mem' : p ∈ (l.ledger.day p.1).dom := h.epoch.ok.day_mem mem
  refine (mul_le_mul_of_nonneg_right
    (((h.kit.test.mp (b i j)).day _ hp.1).bound mem') (Real.exp_pos _).le).trans ?_
  rw [Pantry.price, Pantry.weight, e, Int.cast_zero, zero_mul, add_zero,
    ← Real.exp_add, sub_add_cancel]

end FramePrice

section

wvariable Shape

lemma read_lay {s r i X}
    (w : Glue.Weave (score s).stack (pantry s).stock terms r i)
    (h : (score s).Root r X 0) :
    EqOn (project (r.F i)) (rawFrame ((score s).lay r X i)) world.S := by
  intro p hp
  rw [rawFrame, ← phase s]
  have fr := w.frames_one (Shape.ok s) rfl h le_rfl hp
  dsimp only at fr
  rw [world.padM_apply _ hp.2.1, world.padM_apply _ hp.2.1] at fr
  exact fr.symm

end

wvariable Anchored Datebook

lemma frame_congr_on {Y Z} (e : EqOn Y Z (alcove dates)) :
    EqOn (rawFrame Y) (rawFrame Z) world.S := by
  rintro ⟨t, x, θ⟩ hp
  let ξ := θ - PolarPhase.EP.plan.theta x
  have o := Anchored.world_ok.open_U.prod Anchored.world_ok.open_W
  have m := o.mem_nhds (x := (t, x)) ⟨hp.1, hp.2.1⟩
  have eqn : EqOn (view Y ξ) (view Z ξ) (world.U ×ˢ world.W) := fun _ h =>
    e (site.subset ⟨h.1, h.2, trivial⟩)
  exact Geo.reel_congr (eqn.eventuallyEq_of_mem m)

wvariable Backdrop PantryAPI FarApart

lemma accurate {F G} (b : (pantry sg).stock.F.B (F - G) (-(terms.a roundE)))
    {t x θ} (hp : (t, x, θ) ∈ world.S) :
    ‖Geo.bar₂ (d₁ Geo.Ghost.station t)
      (project F (t, x, θ) - project G (t, x, θ))‖ ≤ (PolarPhase.pr 365)⁻¹ :=
  have h := Anchored.pantry_ok sg
  have hd := zero_lt_one.trans_le (Backdrop.one le_rfl t)
  have e := congrFun (Datebook.r sg) t
  (max_le (norm_bar_le h b.1 hp hd e) (norm_bar_le h b.2 hp hd e)).trans
    (by change exp (- (inferInstance : Params).B 366) ≤ _; tfast)

wvariable Shape OnSet SolverTheory Motorway Canteen

lemma capture {x b Y} (h : Exposed sg x b roundE)
    (e : EqOn Y (stationFilm sg x b roundE) (alcove dates)) : Print b Y := by
  have reads : EqOn (project ((resolve sg b roundE).F roundE)) (rawFrame Y) world.S :=
    (read_lay h.weave h.caught.root).trans (frame_congr_on e).symm
  have bnd := h.yield.F_near _ le_rfl
  refine ⟨h.yield.region.F _, bnd, fun _ hp => reads hp, ?_⟩
  intro t ht x hx θ
  have hp := site_mem ht hx θ
  change ‖Geo.bar₂ _ (rawFrame Y _ - _)‖ ≤ _
  rw [← reads hp]
  exact accurate bnd hp

end Capture

end

/-!
## Screening the station footage

Reading candidate prices:
* absolute comparison with A19;
* insertion upgrade with wavelengths;
* analytic comparison caused by the second and third transactions.
-/

section

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (now)
open Real (exp)

variable [Scale]

section Shift

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
  [Algebra ℚ A] [NormedAlgebra 𝓡 A] {J : ℕ}
  {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A} {t : Terms J}

lemma toll (h : t.OK) (i : Slot J) {j} (le : j ≤ i.castSucc) :
    tax (t.p i) - t.w i.castSucc ≤ t.a 0 - t.w j :=
  sub_le_sub ((h.tax_lt_a i).le.trans (h.a_decreasing.antitone (Fin.zero_le _)))
    (h.w_increasing.monotone le)

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Glue (offset)

/-- Offset shift, telescoping glue insertion as cuts of a batch advance.
We use a coarse uniform log-cost `a 0` here. -/
lemma shift [SolverTheory] [CellTheory]
    (h : Setup w s t) {b j k} (r : Ready w s t b k) (le : j ≤ k) :
    s.disp.B (Glue.offset w (solve w b k) k - Glue.offset w (solve w b j) j) (t.a 0 - t.w j) := by
  refine Glue.segment (f := fun l => Glue.offset w (solve w b l) l) le ?_
  intro i lo hi
  have ri := r.mono hi
  have prev := ri.mono Fin.castSucc_lt_succ.le
  exact s.disp.mono (((h.facts.yield ri).weave h).insert
    ((h.facts.yield prev).weave h) (h.facts.telescope ri).change) (toll h.terms i lo)

end Shift

variable [p : Params] [FarApart]

lemma headroom :
    terms.a 0 - terms.w 0 ≤ -p.B 429 := by
  change p.B 399.7 - (p.B 430 - p.B 399.3) ≤ _
  rw [← Real.exp_le_exp]
  tfast

section

wvariable Backdrop

lemma allowance (h : terms.OK) (j) (t) :
    exp (terms.a 0 - terms.w (PolarPhase.EP.pNode j)) ≤ peelPrice nodeN j t := by
  rw [sub_eq_add_neg, Real.exp_add, ← h.norm_ell]
  have wave : terms.ell (PolarPhase.EP.pNode j) = PolarPhase.P.ell j := PolarPhase.EP.ell_P j
  rw [wave]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (le_div_iff₀ (zero_lt_one.trans_le (Backdrop.one le_rfl t))).mpr ?_
  refine (mul_le_mul_of_nonneg_left (Backdrop.upper t) (Real.exp_pos _).le).trans ?_
  change PolarPhase.pr 399.7 * PolarPhase.pr 421 ≤ _
  tfast

lemma rear (L : Chair) :
    (row L nodeN).sheet.Sub (front L) := by
  unfold row front
  apply VorticityClearance.turn_sub
  · exact subset_rfl
  · exact fun _ _ => subset_rfl
  intro p _ v h
  have z : Z ≤ Z * d₁ nodeN p.1 ^ 3 :=
    le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (Backdrop.one le_rfl _))
  exact (StressInverse.cap_mono (show 0 < H by tfast) (by tfast) z v).trans_lt h

end

namespace Exposed

wvariable Shape Datebook OnSet SolverTheory CellTheory Motorway Canteen PantryAPI

variable {s x b k} (h : Exposed s x b k)
include h

lemma price :
    LineExtensionBound (front s.launch)
      (RP.now (stationFilm s x b k) - aside (RP.now (Plate.y nodeN)))
        (PolarPhase.pr 429)⁻¹ := by
  rw [← Datebook.ledger]
  have e : (PolarPhase.pr 429)⁻¹ = exp (-p.B 429) := (Real.exp_neg _).symm
  rw [e]
  refine (matched s).absolute h.caught h.ride ?_ (fun i _ =>
    (toll (Shape.setup s).terms i (Fin.zero_le _)).trans headroom)
  change float * StressInverse.Tier.E.resolution ^ 4 ≤ _
  tfast

lemma filed : MovingDomain.HasLineExtensionBound (front s.launch) (stationFilm s x b k) := by
  rw [← sub_add_cancel (stationFilm s x b k) (aside (Plate.y nodeN))]
  exact (h.price.fst.add (Loan.aside (h := (OnSet.climate s).belt.position) _)).filed

wvariable Theatre Backdrop

lemma upgrade {j} (hj : PolarPhase.EP.pNode j ≤ k) :
    Side s dates (stationFilm s x b k)
      (stationFilm s x b (PolarPhase.EP.pNode j)) (peelPrice nodeN j) := by
  intro ξ t ht
  refine h.reads.station (h.shorten hj).reads
    (LineExtensionBound.mono ?_ (allowance (Shape.setup s).terms j t)) ξ ht
  rw [← Datebook.ledger]
  exact (matched s).diff h.caught (h.shorten hj).caught (shift (Shape.setup s) h.ready hj)

wvariable Anchored

lemma scene : Scene s k nodeN dates (stationFilm s x b k) where
  filed := h.filed.restrict (rear _)
  tag := h.weave.tag_lay (b := banner) Anchored.world_ok le_rfl rfl _
  blind t y _ θ φ agree := by
    refine h.weave.early_lay Anchored.world_ok le_rfl _ (t, y, φ) θ ?_
    have sl : (score s).slot = PolarPhase.EP.slot := (Shape.surface s).uses.slot
    rw [sl]
    exact agree
  near ξ t ht := by
    refine h.reads.station (.plain _ _) (h.price.mono ?_) ξ ht
    refine (le_div_iff₀ (zero_lt_one.trans_le (Backdrop.one le_rfl t))).mpr ?_
    exact (mul_le_mul_of_nonneg_left (Backdrop.upper t) (by tfast)).trans (by tfast)

lemma screened : Screened s k (stationFilm s x b) where
  reel := ⟨fun le => (h.shorten le).scene, h.upgrade⟩
  filed := h.filed
  close ξ _ ht := h.reads.station (.plain _ _) h.price ξ ht

end Exposed

/-! ## Across insertion, by analytic variation at the Ghost cut -/

namespace Insertion

wvariable Shape Datebook OnSet SolverTheory Motorway Canteen

variable {x : 𝓡 → StressInverse.Pose} {b}
  (h : ∀ z, ‖z‖ < 1 → Exposed sp (x z) (b z) roundE)
  (v : Pulse lot (fun z => (x z).v))
  (m : Family (Mark.analytic _) (score sp).stack (pantry sp).stock b roundE)
include h v m

lemma plot : Pulse (front sp.launch).dom
    (fun z => RP.now (stationFilm sp (x z) (b z) roundE) -
      aside (RP.now (Plate.y nodeN))) := by
  have f := Motorway.pulse (v := fun z => (x z).v)
    (fun z hz => mild_of_money (h _ hz).money) v (OnSet.climate sp)
  intro p hp
  have g := (Shape.setup sp).facts.marked (fun z hz => (h _ hz).ready) m
  exact ((matched sp).pulse (fun z hz => (h _ hz).caught)
    g f.position f.velocity p (site.symm.subset hp)).sub (Disc.const _)

wvariable CellTheory PantryAPI Theatre

lemma insertion {a} (ha : ‖a‖ ≤ rc / rg) :
    Matched dates (stationFilm sp (x 0) (b 0) roundE) (stationFilm sp (x a) (b a) roundE) := by
  rw [rc_eq] at ha
  have lt : ‖a‖ < 1 := ha.trans_lt (by tfast)
  intro ξ t ht
  refine (h _ lt).reads.station (h 0 (by simp)).reads ?_ ξ ht
  refine LineExtensionBound.mono (A := ‖a‖ * (PolarPhase.pr 429)⁻¹) ?_ ?_
  · rw [← sub_sub_sub_cancel_right _ _ (aside (RP.now (Plate.y nodeN)))]
    exact (Sheet.good (front sp.launch).sheet (AsymptoticVector3 × AsymptoticVector3)).schwarz
      (f := fun z => now (stationFilm sp (x z) (b z) roundE) - aside (now (Plate.y nodeN)))
      (by tfast) (plot h v m) (fun _ hz => (h _ hz).price) lt
  · exact (mul_le_mul_of_nonneg_right ha (by tfast)).trans (by tfast)

end Insertion

end

/-!
## Restoring

Restoration at the station. Given a settled candidate we

* refer to A19 for the nominal run;
* use the echo law, turning the invoice into root dynamics;
* propagate root to leaf, using latch for the launch;
* read back the launch-neutralization and charge with the echo law.
-/

lemma tally {A : Type} [AddCommGroup A] {station fee self request extra source : A}
    (hs : station = fee + self)
    (hr : request = self + (extra + (fee - source))) :
    request = station + extra - source := by
  rw [hs, hr, ← add_sub_assoc, ← add_sub_assoc, add_comm extra fee, ← add_assoc, add_comm self]

section Restoration

variable [Scale] [p : Params]

namespace Exposed

section

wvariable Backdrop Reference.Laws YardLaws

lemma nominal (s) :
    Tour t1 nodeN house (mark s) WindingPlacement.gate₁ Reference.potential
      (Plate.y nodeN) 0 0 :=
  (matinee.tour le_rfl).grow (back_row _) (house_inset _)

abbrev air (b : Repinning.Pack) := Function.uncurry (b.shorter t1 nodeN)

wvariable GridOK Routes Cadence.Calendar BufferedCylinder.Dates Motorway OnSet FarApart
  NearlyInternal.ColKernelTheory HarmFrame HarmCol

lemma request_echo {s x} (hx : (camera s).Money x rg) {S} (reg : RegularOn S lot) :
    RP.Echo (camera s) house x (air x.b) (Reference.potential + x.p) S 0 := by
  have apply := RP.Echo.at_station (L := s.launch) (by cases s <;> decide) PortEnvironment.cargoE
    (X := 0) (x := x) (b := float) (a := Reference.potential) (S := S) (F := 0)
  have air_eq : RP.air s.launch = air := by cases s <;> rfl
  rw [← camera_eq, air_eq, zero_add] at apply
  exact apply (OnSet.world _) (mild_of_money hx) (nominal s).euler (nominal s).launch reg (.const _)

end

section

wvariable JoinedLayer.Page BufferedCylinder.Appointment Return.Baseline Backdrop HarmFrame

lemma chorus (s) : RP.chorus (camera s) house = Repinning.emit Reference.circle := by
  refine emit_hours (dim_eqOn ?_)
  intro t ht lit
  have date : t ∈ dates :=
    ⟨ht, Backdrop.light.path Backdrop.roll.laws Backdrop.middle lit⟩
  change _ = MovingDomain.glowAt (MovingDomain.fibre lot t)
    (MovingDomain.freeze (Plate.y nodeN) t)
    (MovingDomain.freeze (Plate.play nodeN).credit t)
  rw [show MovingDomain.fibre lot t = house from Set.ext fun _ => and_iff_right date]
  rfl

end

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm
  ReferenceMotion.Plate JoinedLayer.Page BufferedCylinder.Signal
  BufferedCylinder.Appointment Return.Baseline Shape SolverTheory

variable {s x b} (h : Exposed s x b s.cut)
include h

wvariable Datebook Anchored OnSet Backdrop Theatre Reference.Laws YardLaws FarApart
  GridOK Routes Cadence.Calendar BufferedCylinder.Dates HarmCol
  PantryAPI CellTheory NearlyInternal.ColKernelTheory Motorway Canteen
  HarmFrame Slot.Stress

lemma release {m} (t : Tight s) (cleared : Cleared s s.cut (script x m))
    (v : (flag s).Voices m s.cut) (l : Hears s b m) (paid : Funded s x b m) :
    Released s (Playbill.footage s x b m) := by
  have screen := h.screened
  have ref := nominal s
  -- Invoice gives Echo's root dynamics + its payment.
  have echo := request_echo (S := ticker s b s.cut) h.money
    (h.ready.reg (Shape.setup s) (service s) (OnSet.climate s) (mild_of_money h.money)).1
  obtain ⟨act, claim⟩ := (echo.law Slot.tau
    (Repinning.Base.repin x.b.clip, supplement s.cut (script x m))).mp
      ⟨h.money.valid, by rw [slide_zero]; exact paid⟩
  have matchups := matched s
  have stage : Glue.Stage (score s) house (camera s).K :=
    ⟨Datebook.U.symm ▸ ref.time, Datebook.W.symm ▸ ref.op, Datebook.W.subset,
      matchups.core, matchups.inset⟩
  -- Propagate down the stack; the unforced launches are as advertised.
  have fit := (Shape.heading s).fits
  have a := fit.unforced v fun i hi =>
    (h.yield.of_latch hi (l i hi).fixed).trans (l i hi).seed
  have step := fit.restore h.weave a Datebook.U Datebook.start
    stage ref.op h.caught.root (echo.start.trans ref.anchor) echo.size
    (π := Reference.potential + x.p) (H := x.b.shorter t1 nodeN)
  simp only [Pi.zero_apply, world.padV_zero] at step
  specialize step act
  rw [show ((flag s).staff world).phase.theta = _ from phase s] at step
  refine ⟨cleared, t, screen, fun ξ => (step ξ).1, cheap_of_money h.money, claim.r, claim.pin, ?_⟩
  -- Echo payment accounts for actual emissions by quietness.
  intro ξ
  have incl : (score s).core ⊆ house := stage.inset.sub.trans stage.sub
  have quiet := (step ξ).2
  have c := echo.charge_eq claim.pin act (prod_mono Subset.rfl incl) quiet
  rw [chorus, claim.alpha] at c
  exact tally c claim.request

end Exposed

end Restoration

open Filter

public theorem develop [SolverTheory] [CellTheory] [NearlyInternal.ColKernelTheory]
    [PantryAPI] [HarmFrame] [HarmCol] :
    WStep (CoupledStages.Shape Anchored Datebook OnSet Backdrop Theatre FarApart YardLaws
      GridOK Routes Cadence.Calendar BufferedCylinder.Dates
      Motorway Canteen Reference.Laws Slot.Stress)
      (: StationService) := by
  filter_upwards
  intros
  exact {
    release := fun h => Exposed.release h
    capture := fun h => Capture.capture h
    insertion := fun h v m => Insertion.insertion h v m }

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
