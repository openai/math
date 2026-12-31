module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Portray
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Persistent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import Mathlib.Analysis.Calculus.Deriv.CompMul
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge.Arrival

/-!
# The cleared solution

Reading off receipts from the successful solve:
absolute pack account, geometry and hotel codicil.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped Repinning.Fast FastCol FastMatrix Matrix Matrix.Norms.Elementwise

open Repinning

-- Common hypotheses.
wvariable Booking Accepted Hotel Customs GridOK ReferenceMotion.Plate.OnScreen SkiffLaw AeroLaw
variable [HarmonicTransfer.FarApart] [YardLaws] [Purses] [HarmCol]
variable [Geo.SectorTheory] [Geo.CollarTheory]

variable {l : Stock} {x e : Pose}

abbrev clear (x : Pose) : Cleared := ⟨trip x, x.Y, total x⟩

def high : Stock := ⟨tower, by change slim ≤ R₂ nodeV ^ 2; trop [GridOK.v.lo]⟩

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Base] [HarmonicTransfer.Return.Baseline]
  [Accepted] [Hotel] [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet]
  [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff]
  [SkiffLaw] [AeroLaw] [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem limit : high.Z ≤ rate 812 := by
  change R₂ nodeV ^ 2 ≤ _
  trop [GridOK.v.lo, GridOK.v.hi]

namespace Solved

variable (s : Solved low plain full x)
include s

omit [ReferenceMotion.Plate] [Accepted] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem lab : Playing low x := s.small.raise
omit [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet]
  [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [SkiffLaw] [AeroLaw] [HarmCol] in
theorem agreed : Agreement x true := (track s.lab true).mp s.drift
omit [Booking] [ReferenceMotion.Plate] [Accepted] [Hotel] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem dock : Docked x := s.entry
omit [Accepted] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [AeroLaw] [YardLaws]
  [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem det : Start x := SkiffLaw.volume s.lab s.dock
omit [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem blown : Blown x := (AeroLaw.blow s.lab s.agreed s.det).1

omit [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem move (σ) : MovingDomain.Move lodge.S (x.Y σ) := (s.blown.euler σ).move

omit [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [SkiffLaw] [AeroLaw] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem safe (σ) : ∀ p ∈ lodge.S, Safe p.1 (x.Y σ p) :=
  fun _ hp => s.lab.safeG σ (s.lab.mapsN σ hp)

omit [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [SkiffLaw] [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem pin : Pin RP.D (total x) :=
  Pin.add Accepted.owner.resident.balanced.pin s.lab.pin

omit [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem spans [Itinerary] : Spans (total x) :=
  Itinerary.spans (EqOn.mono PortEnvironment.Launch.stepK.pin s.pin)

omit [Customs] [GridOK] [AeroLaw] [HarmCol] in
theorem warp : letI := clear x; Warped :=
  letI := clear x
  ⟨low.ok, (low.folio.rules low.studio.fresh).filed,
    s.lab.bill s.small.small (SkiffLaw.wet s.lab s.dock), fidelity s.small⟩

omit [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] in
theorem redeems : Redeems RP.D (total x)
    ((trip x 0).earned + emit (RP.fade (x.Y 0) (velocity x.Y 0)) - emit Base.source) := by
  refine ⟨s.pin, ?_⟩
  have h : request incumbent.x = plain.earn 0 - emit Base.source := by
    change _ = echo initialPose false - _
    rw [AeroLaw.initial]
    exact Accepted.owner.resident.balanced.request_eq
  rw [total, request_add, h, s.earn,
    ← (AeroLaw.blow s.lab s.agreed s.det).2]
  change _ = full.earn x - _
  abel

omit s [LaunchLabels.Address] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Base] [Accepted] [Hotel] [Act] [Encore] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff]
  [SkiffLaw] [AeroLaw] [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem increase {l k : Stock} (g : l.folio.grows k.folio)
    (t : Holds l x radius) : Holds k x radius := by
  have p {f A} (w : Wage l f A) : Wage k f A :=
    let fr := raise (f := f) g w.fresh
    ⟨w.nonneg, fr, fun h σ =>
      let d := w.day h σ
      let c := Folio.carries g h
      ⟨⟨c.pull d.full, c.pull d.height⟩, c.pull d.shift, c.pull d.vertical⟩⟩
  exact ⟨⟨_, p t.w, rfl⟩, ⟨_, p t.k, rfl⟩, t.2.2⟩

omit [ReferenceMotion.Plate] [Accepted] [Hotel] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [SkiffLaw] [AeroLaw] [YardLaws]
  [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem raise_high : Holds high x radius := increase (l := low) (fun _ => high.tall) s.small

omit [ReferenceMotion.Plate] [Accepted] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem paid : Playing high x := s.raise_high.raise

end Solved

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Base] [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff] [SkiffLaw] [AeroLaw]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem timely_day {f : Film} (hf : high.folio.Fresh f) (σ) {A} (ha : 0 ≤ A)
    (ht : MovingDomain.Timely high.ledger (f σ) A) (h : Hour) :
    MovingDomain.LineExtensionBound (high.day h) (f σ) A :=
  high.folio.improve hf σ ha fun _ hp => ht _ hp.1

abbrev aired (x : Pose) : Film :=
  letI := clear x
  airing

omit [RP.BannerID] [Booking] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Base] [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem air (x : Pose) (σ) : EqOn (aired x σ) (x.Y σ) lodge.S :=
  fun _ hp => ite_eq_left hp.1

namespace Solved

variable (s : Solved low plain full x)
include s

omit [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem moving (σ) : MovingDomain.Move lodge.S (aired x σ) := (s.move σ).congr (air x σ)

omit [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem lamp {m n : Vec} (eq : EqOn m n lodge.S) (σ) :
    EqOn (light lodge.S (aired x σ) m) (light lodge.S (x.Y σ) n) lodge.S :=
  fun _ hp => light_trim (s.move σ) (s.moving σ) hp subset_rfl
    (fun _ h _ => h) (fun _ h => air x σ h) (fun _ h => eq h)

omit [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem codicil : letI := clear x; Codicil := by
  let := clear x
  have r := SkiffLaw.served s.lab
  have c : Curtains high x := AeroLaw.curtains s.paid
  have up {n : Vec} (h : MovingDomain.Inside annex.S annex.K n) :
      MovingDomain.Inside lodge.S theaterRoom.K n :=
    fun _ hp ne => ⟨hp.1, (h hp ne).2.1⟩
  refine ⟨r.tack, r.reg, ?_, ?_, ?_, s.paid.freshY.congr (air x), ?_, ?_⟩
  · intro σ
    exact ofDay (l := high) fun h =>
      ((s.paid.posY σ h).mono (by tfast)).congr
        fun _ hp => air x σ hp.1
  · intro σ
    exact ofDay (l := high) fun h =>
      ((s.paid.speedY σ h).mono (by tfast)).congr fun _ hp =>
        MovingDomain.dot_congr ((air x σ).eventuallyEq_of_mem (space_open.mem_nhds hp.1))
  · intro σ p hp
    change Safe _ (aired x σ p)
    rw [air x σ hp]
    exact s.safe σ p hp
  · intro n hf hin σ A ha ht p hp
    have k h := (c hf (fun σ => up (hin σ))).2 h σ A (timely_day hf σ ha ht h)
    exact ofDay (l := high) (a := fun _ => A)
      (fun h => (k h).congr fun _ h => s.lamp (eqOn_refl ..) σ h.1) _ hp.1 _ hp.2
  · exact fun _ hf hin => (c hf (fun σ => up (hin σ))).1.congr
      (fun σ => s.lamp (eqOn_refl ..) σ)

end Solved

/-!
## Replaying the response to a linear demand

A `Shot` simultaneously works at unit and tiny scale.
For a small velocity addition read on stage, plus an external bill,
get an actual lift `a • e`; `e` itself still fits in budget.
Taking full advantage of this normalized version:

* Use the normalized line to get sharper prices.
* Also, replay the skiff on that line, so the actual size `a` is
  still in bounds. This gives a hybrid finite/linear statement about
  solution and bill.
-/

omit [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Act] [Encore]
  [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff] [SkiffLaw]
  [AeroLaw] [HarmonicTransfer.FarApart] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem linear_term {f : 𝓡 → Bill} (hp : Bill.Plot f)
    (h : ∀ z, ‖z‖ < 1 → Cash RP.D (f z) warm) :
    ∃ b, AnalyticBall.HasSlope f b ∧ ∀ z : 𝓡, ‖z‖ < 1 →
      Cash RP.D (f z - f 0 - z • b) (‖z‖ ^ 2 * warm) := by
  have g := Purses.totalCash dial
  obtain ⟨b, d, -, rem⟩ := g.linear (by positivity) hp
    (fun _ hz => g.sub (h _ hz) (h 0 (by simp)))
  exact ⟨b, d, rem⟩

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [RP.BannerID] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Base] [HarmonicTransfer.Return.Baseline] [Accepted]
  [Hotel] [Act] [Encore] [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet]
  [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Motif] [Skiff] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem derive_scale (f : Pose → AsymptoticVector3) (a : 𝓡) :
    deriv (fun z => f (path x (a • e) z)) 0 = a • deriv (fun z => f (path x e z)) 0 := by
  simpa only [zero_mul, mul_comm a, path_mul]
    using deriv_comp_mul_left a (fun z => f (path x e z)) 0

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Encore] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem η_scale (a : 𝓡) : x.η (a • e) = a • x.η e :=
  funext₂ fun σ q => derive_scale (fun x => x.Y σ q) a

omit [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm]
  [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Encore] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Skiff] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem δ_scale (a : 𝓡) : (a • e).δ true = a • e.δ true := by
  funext σ q
  exact mul_left_comm (rhythm q) a _

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Encore] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Motif] [Skiff] [SkiffLaw] [AeroLaw] [HarmonicTransfer.FarApart]
  [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem tune {Y η} (h : RegularOn η lodge.S) (a : 𝓡) :
    EqOn (stir Y (a • η)) (a • stir Y η) lodge.S := by
  intro q hq
  have d : MovingDomain.dot (a • η) q = a • MovingDomain.dot η q :=
    (h.regAt (space_open.mem_nhds hq)).cdr.dirDerivWithin_const_smul a _
  simp [stir, d, Matrix.mulVec_smul, smul_sub]

omit [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet]
  [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Motif] [Skiff] [SkiffLaw] [AeroLaw] [HarmCol] in
private theorem Row.tuned (h : Row high x e) (σ)
    (m : MovingDomain.Move lodge.S (x.Y σ)) :
    MovingDomain.LineExtensionBound (print tower) (stir (x.Y σ) (x.η e σ)) broad :=
  let r := h.reg σ
  LineExtensionBound.of_days high.ok (by positivity)
    ((r.timeDot space_open).sub (m.reg_strainY.mulVec r)).ni
    (fun t ht => h.price σ ⟨t, ht⟩ limit m)

/-- Rate demand read on stage. -/
abbrev shot (x : Pose) (u : Film) :=
  x.drift (fun σ => u σ ∘ x.M σ)

/-- Lifted direction and its normalization. -/
structure Shot (x : Pose) (u : Film) (b : Bill) (C : ℝ) (a : 𝓡) (e : Pose) : Prop
    extends Solved low plain full x where
  pos : 0 < C
  norm : ‖a‖ = rate 812.5 * C
  tiny : ‖a‖ < 1
  lift : Lifted high full x (shot x u) b (‖a‖ * radius) (a • e)

namespace Shot

variable {u b C a} (s : Shot x u b C a e)
include s

omit [Booking] [ReferenceMotion.Plate] [Accepted] [Hotel]
  [WindingPlacement.Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [Purses] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem ne : a ≠ 0 :=
  norm_pos_iff.mp (by rw [s.norm]; exact mul_pos (Real.exp_pos _) s.pos)

omit [ReferenceMotion.Plate] [Accepted] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem direction : Playing high e := by
  have b := (portfolio_good high).smul s.lift.small a⁻¹
  rw [inv_smul_smul₀ s.ne, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr s.ne)] at b
  exact Holds.raise b

omit [ReferenceMotion.Plate] [Accepted] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Customs]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [SkiffLaw]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem available : Playing high (a • e) :=
  (s.lift.small.mono (mul_le_of_le_one_left (by positivity) s.tiny.le)).raise

omit [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem variation : Variation x (a • e) true :=
  AeroLaw.variation ⟨s.paid, s.available⟩ s.agreed s.det

omit [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [HarmCol] in
theorem drift_law (σ) : EqOn (stir (x.Y σ) (x.η (a • e) σ))
    (light lodge.S (x.Y σ) (blownRub x (a • e) true σ) +
      greedy (x.Y σ) (a • e).pack + u σ) lodge.S := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := s.paid.surjM σ hq
  have d : defect x (a • e) true σ (x.M σ p) = -u σ (x.M σ p) := by
    apply response_inj s.lab σ hp
    have d := s.lift.tangent.drift σ p hp
    have eq := (Φ_chain ⟨s.paid, s.available⟩ s.agreed s.det σ hp).unique d
    rw [Matrix.mulVec_neg]
    exact add_left_cancel eq
  rw [defect, Pi.sub_apply] at d
  rw [Pi.add_apply, ← sub_neg_eq_add, ← d, sub_sub_cancel]

local notation "P" => fun z => trip (path x e z) 0

omit [Accepted] [Customs] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [AeroLaw] [YardLaws] [HarmCol] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem plot : Pass.Plot P := SkiffLaw.plot ⟨s.paid, s.direction⟩ 0

omit [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [HarmCol] in
/-- Early earnings split: "next" (early part, from the V launch)
remains a genuine tangent. For "prev" (earlier launch paths) book instead the
actual change; the refund is quadratic. -/
theorem bill :
    ∃ k refund, AnalyticBall.HasSlope (fun z => (P z).next) k ∧
      Cash RP.D refund (rate 814 * C ^ 2) ∧
      request (a • e).pack = b + returnBill (x.Y 0) (blownRub x (a • e) true 0) +
        a • k + ((P a).prev - (P 0).prev) + refund := by
  obtain ⟨k, hk, _⟩ := linear_term (Customs.next_plot s.plot)
    (fun _ hz => Customs.next dial (s.plot.valid hz))
  obtain ⟨p, hp, cost⟩ := linear_term (Customs.prev_plot s.plot)
    (fun _ hz => Customs.prev dial (s.plot.valid hz))
  refine ⟨k, _, hk, Cash.mono ((cost a s.tiny).neg) (by trop [s.pos, s.norm]), ?_⟩
  have tan : AnalyticBall.HasSlope (fun z => (trip (path x e z) 0).earned) (p + k) := hp.add hk
  have t := tan.stretch a
  simp only [path_mul] at t
  have eq := s.lift.tangent.earn.unique (t.add s.variation.bill)
  rw [sub_eq_iff_eq_add.mp eq, smul_add]
  abel

omit [HarmCol] in
theorem ending :
    letI := clear x
    Ending (u 0) b C (a • e).pack ((a • e).δ true 0) (x.η (a • e) 0) := by
  -- Actual displayed suffix agrees with this solution only on the workspace.
  -- This suffices even for emissions: the light fields themselves agree.
  let := clear x
  have ech : EqOn here (x.Y 0) annex.S := air x 0
  have en := fun {q} (hq : q ∈ annex.S) =>
    ech.eventuallyEq_of_mem (space_open.mem_nhds hq)
  have st (η) : EqOn (stir here η) (stir (x.Y 0) η) annex.S :=
    fun _ h => by rw [stir, MovingDomain.strainY_congr (en h), stir]
  have rub_eq : EqOn (rub here (x.η (a • e) 0) (vertical ((a • e).δ true 0)))
      (blownRub x (a • e) true 0) annex.S := by
    intro q hq
    rw [rub, MovingDomain.swirlDrive, MovingDomain.worldForm, MovingDomain.frame_congr (en hq),
      MovingDomain.curlY_congr (en hq)
        ((space_open.eventually_mem hq).mono fun _ h => MovingDomain.dot_congr (en h))]
    rfl
  refine ⟨?_, s.available.pin, s.lift.pinned, ?_, s.available.spark 0,
    (Row.mk s.paid s.available).reg 0, ?_, ?_, ?_⟩
  · apply s.lift.small.pack.mono <;> trop [s.pos, s.norm]
  · rw [δ_scale]
    exact ((s.direction.sealed 0).smul a).mono (by trop [s.pos, s.norm])
  · intro q hq
    rw [st _ hq, s.drift_law 0 hq]
    simp only [Pi.add_apply, greedy, ech hq]
    congr 2
    exact (s.lamp rub_eq 0 hq).symm
  · rw [η_scale]
    have g := Row.mk s.paid s.direction
    exact (((LineExtensionBound.const _ a).smul (g.tuned 0 (s.move 0))).mono
      (by trop [s.pos, s.norm])).congr ((st _).trans (tune (g.reg 0) a))
  · obtain ⟨k, r, hk, hr, bill⟩ := s.bill
    refine ⟨a, P, k, r, s.norm, s.plot, ?_, ?_, ?_, hk, hr, ?_⟩
    · exact congrArg (trip · 0) (path_zero ..)
    · intro z _
      change (path x e z).μ true 0 = _
      rw [Pose.along, δ_scale, Pi.smul_apply, smul_smul, div_mul_cancel₀ _ s.ne]
      rfl
    · intro y hy
      rw [SkiffLaw.tangent ⟨s.paid, s.available⟩ s.dock s.lift.tangent.entry 0 y hy]
      exact derive_scale (fun x => (trip x 0).fast nodeV (t1.launch, y)) a
    · rw [bill]
      have charge : rearCharge (rub here (x.η (a • e) 0) (vertical ((a • e).δ true 0))) =
          returnBill (x.Y 0) (blownRub x (a • e) true 0) := by
        apply congrArg emit
        funext t
        exact congrArg (_ • ·) (leray_trim (s.move 0) (s.moving 0) subset_rfl
          (fun _ h _ => h) (fun _ h => ech h) (fun _ h => rub_eq h))
      rw [charge]

end Shot

variable [Sales] [Profile] [Spigot] [NearlyInternal.ColKernelTheory] [HarmFrame]

theorem Solved.coda (s : Solved low plain full x) : letI := clear x; Coda := by
  let := clear x
  constructor
  intro C b u hc hcle hb hf ht
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) (show 0 < rate 812.5 * C by positivity)
  have tiny : ‖a‖ < 1 := by trop [hc, hcle, ha]
  have hp : 0 ≤ residueCost * C := by positivity
  have w : Wage high (shot x u) (broad * (residueCost * C)) :=
    s.paid.deliver limit hf hp fun h σ =>
      timely_day hf σ hp (ht σ) h
  obtain ⟨h, hh⟩ := (program high).lift s.raise_high s.pinned (s := ‖a‖ * radius)
    (by positivity) (mul_le_of_le_one_left (by positivity) tiny.le)
    (w.mono (by trop [ha, hc])) (Cash.mono hb (by trop [ha, hc]))
  have ha' : a ≠ 0 := norm_pos_iff.mp (by trop [ha, hc])
  have shot : Shot x u b C a (a⁻¹ • h) := ⟨s, hc, ha, tiny, by rwa [smul_inv_smul₀ ha']⟩
  exact ⟨_, _, _, shot.ending⟩

end PressureFeedback.VorticityClearance.Solver

/-! ## The clearance solve -/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain Cadence HarmonicTransfer BufferedCylinder
open PressureFeedback Solver

theorem honor [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame]
    [Geo.SectorTheory] [Geo.CollarTheory] :
    WStep (FarApart GridOK AppointmentOK SignalOK YardLaws
        Repinning.Profile Repinning.Sales Repinning.Purses Itinerary Customs
        Accepted Hotel Booking Spigot Motif
        ReferenceMotion.Plate.OnScreen Skiff SkiffLaw AeroLaw)
      (Cleared Bonded Warped Codicil : Coda) := by
  filter_upwards
  intros
  obtain ⟨x, s⟩ := (program low).solve
  let := clear x
  refine ⟨clear x, ?_, s.warp, s.codicil, s.coda⟩
  exact
    { valid := valid s.lab
      wear := fun σ τ _ hi => (SkiffLaw.served s.lab).wear hi σ τ
      tail := s.blown.euler
      cage := fun σ p hp => (s.safe σ p hp).here
      overlap := SkiffLaw.overlap s.lab s.dock s.blown s.spans
      cheap := s.lab.total_cheap
      pinned := s.pinned
      bill := by
        have eq : SupplementaryPaths.charge workspace (Cleared.tail 0) (SupplementaryPaths.light₁ 0) =
            Repinning.emit (RP.fade (x.Y 0) (velocity x.Y 0)) :=
          Repinning.emit_congr (fun _ ht y _ => congrFun (Concierge.fade _ ht).symm y)
        rw [eq]
        exact s.redeems }

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
