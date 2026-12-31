module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.ResponseEstimateAndGraphVariation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Linger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter

/-!
# Targets for the clearance solve

Plain (false): start at zero displacement, uncut launch.
Full (true): multiply launch by rhythm, replay the short solver,
use its exit for displacement entry. Include its earnings too.
Use Biot–Savart plus incidence for stage velocity and respond
in displacement coordinates.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open BufferedCylinder (Day Hall Signal)
open Repinning

section

/-!
## Ambient terms for clearance

On the album (incumbent ledger) and on a solver stage.
Including decay in depth for increments, from the pinning
in the pack.
-/

wvariable Booking Return.Baseline Base

abbrev sample (Y : Film) (b : TwoRegionControl.Wind) : Film :=
  fun σ p => b p.1 (Y σ p)

/-- Prices in stage coordinates. Includes disc dependence of the
sampled ambient field on the stage increment parameter. -/
class Breeze : Prop where
  album : albumLeaf.Fresh (sample old incumbent.x.ambient)
  fresh {l x} : Playing l x → l.folio.Fresh (sample x.G (total x).ambient)
  grad {l x} : Playing l x → ∀ h σ,
    MovingDomain.LineExtensionBound (l.day h)
      (MovingDomain.jacY (x.G σ) (sample x.G (total x).ambient σ)) (rate 491)
  cheap {l x} : Playing l x → ∀ h σ,
    MovingDomain.LineExtensionBound (l.day h)
      (sample x.G x.pack.incident σ) (rate 492 / depthProfile h.t)
  disc {l x e} : Row l x e → ∀ σ, ∀ p ∈ lodge.S,
    Disc (fun z => sample (path x e z).G (total (path x e z)).ambient σ p)

end

/-! ## Plain and rhythmic launches

With the pulse motif constructed in `Linger`, we can really
launch the short solver on every small pose. Multiply the plain launch
by the rhythmic cutoff. Since curl commutes with this modulation of
axial forms, the spin has the right support; and on the solve radius
it's close to the rhythmically produced incumbent spin.
-/

section

wvariable Booking YardLaws ReferenceMotion.Plate.OnScreen

/-- Exchange at par. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Note.coin {m}
    {A} (h : Note m A) : Coin RP.banner m A := by
  have e := Booking.width le_rfl
  have g := e.book.rules h.2.1
  have ha := (norm_nonneg _).trans (h.1 0 0)
  have inset : MovingDomain.Inset (yard 8) (yard 6.28) := YardLaws.margin (by norm_num) (by norm_num)
  have op := isOpen_univ.sdiff (YardLaws.isClopen 6.28).isClosed
  refine ⟨?_, ?_, fun σ => (h.core σ).trans (inset.sub.trans PortEnvironment.Shelf.yard8), ?_, h.2.1⟩
  · exact fun σ => inset.reg e.width.region (g.reg σ) (h.2.2 σ)
  · have full := g.improve ha (fun _ _ _ => h.1 ..)
    intro σ x
    by_cases hx : x ∈ yard 6.28
    · refine (full.jet σ x (inset.sub hx)).mono_set ?_
      exact fun v hv => ⟨(norm_asymptoticVector3 v).trans_le (max_le hv.1 hv.2), hv.2⟩
    · have vanish := (h.2.2 σ).eventually_zero op trivial hx
      exact ((JetBound.const 0).congr vanish).mono (by simpa)
  · intro σ
    have i : MovingDomain.Inside univ (yard 6.28) (vertical (m σ)) :=
      (h.2.2 σ).of_imp fun _ _ z => by rw [vertical, z, zero_smul]
    refine (i.of_local op fun x _ hz => ?_).support
    exact (ccurl_congr hz).trans (ccurl_const _ 0 x)

end

wvariable BufferedCylinder.Day LaunchLabels.Address Playbill.FinalID CoupledStages.StageGeometry
variable [Act] [Motif]

def cut (p : Mint) : Bool → Mint
  | false => p
  | true => fun σ y => rhythm y * p σ y

def spin (p : Mint) (σ : Pitch) : AsymptoticVector3 → AsymptoticVector3 := ccurl univ (vertical (p σ))

namespace Pose

variable (x : Pose)

def μ := cut (incumbent.mint + x.π)

def δ := cut x.π

theorem along (e : Pose) (z : 𝓡) (i) :
    (path x e z).μ i = x.μ i + z • e.δ i := by
  cases i
  · exact (add_assoc ..).symm
  · funext σ y
    change rhythm y * (incumbent.mint σ y + (x.π σ y + z * e.π σ y)) =
      rhythm y * (incumbent.mint σ y + x.π σ y) + z * (rhythm y * e.π σ y)
    rw [← add_assoc, mul_add, mul_left_comm (rhythm y) z]

end Pose

section
open PressureFeedback

-- Bundle of hypotheses for launch estimates.
wvariable Booking
variable [HarmonicTransfer.FarApart]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

omit [LaunchLabels.Address] [Act] [Motif] [FarApart] in
/-- A time-independent field, through a day. -/
lemma stationary {l : Stock} (h : Hour) {f : Field PolarPhase.KP E}
    (good : Good RP.banner lodge.W l.Z f) (σ) {A} (nn : 0 ≤ A)
    (b : ∀ y ∈ lodge.W, ‖f σ y‖ ≤ A) :
    MovingDomain.LineExtensionBound (l.day h) (fun p : ST => f σ p.2) A :=
  l.folio.improve (l.book.still fun _ _ => good) σ nn fun _ hp _ _ =>
    (LineExtensionBound.const _ _).mono (b _ hp.1.2)
end

wvariable Accepted GridOK Motif ReferenceMotion.Plate.OnScreen YardLaws

variable {l : Stock} {x : Pose} {p q : Mint} {A B : ℝ}

omit [Day] [LaunchLabels.Address] [Playbill.FinalID] [CoupledStages.StageGeometry] [Act]
  [Motif] [Hall] [Booking] [FarApart] [Signal] [Base] [Return.Baseline] [Accepted]
  [Encore] [GridOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma spin_add (hp : Coin RP.banner p A) (hq : Coin RP.banner q B) (σ y) :
    spin (p + q) σ y = spin p σ y + spin q σ y := by
  have h := (hp.reg σ).regAt (x := y) univ_mem
  have k := (hq.reg σ).regAt (x := y) univ_mem
  rw [spin, show vertical ((p + q) σ) = _ from funext fun y => add_smul (p σ y) (q σ y) _]
  exact (h.smul (.const _)).ccurl_add (k.smul (.const _))

omit [Day] [LaunchLabels.Address] [Playbill.FinalID] [CoupledStages.StageGeometry] [Act]
  [Motif] [Hall] [Booking] [FarApart] [Signal] [Base] [Return.Baseline] [Accepted]
  [Encore] [GridOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma coin_sum (hp : Coin RP.banner p A) (hq : Coin RP.banner q B)
    (a : A ≤ waxCash) (b : B ≤ waxCash) : Coin RP.banner (p + q) waxCash where
  reg σ := (hp.reg σ).add (hq.reg σ)
  jet σ y := ((hp.jet ..).add (hq.jet ..)).mono (max_le a b)
  good := hp.good.add hq.good
  inside σ := (Function.support_add ..).trans (union_subset (hp.inside σ) (hq.inside σ))
  curl σ := by
    change Function.support (spin _ σ) ⊆ _
    rw [funext (spin_add hp hq σ)]
    exact (Function.support_add ..).trans (union_subset (hp.curl σ) (hq.curl σ))

omit [SeparatedParameters.Params] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [Hall] [Material.Farm] [RP.BannerID] [Booking] [FarApart] [ReferenceMotion.Plate]
  [Signal] [Base] [Return.Baseline] [Accepted] [Encore] [GridOK]
  [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma curl_rhythm {f : AsymptoticVector3 → 𝓡} {y} (k : RegularAt f y) :
    ccurl univ (vertical (fun z => rhythm z * f z)) y =
      rhythm y • ccurl univ (vertical f) y := by
  have h := rhythm_regular.regAt (x := y) univ_mem
  rw [ccurl_vertical (h.mul k), ccurl_vertical k,
    h.cdr.dirDerivWithin_mul k.cdr, h.cdr.dirDerivWithin_mul k.cdr,
      rhythm_h _ 1 (by decide), rhythm_h _ 0 (by decide)]
  simp

omit [SeparatedParameters.Params] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [Hall] [Material.Farm] [RP.BannerID] [Booking] [FarApart] [ReferenceMotion.Plate]
  [Signal] [Base] [Return.Baseline] [Accepted] [Encore] [GridOK]
  [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma spin_cut {σ} (hp : Regular (p σ)) (y) :
    spin (cut p true) σ y = rhythm y • spin p σ y :=
  have e := curl_rhythm (hp.regAt (x := y) univ_mem)
  e

omit [Signal] [Base] [Return.Baseline] [Accepted]
  [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
/-- From a plain launch at allowed price, make a rhythmic launch for the short solver. -/
lemma wick (hp : Coin RP.banner p waxCash) :
    LaunchBounds RP.banner (cut p true) where
  «seal» σ := {
    reg := rhythm_regular.mul (hp.reg _)
    jet y := ((rhythm_jet (fun _ hv => hv.2) y).mul
      ((hp.jet ..).mono_set (fun _ hv => ⟨hv.1, hv.2.trans (by tfast)⟩))).mono (by simp)
    inside := fun _ h =>
      let n := mul_ne_zero_iff.mp h
      ⟨hp.inside σ n.2, Motif.inside n.1⟩
    curl := fun y h => by
      change spin _ _ _ ≠ 0 at h
      rw [spin_cut (hp.reg σ)] at h
      obtain ⟨a, b⟩ := smul_ne_zero_iff.mp h
      exact ⟨hp.curl σ b, Motif.inside a⟩
  }
  good := by
    have r := (Booking.width (Z := waxZ) (by tfast)).book.base
      (rhythm_regular.mono (subset_univ _)) (fun y _ => rhythm_jet (fun _ hv => hv.2) y)
    rw [cut]
    spool [r, hp.good.mono subset_rfl (by positivity) (show waxX ≤ waxZ by tfast)]

omit [Day] [LaunchLabels.Address] [Playbill.FinalID] [CoupledStages.StageGeometry] [Act]
  [Motif] [Hall] [Booking] [FarApart] [Signal] [Base] [Return.Baseline] [Accepted]
  [Encore] [GridOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma coin_deriv (hp : Coin RP.banner p A) (σ y i) :
    ‖dirDerivWithin univ (asymptoticUnitVec i) (p σ) y‖ ≤ A * waxX := by
  refine ((hp.jet σ y).dirDerivWithin_of_ball_subset (r := waxX⁻¹)
    (by positivity) ?_ (asymptoticUnitVec i)).norm.trans ?_
  · intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right] at hv
    exact ⟨(norm_hor_le v).trans hv, (norm_le_pi_norm v 2).trans hv⟩
  · simp [asymptoticUnitVec, Pi.norm_single]

omit [Encore] [GridOK] in
/-- At solve precision the actual spin matches the incumbent times the rhythmic cutoff. -/
lemma fidelity (hx : Holds l x radius) (σ y) :
    ‖spin (x.μ true) σ y - rhythm y • spin incumbent.mint σ y‖ ≤ Wake.fee := by
  have q := hx.π.coin
  have r : Regular ((incumbent.mint + x.π) σ) := (Accepted.coin.reg σ).add (q.reg σ)
  rw [Pose.μ, spin_cut r, spin_add Accepted.coin q, smul_add, add_sub_cancel_left, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_rhythm _)).trans ?_
  rw [spin, ccurl_vertical ((q.reg σ).regAt univ_mem), norm_asymptoticVector3, norm_asymptoticVector2]
  simp
  exact ⟨(coin_deriv q σ y 1).trans (by tfast), (coin_deriv q σ y 0).trans (by tfast)⟩

namespace Playing

variable (hx : Playing l x)
include hx

omit [Signal] [Base] [Accepted] [Encore] [GridOK] in
lemma extra : Coin RP.banner (x.δ false) waxCash :=
  let h := hx.π.coin
  { h with jet := fun σ y => (h.jet σ y).mono (by tfast) }

omit [Encore] [GridOK] in
lemma coin : Coin RP.banner (x.μ false) waxCash :=
  coin_sum Accepted.coin hx.extra (by tfast) le_rfl

lemma wax : LaunchBounds RP.banner (x.μ true) := wick hx.coin

lemma μ_good (i) : Good RP.banner lodge.W l.Z (x.μ i) := by
  cases i
  · exact hx.coin.good.mono subset_rfl (by positivity) (by trop)
  · exact hx.wax.good.mono subset_rfl (by positivity) (by trop)

lemma μ_fresh (i) : l.folio.Fresh (fun σ p => x.μ i σ p.2) :=
  l.book.still fun _ _ => hx.μ_good i

lemma μ_day (i h σ) : MovingDomain.LineExtensionBound (l.day h) (fun p : ST => x.μ i σ p.2) waxCash :=
  stationary h (hx.μ_good i) σ (by positivity) fun y _ => by
    cases i
    · exact (hx.coin.jet ..).norm
    · exact ((hx.wax.seal σ).jet y).norm

lemma μ_vertical (h σ) : MovingDomain.LineExtensionBound (l.day h)
    (dirDerivWithin univ (0, asymptoticUnitVec 2) (fun p : ST => x.μ false σ p.2)) (rate 491) := by
  have dir :=
    ((Booking.width ((by trop) : waxX ≤ l.Z)).book.rules (hx.μ_good false)).cd (asymptoticUnitVec 2)
  refine (stationary h dir σ (by positivity)
    (fun y _ => (coin_deriv hx.coin σ y 2).trans (by tfast))).congr fun _ _ => ?_
  exact (MovingDomain.dirDerivWithin_freeze
    (((hx.coin.reg σ).regAt univ_mem).comp RegularAt.id.snd) _).symm

omit [Signal] [Base] [Accepted] in
lemma sealed (σ) : Seal (x.δ true σ) := (wick hx.extra).seal σ

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [FarApart]
  [ReferenceMotion.Plate] [Signal] [Base] [Accepted] [Encore] [GridOK]
  [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma spark (σ) : Function.support (x.δ true σ) ⊆ sparkCore := fun _ hy =>
  let n := mul_ne_zero_iff.mp hy
  ⟨hx.π.core σ n.2, Motif.inside n.1⟩

end Playing

omit [ReferenceMotion.Plate] [Signal] [Base] [Return.Baseline] [Accepted]
  [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma linger_price (l : Stock) (h) :
    MovingDomain.LineExtensionBound (l.day h) (fun p : ST => linger p.2) (rate 800)⁻¹ := by
  have g := (Booking.width (Z := waxZ) (by tfast)).book.base
    (linger_regular.mono (subset_univ _)) (fun y _ => linger_jet y)
  exact stationary h (g.mono subset_rfl (by positivity) (by trop)) 0
    (by positivity) fun y _ => (linger_jet y).norm

end

/-! ## Velocity and drift -/

wvariable Booking Accepted

/-- Density for the material curl push. -/
def spring (x : Pose) (i : Bool) (σ : Pitch) : Vec :=
  fun p => jac x.Y σ p *ᵥ spin (x.μ i) σ p.2

def breezeSelf (x : Pose) (i : Bool) (σ) :=
  beam .bs lodge.S (x.Y σ) (spring x i σ)

/-- Velocity at stage locations. -/
def aero (x : Pose) (i : Bool) : Film :=
  fun σ p => breezeSelf x i σ p.1 (x.G σ p) + (total x).ambient p.1 (x.G σ p)

/-- Echo bill. -/
def echo (x : Pose) (i : Bool) : Bill :=
  emit (expose .bs lodge.S (x.Y 0) (spring x i 0) Signal.shutter)

/-- Velocity offset from the incumbent (input to drift response). -/
def mood (x : Pose) (i : Bool) : Film := aero x i - x.oval

/-- Discrepancy read on stage. -/
def discrepancy (x : Pose) (i : Bool) : Film :=
  fun σ => aero x i σ - velocity x.Y σ ∘ x.M σ

/-- The flow equation. -/
def Agreement (x : Pose) (i : Bool) : Prop :=
  ∀ σ, EqOn (aero x i σ) (velocity x.Y σ ∘ x.M σ) lodge.S

/-- Entrance volume constraint. -/
def Start (x : Pose) : Prop :=
  ∀ σ y, y ∈ lodge.W → jacdet x.Y σ (start, y) = 1

/-- Euler motion through the new suffix. -/
structure Blown (x : Pose) : Prop where
  euler (σ) : MovingDomain.Euler lodge.S (J ×ˢ sparkCore) (x.Y σ)
    (SupplementaryPaths.recv (total x).ambient (x.Y σ)) 0
  launch (σ) : MovingDomain.Launch lodge.W (MovingDomain.freeze (x.Y σ) start)
    (MovingDomain.freeze (velocity x.Y σ) start) (vertical (x.μ true σ))

/-- Variation momentum. -/
def blownRub (x e : Pose) (i : Bool) : Film :=
  fun σ => rub (x.Y σ) (x.η e σ) (vertical (e.δ i σ))

def returnBill (Y n : Vec) : Bill :=
  emit (expose .leray lodge.S Y n Signal.shutter)

structure AeroPrices (l : Stock) (x : Pose) : Prop where
  plain : SignalCost l x (mood x false) signal
  change : SignalCost l x (mood x true - mood x false) gainSignal
  echoCost : Cash RP.D (echo x false) normal
  echoGain : Cash RP.D (echo x true - echo x false) gain

structure AeroPlot (x e : Pose) (i : Bool) : Prop where
  velocity (σ) : ∀ p ∈ lodge.S, Disc (fun z => aero (path x e z) i σ p)
  bill : Bill.Plot (fun z => echo (path x e z) i)

structure Variation (x e : Pose) (i : Bool) : Prop where
  deriv (σ) : ∀ p ∈ lodge.S, HasDerivAt (fun z => discrepancy (path x e z) i σ p)
    ((light lodge.S (x.Y σ) (blownRub x e i σ) + greedy (x.Y σ) e.pack -
      stir (x.Y σ) (x.η e σ)) (x.M σ p)) 0
  bill : AnalyticBall.HasSlope (fun z => echo (path x e z) i)
    (returnBill (x.Y 0) (blownRub x e i 0))

/-- Also handles momenta supported somewhat less compactly. -/
abbrev theaterRoom : Room := ⟨J, yard 8, yard 7.2⟩

/-- Lighting on material labels preserves freshness and day prices. -/
def Curtains (l : Stock) (x : Pose) : Prop :=
  ∀ {n : Film}, l.folio.Fresh n → (∀ σ, MovingDomain.Inside lodge.S theaterRoom.K (n σ)) →
    l.folio.Fresh (lodge.lamp x.Y n) ∧
    ∀ (k : Hour) (σ : Pitch) (A : ℝ), MovingDomain.LineExtensionBound (l.day k) (n σ) A →
      MovingDomain.LineExtensionBound (l.day k) (lodge.lamp x.Y n σ) A

class AeroLaw : Prop where
  prices {l x} : Playing l x → AeroPrices l x
  plot {l x e} : Row l x e → ∀ i, AeroPlot x e i
  zero : Agreement initialPose false
  initial : echo initialPose false = emit (RP.fade (old 0) (velocity old 0))
  blow {l x} : Playing l x → Agreement x true → Start x →
    Blown x ∧ echo x true = emit (RP.fade (x.Y 0) (velocity x.Y 0))
  variation {l x e i} : Row l x e →
    Agreement x i → Start x → Variation x e i
  curtains {l x} : Playing l x → Curtains l x

/-! ## Entry -/

/-- The short solver's reply on full launches. -/
class Skiff where
  send : Pose → Sloop.Reply PolarPhase.KP

wvariable Sloop.EarlySolver Skiff

def trip (x : Pose) (σ : Pitch) : Pass where
  π := x.μ true σ
  row i := (Skiff.send x).Y i σ

/-- Target at entry. -/
def exit (x : Pose) : Film :=
  fun σ p => (Skiff.send x).w σ (x.material σ p)

/-- Entry agreement. -/
def Docked (x : Pose) : Prop :=
  ∀ σ, EqOn (exit x σ) (x.k σ) lodge.S

/-- Tangent agreement for entry. -/
def Oar (x e : Pose) : Prop :=
  ∀ σ, ∀ p ∈ lodge.S,
    HasDerivAt (fun z => exit (path x e z) σ p) (e.k σ p) 0

class SkiffLaw : Prop where
  served {l x} : Playing l x → Sloop.Served RP.banner (x.μ true) (Skiff.send x)
  plot {l x e} : Row l x e →
    ∀ σ, Pass.Plot (fun z => trip (path x e z) σ)
  exitPlot {l x e} : Row l x e →
    ∀ σ, ∀ p ∈ lodge.S, Disc (fun z => exit (path x e z) σ p)
  price {l x} : Playing l x → Wage l (exit x) gain
  wet {l x} : Playing l x → Docked x → Wet x
  volume {l x} : Playing l x → Docked x → Start x
  overlap {l x} : Playing l x → Docked x → Blown x →
    Spans (total x) → ∀ σ, EqOn ((trip x σ).row t2.m) (x.Y σ)
      ((rear ∩ Sloop.piece t2.m) ×ˢ workspace)
  tangent {l x e} : Row l x e →
    Docked x → Oar x e → ∀ σ, ∀ y ∈ front,
      x.η e σ (start, y) =
        deriv (fun z => (trip (path x e z) σ).fast nodeV (start, y)) 0

def plain : Bid where
  drift x := x.drift (mood x false)
  entry _ := 0
  earn x := echo x false

def full : Bid where
  drift x := x.drift (mood x true)
  entry := exit
  earn x := (trip x 0).earned + echo x true

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
