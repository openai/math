module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TripLaw

/-!
# Riding at pose identity

* Aligned air suffices to activate the shared gate.
* A sup estimate for comparing arrivals, priced in terms of the sup change
  in ambient velocity **on booked boxes**.
* Estimate for the tangent, through the full packet price.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel
open scoped FastCol

variable [Scale] [p : Params] [Width]

/-- Composition of the air as at invisibility. -/
def pour (l : Leg) (g : FrameRegistration.Bundle.X) (F : Fax.X) : (Air l).X :=
  match l with
  | .arrive => (g.2.1.2, 0)
  | .toMain | .sail => (g.2.2.1, 0)
  | .issue => ((g.2.2.2, F), 0)

abbrev quiet (l : Leg) (H J : FrameRegistration.Fields) (F : Fax.X) : (Air l).X :=
  pour l (FrameRegistration.rest H J) F

def mark : Leg → Fax.X → Hyper ℝ → AsymptoticVector3 → AsymptoticVector3
  | .issue => fun F t => SolX.evalLift (SmTime.trace F t)
  | _ => fun _ _ => 0

/-- Exterior velocity at pose identity and zero water. -/
def wind (l : Leg) (H : FrameRegistration.Fields) (F : Fax.X)
    (t : Hyper ℝ) (x : AsymptoticVector3) : AsymptoticVector3 :=
  FrameRegistration.evalWide (H t) x + mark l F t x

def Clear (l : Leg) (F : Fax.X) : Prop := l = .issue → AmbientField.Blend F

abbrev breezeCap : ℝ := Budget.fee 929.3
abbrev alignedFee : ℝ := Real.exp (-0.95 * Expo.visc)
abbrev renewalFee : ℝ := Real.exp (0.74 * Expo.visc)
abbrev q : ℝ := Real.exp (Expo.visc * p.S 981)
abbrev sharpFee : ℝ := Real.exp Expo.visc * q ^ 10000

variable {l : Leg}

/-- Sup statements on enlarged booking boxes, using only the log of poses
and velocities before affine approximation. -/
def Atlas.every (a : Atlas l) (P : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3 → Prop) : Prop :=
  ∀ h, l.opens h → ∀ t ∈ l.active, ∀ s ∈ abroad h,
    P t ((a.entry h).pos t s) ((a.entry h).vel t s)

def ClearDay (a : Atlas l) (F : Fax.X) : Prop :=
  Clear l F ∧ a.every fun t x _ => ‖mark l F t x‖ ≤ q

/-- A sharp-probe charge. The gate and the packet cap are checked separately. -/
def Sunny (a : Atlas l) (x : Dot (Air l).X) : Prop :=
  ∃ H J F w dF, x.val = quiet l H J F ∧ x.vel = pour l w dF ∧
    ‖H‖ ≤ q ∧ ‖w‖ ≤ q ∧ ClearDay a F ∧ ClearDay a dF

def SharpSale {X Y : VS} (a : Atlas l) (f : Air l ×ₚ X ⇝ Y) : Prop :=
  ∀ ⦃x y⦄, f.At x y → Sunny a x.l → ‖y.vel‖ ≤ max sharpFee ‖x.r.vel‖

structure Tariff (a : Atlas l) (m : Method l) : Prop where
  activate {H J F} (h : ‖(quiet l H J F).1‖ ≤ breezeCap) (hf : Clear l F)
      (ha : a.every fun t x v => ‖wind l H F t x - v‖ ≤ alignedFee) :
    m.gate (quiet l H J F)
  renew {H J F H' J' F'} (g : m.gate (quiet l H J F)) (g' : m.gate (quiet l H' J' F'))
      (hf : Clear l F) (hf' : Clear l F')
      {ε : ℝ} (he : 0 ≤ ε)
      (hd : a.every fun t x _ => ‖wind l H F t x - wind l H' F' t x‖ ≤ ε)
      {k} {w w'} (hw : ‖w‖ ≤ cap) :
    ‖Pkt.viewAll 0 ((m.ride k).out (quiet l H J F, w) - (m.ride k).out (quiet l H' J' F', w'))‖ ≤
      max (renewalFee * ε) ‖Pkt.viewAll 0 (w - w')‖
  sharp (k) : SharpSale a (m.ride k)

class ExpressTariff [Express] [PacketTravel.Direct] : Prop where
  thru : Tariff .early Express.thru

class FleetTariff [Fleet] [PacketTravel.Direct] [Reservation] : Prop where
  a : Tariff (.late _) Fleet.a
  s : Tariff (.late _) Fleet.s
  i : Tariff (.late _) Fleet.i

lemma tariff [PacketTravel.Direct] [Reservation] [Express] [Fleet] [ExpressTariff] [FleetTariff] (l) :
    Tariff (.late l) (method l) := by
  cases l
  · exact FleetTariff.a
  · exact ExpressTariff.thru
  · exact FleetTariff.s
  · exact FleetTariff.i

variable {a : Atlas l} {m : Method l}

lemma SharpSale.both {B C D E : VS} {f : Air l ×ₚ B ⇝ D} {g : Air l ×ₚ C ⇝ E}
    (hf : SharpSale a f) (hg : SharpSale a g) : SharpSale a (both f g) := by
  intro x y h s
  obtain ⟨p, q⟩ := (both_at _ _ _ _).mp h
  exact max_le ((hf p s).trans (max_le_max le_rfl (le_max_left _ _)))
    ((hg q s).trans (max_le_max le_rfl (le_max_right _ _)))

lemma Tariff.side (h : Tariff a m) : SharpSale a m.side :=
  ((h.sharp _).both ((h.sharp _).both (h.sharp _))).both
    ((h.sharp _).both (h.sharp _))

lemma Tariff.sideQ (h : Tariff a m) : SharpSale a m.sideQ :=
  h.side.both (h.sharp _)

lemma Tariff.direct (h : Tariff a m) : SharpSale a m.direct :=
  ((h.sharp _).both (h.sharp _)).both ((h.sharp _).both (h.sharp _))

variable [PacketTravel.Direct]

lemma sharpM [Express] [ExpressTariff] : SharpSale .early shipM :=
  ExpressTariff.thru.direct

variable [Reservation] [Fleet] [FleetTariff]

lemma sharp0 : SharpSale (.late _) ship0 := FleetTariff.a.side
lemma sharp1 : SharpSale (.late _) ship1 := FleetTariff.s.sideQ
lemma sharp2 : SharpSale (.late _) ship2 := FleetTariff.i.sideQ

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
