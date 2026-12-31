module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Trip.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Meter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Alight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Recovery
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.Cab
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Original
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# The payable short wage

At the departure appointment, show any horizontal paycheck at the pole
is a scaled XP salary on the proper turnover class. We do not reissue
the Estate's receipt tariff; instead we read off the stamp of a more
specific printed payroll that also meets this Estate's receipt requirement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Aero Supply Emission Pair
open ArithmeticIntersections Arith Couture
open scoped Flume Shuttles MotionKit

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

lemma forecast (s : W.street.Sunny) : Forecast W :=
  ⟨s.drive,s.theta,fun d hd => (s.rOvation d hd).promo⟩

variable
  [HaveLocale] [Flume] [Shuttles] [∀ R : Wall.Roster, Wall.WTProgram R]

def Glazed (W : Hanger g) (c : Census) : Prop :=
  ∀ (p : Townhall W.toAgora c) B (e : Spiral g W.P W.T B),
    ∃ y : (e.estate W p).Print, y.Firm ∧ (e.estate W p).Refunds y ∧ ∀ d hd,
      Alidade.Exact y (W.street.r d hd) hd (Alidade.Returns (e.run d hd))
        (fun v => (p.sash d hd).honor v .direct (p.slot d hd))

namespace Trip
variable [g.ValidBig] {c : Census}
  (r : Trip W) (p : Townhall W.toAgora c)
  {B : Basic F g.n g.b} (e : Spiral g W.P W.T B)

abbrev ticket (z : (r.p.orbit e.galaxy).V) :=
  g.turnClass r.start.l (e.run r.p.d r.p.good) z

abbrev gross (u : Multiplier) (i : W.Rgov.Pad mainU) (α : g.HolderClass r.start.l) :=
  r.start.salary (p.warranty r.p.d r.p.good).polished
    ((p.sash r.p.d r.p.good).honor α .direct (p.slot r.p.d r.p.good))
    r.a (Draw.after mainU) (Draw.width (fun _ => u)) i

variable {r p e} {o : (e.estate W p).Payroll}

lemma rate [MotionKit] (s : W.street.Sunny) (glass : Glazed W c)
    (near : (e.estate W p).NearAccounts o)
    (full : r.p.Full e.galaxy r.v)
    {i} (salary : r.Salaried i) (u z) :
    r.pay o u i z = (√r.finish.vol)⁻¹ • (r.gross p u i (r.ticket e z)) := by
  obtain ⟨y,f,recent,price⟩ := glass p B e
  obtain ⟨o',recent',cost⟩ := (e.estate W p).start s f recent
  have equal := recover s.drive near.fair recent'.fair
    (near.cash r.p.d r.p.good) (recent'.cash r.p.d r.p.good)
    full (s.drive.plain salary) u
  have mem : Visit.high r.p.d 0 ∈ r.cut.visits :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have A := r.spring.showsZero
  exact (congrArg (· z) equal).trans <| (cost salary mem A.safe u r.p.good z).trans <|
    (price r.p.d r.p.good A salary u Spring.fold r.spring.range
      (Paygrade.clew_zero _ z (r.ticket e z) ⟨g.sash_word r.start.l,rfl⟩)).trans <|
      congrArg (· • r.gross p u i (r.ticket e z)) (by
        rw [Vista.factor, Lists.highLag_zero, sub_zero, Config.amp,r.finish_vol]; rfl)

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
