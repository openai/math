module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Promo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Viability of absolute stationary appointments

Static plan colors are eligible at every frame. The same appointment
works for Promo passage on every branch; width won't change its cable.

The three street credentials used here are available from Sunny
(via `rOvation.promo`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]

namespace Booked

variable (W : Hanger g)
variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (sd : g.setup.Strong d.p)
variable (p : AbsPlan g W.T.K) (v : Visit g W.T.K) (B : Face)
  (X : Col → g.clock.Color)
  {y : ℕ → g.setup.QuakeShape} (t : Terrain (W.scope d hd) y)
variable {W d hd p v B X t}
variable (h : W.Booked d hd p v B X t)
include h

lemma eligible {I : Type} (U : UFrame I) :
    (County.absolute p).Eligible U ⟨B, fun _ => X⟩ where
  nonempty := h.nonempty
  all a ha := AbsPlan.Color.const (h.fits a ha)
  ok := h.ok

lemma arrives {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) :
    (County.Port.absolute v h.mem).Arrives d b ⟨B, fun _ => X⟩ (fun _ => t) where
  eligible := h.eligible U
  donor := h.donor
  matches_ae := .of_forall fun _ => h.bank

lemma fit (θ : (W.scope d hd).theta = g.frob d.F) :
    Terrain.Fits B t :=
  ((h.arrives (.id Rush.frame)).fitting θ).fits.exists.choose_spec

lemma relative (a : Col) :
    t.sched.relative a = g.clock.shift (-v.l.lag d.p) (X a) := by
  change g.clock.shift (-0) (t.colors a) = _
  rw [neg_zero, ClockData.shift_zero]
  exact congrArg (fun z : Sigma (Terrain (W.scope d hd)) => z.2.colors a) h.bank

variable [VelocityKit.{0}] [Reamp.{0}]
local notation "P" => W.absolutely d hd sd p v B X t

lemma displacement (a : Col) :
    t.sched.relative a - (P).sched.relative a = g.clock.shift (P).offset 0 := by
  rw [h.relative]
  change _ - g.clock.shift (-p.vista.r) (X a) = g.clock.shift (p.vista.r - v.l.lag d.p) 0
  funext i
  simp only [ClockData.shift_apply, Pi.sub_apply, sub_eq_add_neg, ClockData.extend_add,
    ClockData.extend_neg, Pi.zero_apply, Pi.neg_apply, Pi.add_apply]
  abel

lemma viable (θ : (W.scope d hd).theta = g.frob d.F)
    (up : RUp W.Rgov (W.bg.fuel g.setup))
    (promo : ∃ a, (W.Q d hd).RPromo d (W.rHitch d hd) a) : (P).Viable where
  nonempty := h.nonempty
  fits := h.fit θ
  price := up.exact p.acre B X
  displacement a _ := h.displacement sd a
  can {_ U} := (up.dawn (h.eligible U)).can
  passage b := promo.choose_spec.passage (h.arrives b)

end Booked
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
