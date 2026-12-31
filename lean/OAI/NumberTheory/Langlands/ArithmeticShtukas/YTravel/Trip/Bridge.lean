module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Confirmation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Value
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Ember
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise

/-!
# Crossing

If the torch reads off the small salary with the indicated phase,
it also reads off the big payroll exercise with that phase!
Here we incur no loss or scaling.

Need clearance at both small and big faces of the joint appointment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Windrose Aero Supply Emission
open ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] {W : Hanger g}
  [VelocityKit.{0}] [Reamp.{0}]

namespace Trip
open XP Solo Oriel Moray Wall Filigree
open Exchange.Glacier
open Pair PIT

variable (r : Trip W)

abbrev Trial := W.Rgov.Exercise r.v r.n
  (r.big.palette mainU) (r.lot.palette mainU)

variable {Ξ : Galaxy g W.T.K} {o : Payroll (depot W) W.Rgov Ξ}
    {k : ℕ} {u : Multiplier}
    {g₀ : W.Rgov.Pad mainU}

abbrev pay (o : Payroll (depot W) W.Rgov Ξ) (u : Multiplier) (i) :=
  o.pay r.v u (r.small.palette mainU) i r.p.d r.p.good

abbrev claim (o : Payroll (depot W) W.Rgov Ξ) (u : Multiplier) (i j) :=
  o.wide r.v u (r.big.palette mainU) (r.lot.palette mainU) i j r.p.d r.p.good

abbrev root (i : W.Rgov.Pad mainU) :=
  (Illum.Objective.bare (W.Rgov.years _) mainU r.b i.data .direct).root

variable [g.ValidBig]
    {D : Daylight g.setup} {R : Reservoir} {c : Census}
    {v : g.setup.FanMap} {t : W.rseat.Opals} {i j : W.Rgov.Pad mainU}
    {K : Set g.clock.Color} {a : ℚ}

variable [Theme.GrowLaw] [Dust.ChartKit]
    [WhAPI] [BureauAPI] [TileAPI] [RootAPI]
    [W.toPalace.Installed] [Desk W.toPalace] [Gusts W.toPalace]

lemma bridge {g₁ : Rise r.finish.l Unit} {M : Pantry g₁}
    (s : Forecast W)
    (wind : W.Rgov.Crosswind (depot W) (W.bg.fuel g.setup) r.v)
    (fair : o.Fair)
    (small : r.Salaried g₀) (big : r.Trial i j)
    (port : Port W.toPalace D R c)
    (sx : r.finish.Punch D R M K r.a r.n v t)
    (bx : r.finish.Punch D R M K r.b r.n v t)
    (ha : a ∈ Set.Ioo 0 (M.rate D K))
    {z} {e : ℂ}
    (quote₀ : ∀ y : ℚ, 0 < y →
      glint (R := W.Rgov) .direct (W.rseat.lights t _) r.a g₀ y
        (r.pay o u g₀ z) = (y:ℂ)^k * e) :
    Loyal (W.rseat.lights t _) mainU r.b a i.data .direct
      (r.root i) k (r.claim o u i j z) e := by
  have vi := r.finish_viable s
  have st := sx.stairs (port _) vi.toFits r.finish.pol ha
  have bt := bx.stairs (port _) vi.toFits r.finish.pol ha
  have deck := Pulp.rankDeck (P := r.finish) (U := mainU) (i := i) (β := ⊤) big.apt r.big_ne
  exact value wind True.intro fair (s.drive.plain small) big r.small_le
    (burning vi st r.small_ne) (burning vi bt r.big_ne)
    (ember vi bt deck) quote₀

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
