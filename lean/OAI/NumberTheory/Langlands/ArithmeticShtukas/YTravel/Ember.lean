module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Burning.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds

/-!
A Brilliance certificate at a single appointment kindles every covering
deck, as required for reading the root gap through arbitrary walks.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Solo XP Dust
open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {P : Pulp W} {g : Face}
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [W.Installed] [Desk W] [Gusts W]
  {I : Type} {U : UFrame I}
  {o : P.seat.Opals} {a : ℚ} {r : Pulp.Fare}

lemma ember (h : P.Viable) (s : P.Stairs P.pol g o a r)
    {d : Deck U} {m} (hdeck : P.RankDeck g d m) :
    (P.seat.lights o I).Backed U g a m (P.seat.dials I) (fun _ => S.clock.totalDim) :=
  ⟨_, P.seat.funds _ (hdeck.age h.duty.toAwake)
    ((s.loft h.duty).brilliance hdeck).lit⟩

lemma burning [ChartKit] (h : P.Viable) (s : P.Stairs P.pol g o a r) (ne : g.Nonempty) :
    Burning U (P.seat.dials I) (fun _ => S.clock.totalDim) (P.patch I) (P.seat.lights o I) g P.face where
  aligned _ _ i := P.seat.aligns _ h.duty.ready i
  kindled hu hc ho := ⟨_, ember h s ⟨⟨ne,hu,hc⟩,ho⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
