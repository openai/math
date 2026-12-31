module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Inspired
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Engaged
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aria
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Gust

/-! # Wind and solo, by the gust and aria theorems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Serre.Available.{0}] [Brew] [Blend]
variable [TowerCompletionAPI]

namespace Olympus
variable (W : Olympus g) [W.B.Valid] [W.T.Valid] [W.Engaged]

theorem wind_gust (d h) : W.Wind d h := by
  have c := W.T.complete
  have := c.complete
  have e := W.engagement d h
  obtain ⟨L, v, fit, hp⟩ := e.guitar
  refine v.wind _ _ ?_ c.continuous hp e.thin
  intro t ht X u
  have p := ((W.bright d h).full ht u).pair
  rw [fit ht p]
  exact p

variable [VelocityKit.{0}] [W.Physical] [W.Musical]

theorem inspire [Aria] : W.Inspired := by
  refine ⟨W.wind_gust, fun d h => ?_⟩
  exact Aria.solo _ (W.cantata d h) (W.member d.p d.eval).vocal (W.engagement d h).toValid
    (W.bravo d h).cantabile (W.wind_gust d h)

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
