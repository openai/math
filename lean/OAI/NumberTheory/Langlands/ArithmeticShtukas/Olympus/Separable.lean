module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Engaged
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sonata

/-! # Warm, separating timbral pod -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus
variable (W : Olympus g) [W.Engaged]

theorem warm (d h) : (W.t d h).pod.Warm := by
  obtain ⟨_, v, _, eq⟩ := (W.engagement d h).guitar
  rw [eq]
  exact v.warm

theorem separates (d h) : (W.t d h).pod.Separates := by
  obtain ⟨_, v, _, eq⟩ := (W.engagement d h).guitar
  rw [eq]
  exact v.separates

theorem separable (d h a) : Display.Separable a (W.t d h).pod :=
  (W.warm d h).separable a

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
