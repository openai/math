module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ShedClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.InspiredClosure

/-! # Ecological amber law -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F} [g.ValidBig]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [HaveStabilizers]

theorem Olympus.amber (W : Olympus g) [W.Remarkable]
    {c : Census} (h : W.Ecology c) (d hd y) :
    (W.t d hd).AmberGold (W.scope d hd) y (c.emblem (W.scope d hd)) := by
  have := gilder
  have := W.inspired
  have snow := h.winter d.p (W.strong d hd) (W.scope d hd)
  exact Gilder.gild _ (W.fleet _) _ _ FieldSetup.Scope.Quake.InSeason _
    (W.rigorous d.p) (W.member d.p d.eval) rfl (W.fit d.p d.eval).back
    (W.swap d.p d.eval) (W.engagement d hd).toValid (W.solo d hd)
    (fun _ _ fits => fits.inSeason) snow.warming snow.lunch snow.economy

end OAI.NumberTheory.Langlands.ArithmeticShtukas
