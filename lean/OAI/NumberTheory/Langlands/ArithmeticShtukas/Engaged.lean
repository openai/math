module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Virtuoso
public import OAI.NumberTheory.Langlands.Low.Dock.KnobLabel

/-! # A timbral equipment in harmony with a donor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Pallas
variable (W : Pallas g) (d : Donor W.T.K) (h : d.p ∉ g.S₀)

structure Engagement (t : Timbral (W.act d h)) : Prop extends t.Valid where
  thin {X Y : (W.act d h).A.N} {f : (chart d.p).Pt → (W.act d h).A.W.Mat X Y} :
    t.pod.At 0 f → t.slots.GoodThin f
  guitar : ∃ (L : Low.Dock (W.act d h).A (W.act d h).R.F)
    (v : (W.cantata d h).Virtuoso L),
    L.Fits (W.act d h).R.door ∧ t.pod = ((W.cantata d h).guitar v.toFingered).pod

end Pallas

namespace Olympus
variable (W : Olympus g)

class Engaged : Prop where
  engagement (d h) : W.Engagement d h (W.t d h)

theorem engagement [W.Engaged] (d h) : W.Engagement d h (W.t d h) :=
  Engaged.engagement d h

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
