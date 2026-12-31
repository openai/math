module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Nacelle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Tip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-!
# Power
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

structure Power : Prop where
  lease (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (p : (W.act d hd).Polished) :
    ((W.act d hd).plate p W.shop (W.scope d hd)).Lease (.id W.B.R.N.op)
  drift : W.street.Sunny → W.windrose.Drift
  loaded [DG.Db.Law] (s : W.street.Sunny)
      {b : Estate W.street} (t : W.Tip b) (k : b.Comfort)
      {o : b.Payroll} (h : b.NearAccounts o) (c : Multiplier) :
    (⟨o,c⟩ : W.windrose.Feed b.galaxy).Loaded

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
