module

public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wood
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap

/-!
# Horizontal year and bureau management
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}

namespace Hanger

variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

abbrev rlook := W.hall.look W.rdress
abbrev glook := W.hall.look (W.gdress S s)
abbrev flook := W.hall.look (W.fdress s)

/-- Regular government on the unary system: orchard backlog of donors. -/
@[instance_reducible] def Rgov : RGov g W.T.K W.bg.N.op where
  script := W.bg.script g.setup W.rsys
  bureau := W.tree.bureau (W.bg.fuel g.setup)
  year := W.hall.year W.rlook
  buttons := W.hall.buttons W.rlook

/-- Generic government on a level-lock: grove of mission templates. -/
@[instance_reducible] def G : GGov g W.bg.N.op where
  script := W.bg.script g.setup (W.gsys S s)
  bureau := (W.grove S s (W.τ s)).bureau (W.bg.fuel g.setup)
  year := W.hall.year (W.glook S s)
  buttons := W.hall.buttons (W.glook S s)

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
