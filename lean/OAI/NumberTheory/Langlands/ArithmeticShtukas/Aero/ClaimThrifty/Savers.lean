module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Sky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Mixer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift

/-!
# Thrift at XR mixers

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

set_option backward.isDefEq.lazyProjDelta false

open Supply Emission Windrose Pair Lab

/-- Every trial payment from the wage is scale-thrifty at every mixer. -/
def ClaimThrifty (W : Hanger g) : Prop :=
  let B : Air g W.T.K := ⟨W.regSky, .direct, W.Rgov.bureau, W.Rgov.buttons⟩
  W.street.Sunny → ∀ (x : Estate W.street) (o : x.Payroll) (c : Multiplier),
    x.Comfort → x.NearAccounts o →
    ∀ (m : Windrose.Mixer g W.T.K) {i j k},
      m.a.Valid m.b → m.p.Full x.galaxy m.v →
      m.trial B i j k → ∀ z : (m.p.orbit x.galaxy).V,
        let claim := m.claim (A := B) ⟨o,c⟩ i j z
        Thrift (B.hub m.w.x i).P (g.clock.totalDim/2) (Complex.re ∘ claim) ∧
        Thrift (B.hub m.w.x i).P (g.clock.totalDim/2) (Complex.im ∘ claim)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
