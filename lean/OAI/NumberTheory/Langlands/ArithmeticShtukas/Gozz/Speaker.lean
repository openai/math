module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralCore
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.RainIntegralPatter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Loyal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway

/-!
# Mixer speaker

Given the chip reading authorization and the chip maker letter,
compute the value at a licensed site.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open ArithmeticIntersections Arith LatticeModifications Supply Solo Exchange.Glacier
open DG
open scoped Ac
open Pair Exchange

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Db.Law]
  {g : Config F} {W : Palace g.setup}
  {I : Type} {U : UFrame I}

variable (H : Plaza.Station W U)
  (D : Daylight g.setup) (r : Wall.Reservoir) (c : Seal.Mode)

/-- We can present loyal certificates for the charge, for each
label plaque with the expected power coefficient. -/
def Admits (m : ℕ)
    (w : ((H.P.seat.years I).scene U H.G H.recd).seed.Obj)
    (ψ : ((H.P.seat.years I).venue U c H.G H.recd).C.Obj → ℂ)
    (B : Basic F g.n g.b) (C : ℂ) : Prop :=
  ∀ v : g.setup.FanMap, ∃ o : H.P.seat.Opals,
    H.Clear D r false ⟨v, o⟩ ∧
      Loyal (H.P.seat.lights o I) U H.G H.a H.recd c w m ψ
        (-(Real.sqrt H.P.vol : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ * (g.rainFactor * C) *
          v.sample B.Φ)

/-- Maker-side authorization. -/
def Promises (m : ℕ) :=
  Letter H.p H.F (fun v o => H.Clear D r true ⟨v,o⟩) H.a H.i c m

/-- Fixed-site computation. `m` can be supplied in the caller's currency
(e.g. `totalDim / 2`). -/
def Speak (W : Palace g.setup) (D : Daylight g.setup) (r : Wall.Reservoir) : Prop :=
  ∀ {I : Type} {U : UFrame I} (H : Plaza.Station W U)
    {c : Seal.Mode} {e : H.spool}
    (y : H.Y c e) (x : H.X c e)
    {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ}
    (B : Basic F g.n g.b) (C : ℂ) (Ω : Anchor.Plaque g.setup),
    H.Open D r → c.up → B.SymmetricPatch Ω →
    ∀ {m}, H.m = m →
      Pair.Deal.Lit H.bank y.hall ψ →
      Thrift y.O.venue.P m (cr ψ) →
      Thrift y.O.venue.P m (ci ψ) →
      Admits H D r c m y.O.root ψ B C →
      Promises H D r c m χ B →
      (H.deal y x).Plays H.bank ∧ (H.deal y x).color H.bank Ω ψ χ =
        H.κ * C * g.crc B Ω

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
