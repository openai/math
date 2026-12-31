module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Solo
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-! Activation law for D analysis. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications

class Gilder : Prop where
  gild {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {B : Backdrop} [QLinear B.N] {d : Place.Actual B p} (t : Timbral d)
    (H : Fleet B.rates p) (l : S.Scope p) (y : ℕ → S.QuakeShape)
    (fit : l.Quake → Prop) (P : Legend.Patch l) :
    H.Rigorous → H.Member (Timbral.singer d) → H.gears S.chassis = B.gears →
    d.R.Back → EN.SwapBound d.geo → t.Valid → t.Solo →
    (∀ f (g : Terrain l y), Terrain.Fits f g → ∀ s ∈ f.slots, fit (g.venue.quake s)) →
    H.Warming fit → H.Lunch fit → H.Economy fit P →
    t.AmberGold l y P

end OAI.NumberTheory.Langlands.ArithmeticShtukas
