module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chief
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations
public import OAI.NumberTheory.Langlands.Low.Brew


/-!
# Activating a market
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open Lander Place FieldSetup.Scope

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
      {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
      {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Legend.Patch l}
      {ω : FrostCode S.clock.totalDim}
      (w : m.Warranty s l H)

structure Thaw (w : m.Warranty s l H) (t : Timbral m) (P : Legend.Patch l)
    (ω : FrostCode S.clock.totalDim) (y : ℕ → S.QuakeShape) : Prop where
  gold : t.AmberGold l y P
  bright : m.R.Bright
  sep (a) : Display.Separable a t.pod
  perennial : P.Perennial
  winter : H.Winter Quake.InSeason P ω
  pos : 0 < S.clock.totalDim

end

class ThawKit : Prop where
  market [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
      {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
      {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Legend.Patch l}
      {ω : FrostCode S.clock.totalDim}
      [Low.ChurchAPI] {w : m.Warranty s l H} (h : Thaw w t P ω y) :
    Market w h.gold.valid P y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
