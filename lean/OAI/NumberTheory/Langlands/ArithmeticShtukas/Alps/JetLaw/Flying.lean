module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Radiant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Parrot
public import OAI.NumberTheory.Langlands.Chinaware

/-!
# Gloss law
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT

class JetLaw : Prop where
  gloss [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {x : Rise l y I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop}
    {f : Face} {D ι : Type} [AddCommGroup D]
    {a : Arena x t s U f D ι} {β : a.Ballot} :
    a.Ground → a.Vitrified → a.Ceramic → a.Flies →
    a.office.Laws (a.edict β) → 0 ≤ a.old.st.pad → a.Gloss β

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
