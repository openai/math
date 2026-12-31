module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
public import OAI.NumberTheory.Langlands.UFrame.UltraDiag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host

/-!
# Timbral podium of a year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

variable (a : Band (chart p)) (c : Cabin)

/-- At any band and cabin the year uses the diagonal seed and test regions. -/
abbrev root : Podium B where
  A := t.actor a c
  R := (t.scene a c).act
  emb := t.Demb a c
  seed := (c.V.diagStore m.A.S).region m.seed
  test := (c.V.diagStore m.A.S).region m.test

lemma rootBack : (t.root a c).R.Back :=
  ((t.back a).scene c.V).act

variable (x : Host l y)

/-- Podium of a host. -/
abbrev here := t.root x.1.a x.2

lemma hereBack : (t.here x).R.Back := t.rootBack _ _

abbrev issuer := (t.here x).issuer

abbrev sys := (t.issuer x).sys

abbrev script := B.script S (t.sys x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
