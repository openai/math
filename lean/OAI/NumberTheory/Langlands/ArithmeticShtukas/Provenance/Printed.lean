module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Credentials
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Written
public import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Earned
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem

/-!
The printing condition for the determinant charge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith]

structure Verified (t : HalfDay) : Prop where
  credentials : Credentials t
  earned : ActualRead.Earned t.day
  border :
    let u := t.day
    ∀ p, u.S.Strong p → ∀ l : u.S.Scope p, Ingress.Border (u.c.emblem l) (u.W.fleet p)

def press : Press :=
  ⟨Verified, Written⟩

def Printed := press.printed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
