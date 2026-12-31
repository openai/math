module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt
public import OAI.NumberTheory.Langlands.SeparatingFlags

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open Galley

@[expose] section

/-- A separating seed enters the active category preserving exact
sequences and normalized rank. -/
def Ore (E : Ac.{0}) [Abel E] [Measured E] : Prop :=
  ∃ (C : Ac.{0}) (_ : Abel C) (_ : Measured C) (_ : LengthComplete C)
    (_ : QLinear C), Separating C ∧ ∃ F : AF C E, F.Scales 1

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {I : Type} {U : UFrame I}
  [Serre.Available.{0}]

/-- The armament condition for palette. Tested on unnamed (all) active objects
before promotion to prize wires. -/
def Quarry (x : Brine K Ω U) : Prop := Ore x.Ws.C

end

namespace Ore

variable {A : Ac.{0}} [Abel A] [Measured A]

lemma reaches [QLinear A] [LengthComplete A] (h : Separating A) : Ore A :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, h, _, AF.scales_id A⟩

lemma send {B : Ac.{0}} [Abel B] [Measured B] {F : AF A B}
    (h : Ore A) (k : F.Scales 1) : Ore B := by
  obtain ⟨C,a,m,l,q,s,E,u⟩ := h
  exact ⟨C,a,m,l,q,s,E.seq F,u.seq_one k⟩

end Ore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
