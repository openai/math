module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.ParamTwist

/-!
# Central parameter in geometric normalization

Use for X geometric of weight -1. The representation at positive
time corresponds to **geometric** Frobenius: we have dualized after
making the Satake parameter unitary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F))

def centralParam : Param (ZF K e) := ((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.aut K e ι X).twist (-1/2)).dual

end OAI.NumberTheory.Langlands.BlochKato
