module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AtlasRoll
public import OAI.NumberTheory.Langlands.PassRibbon

/-!
# A derived active atlas on a passage of spindles, with canonical passage ribbon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable (p : Passage U R S)
variable {J : ∀ i, Ribbon (R i).B}

theorem ribbon_roll (h : ∀ i, (J i).Valid) : RollMul (p.ribbonBridge h) := by
  intro a b
  change ((aid _ ⊗ₐ aid _) ≫ₐ _) ≫ₐ _ ≫ₐ aid _ = _
  rw [tMap_aid, Mor.aid_seq, Mor.seq_aid]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
