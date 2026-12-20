module
public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA

set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Vanishing says complementary. -/
def apart (a a' : V.Sub) :=
  (a ⊓ a').dim + (V.dim - (a ⊔ a').dim)

/-- Vanishing says both pairs complementary; a splits along b;
and a ∧ b ≤ c. -/
def bad (a a' b b' c : V.Sub) :=
  apart a a' + apart b b' + (V.dim - (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)).dim)

@[legal] theorem legal_apart : Legal (@apart G κ C) := by unfold apart; legal
@[legal] theorem legal_bad : Legal (@bad G κ C) := by unfold bad; legal

end OAI.NumberTheory.RankCircuits.XTR
