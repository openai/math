module

public import OAI.NumberTheory.Langlands.ED.Mix.WindowCut
public import OAI.NumberTheory.Langlands.ED.Mix.Coat

/-! # Moving a slot to the right -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {X S P Y : C}

/-- Two-spectator recoil. -/
def recoil (X S P Y : C) :=
  ((tSwapRight X S P).tensor (.refl Y)).trans (tSwapRight ..)

variable [Abel C]

def train (P Y : C) (x : Sb (X ⊗ₒ S)) := coat Y (coat P x)

def stop (x : Sb (X ⊗ₒ S)) (a : Sb ((X ⊗ₒ P) ⊗ₒ S)) (b : Sb (P ⊗ₒ Y)) :=
  coat Y a ⊓ (train P Y x ⊔ veil S (behind X b))

omit [Abel C] in
private theorem recoil_hom (X S P Y : C) :
    (recoil X S P Y).hom =
      (tSwapRight X S P).hom ▷ₐ Y ≫ₐ (tSwapRight ..).hom := rfl

variable [TensorExact C]

private theorem recoil_ahead (Y : C) (a : Sb ((X ⊗ₒ S) ⊗ₒ P)) :
    (recoil X S P Y).hom.push (veil Y a) =
      coat Y ((tSwapRight ..).hom.push a) := by
  rw [recoil_hom, Mor.seq_push, veil_seq, coat]

theorem recoil_fringe (x : Sb (X ⊗ₒ S)) :
    (recoil X S P Y).hom.push (fringe x P Y) = train P Y x :=
  recoil_ahead ..

omit [TensorExact C] in
theorem turn_behind (X : C) (b : Sb (P ⊗ₒ Y)) :
    (tAssoc X P Y).hom.push (behind X b) = (tLeft X).sub b := by
  rw [behind, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

theorem recoil_behind (X S : C) (b : Sb (P ⊗ₒ Y)) :
    (recoil X S P Y).hom.push (behind _ b) = veil S (behind X b) := by
  have m : ((tAssoc X P Y).hom ▷ₐ S).Monic :=
    ((tAssoc ..).tensor (.refl _)).hom_monic
  apply m.push_injective
  rw [← Mor.seq_push, recoil_hom, Mor.seq_assoc, tSwapRight_mul, Mor.seq_push,
    turn_behind, veil_seq, turn_behind, swap_third]

theorem recoil_crosscut (x : Sb (X ⊗ₒ S)) (a : Sb ((X ⊗ₒ P) ⊗ₒ S)) (b : Sb (P ⊗ₒ Y)) :
    (recoil X S P Y).hom.push (crosscut x ((tSwapRight X P S).hom.push a) b) =
      stop x a b := by
  have h := recoil_ahead Y ((tSwapRight X P S).hom.push a)
  rw [← Mor.seq_push, tSwapRight_invol, Mor.aid_push] at h
  rw [crosscut, (recoil ..).hom_monic.push_inf, Mor.push_sup, recoil_fringe, recoil_behind]
  exact congrArg (· ⊓ _) h

end OAI.NumberTheory.Langlands.ED.Mix
