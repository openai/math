module

public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AFBasic

/-! # Adding spectators before the last tensor slot -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] {X S P Y : C}


abbrev veil (S : C) (x : Sb X) := (tRight S).sub x

def coat (Y : C) (x : Sb (X ⊗ₒ S)) : Sb ((X ⊗ₒ Y) ⊗ₒ S) :=
  (tSwapRight ..).hom.push (veil Y x)

variable [TensorExact C]

theorem coat_inf (Y : C) (a b : Sb (X ⊗ₒ S)) :
    coat Y (a ⊓ b) = coat Y a ⊓ coat Y b := by
  unfold coat veil
  rw [(tRight_exact _).sub_inf, (tSwapRight ..).hom_monic.push_inf]

theorem coat_sup (Y : C) (a b : Sb (X ⊗ₒ S)) :
    coat Y (a ⊔ b) = coat Y a ⊔ coat Y b := by
  unfold coat veil
  rw [(tRight_exact _).sub_sup, Mor.push_sup]

theorem coat_veil (S Y : C) (x : Sb X) :
    coat Y (veil S x) = veil S (veil Y x) := by
  let i : AI ((tRight S).seq (tRight Y)) ((tRight Y).seq (tRight S)) :=
    ⟨fun _ => tSwapRight .., fun f => tSwapRight_nat ..⟩
  unfold coat veil
  rw [← (tRight_exact _).seq_sub, ← (tRight_exact _).seq_sub]
  exact i.push_sub x

theorem coat_endpoint (X Y : C) (s : Sb S) :
    coat Y ((tLeft X).sub s) = (tLeft (X ⊗ₒ Y)).sub s := by
  let i : AI ((tLeft X).seq (tRight Y)) (tLeft (X ⊗ₒ Y)) :=
    ⟨fun _ => tSwapRight .., fun f => by
      have e := tSwapRight_nat (aid X) f (aid Y)
      rw [tMap_aid] at e
      exact e⟩
  unfold coat veil
  rw [← (tLeft_exact _).seq_sub]
  exact i.push_sub s

theorem swap_third (X S : C) (b : Sb Y) :
    (tSwapRight X S Y).hom.push ((tLeft (X ⊗ₒ S)).sub b) =
      veil S ((tLeft X).sub b) := by
  rw [← coat_endpoint X S b, coat, ← Mor.seq_push, tSwapRight_invol, Mor.aid_push]

theorem veil_assoc (P Y : C) (x : Sb X) :
    (tAssoc X P Y).hom.push (veil Y (veil P x)) = veil (P ⊗ₒ Y) x := by
  let i : AI ((tRight P).seq (tRight Y)) (tRight (P ⊗ₒ Y)) :=
    ⟨fun _ => tAssoc .., fun f => tAssoc_nat₁ ..⟩
  unfold veil
  rw [← (tRight_exact _).seq_sub]
  exact i.push_sub x

theorem veil_seq {Z : C} (f : Mor X Z) (x : Sb X) (Y : C) :
    (f ▷ₐ Y).push (veil Y x) = veil Y (f.push x) :=
  ((tRight_exact _).sub_push f x).symm

end OAI.NumberTheory.Langlands.ED.Mix
