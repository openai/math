module

public import OAI.NumberTheory.Langlands.ED.Mix.Recoil
public import OAI.NumberTheory.Langlands.RankedGrade
import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.AFBasic

/-! # Stop bounds in lifted grades -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] {X S P Y : C}


abbrev pane (p q : Sb S) (x : Sb (X ⊗ₒ S)) :=
  grCut ((tLeft X).sub p) ((tLeft X).sub q) x

variable [TensorExact C]

private theorem window_inf (x x' : Sb X) (b : Sb Y) :
    (veil Y x ⊔ (tLeft X).sub b) ⊓ (veil Y x' ⊔ (tLeft X).sub b) =
      veil Y (x ⊓ x') ⊔ (tLeft X).sub b := by
  change x.boxPlus b ⊓ x'.boxPlus b = (x ⊓ x').boxPlus b
  simp only [Sb.boxPlus_projR, (tRight_exact _).sub_inf, Mor.pull_inf]

private theorem fringe_inf (x x' : Sb X) (b : Sb (P ⊗ₒ Y)) :
    (fringe x P Y ⊔ behind X b) ⊓ (fringe x' P Y ⊔ behind X b) =
      fringe (x ⊓ x') P Y ⊔ behind X b := by
  have e u : (tAssoc X P Y).hom.push (fringe u P Y ⊔ behind X b) =
      veil (P ⊗ₒ Y) u ⊔ (tLeft X).sub b :=
    (Mor.push_sup ..).trans (congrArg₂ _ (veil_assoc ..) (turn_behind ..))
  apply (tAssoc X P Y).hom_monic.push_injective
  rw [(tAssoc ..).hom_monic.push_inf, e, e, e, window_inf]

private theorem train_inf (x x' : Sb (X ⊗ₒ S)) (b : Sb (P ⊗ₒ Y)) :
    (train P Y x ⊔ veil S (behind X b)) ⊓ (train P Y x' ⊔ veil S (behind X b)) =
      train P Y (x ⊓ x') ⊔ veil S (behind X b) := by
  simp_rw [← recoil_fringe, ← recoil_behind, ← Mor.push_sup]
  rw [← (recoil ..).hom_monic.push_inf, fringe_inf]

variable (p q : Sb S)

theorem pane_coat (x : Sb (X ⊗ₒ S)) :
    pane p q (coat Y x) = coat Y (pane p q x) := by
  unfold pane grCut
  rw [coat_sup, coat_inf, coat_endpoint, coat_endpoint]

theorem pane_train (x : Sb (X ⊗ₒ S)) :
    pane p q (train P Y x) = train P Y (pane p q x) := by
  rw [train, pane_coat, pane_coat, train]

theorem pane_stop (x : Sb (X ⊗ₒ S)) (a : Sb ((X ⊗ₒ P) ⊗ₒ S)) (b : Sb (P ⊗ₒ Y)) :
    pane p q (stop x a b) ≤ stop (pane p q x) (pane p q a) b := by
  unfold stop
  rw [← pane_coat]
  refine le_inf (grCut_mono le_rfl le_rfl inf_le_left) ?_
  refine (grCut_mono le_rfl le_rfl inf_le_right).trans ?_
  have e (s : Sb S) : train P Y ((tLeft X).sub s) = (tLeft _).sub s := by
    rw [train, coat_endpoint, coat_endpoint]
  have s (x y : Sb (X ⊗ₒ S)) : train P Y (x ⊔ y) = train P Y x ⊔ train P Y y := by
    unfold train
    rw [coat_sup, coat_sup]
  rw [← e p, ← e q, grCut, pane, grCut, s, sup_right_comm (train P Y (_ ⊓ _)),
    ← train_inf]
  exact sup_le_sup (inf_le_inf le_rfl le_sup_left) le_rfl

private theorem pane_inf_sup {p q : Sb S} (h : p ≤ q) (x y z : Sb X) :
    pane p q (veil S x) ⊓ (pane p q (veil S y) ⊔ veil S z) ≤
      pane p q (veil S (x ⊓ (y ⊔ z))) := by
  have g := (tLeft X).sub_mono h
  rw [pane, pane, pane, grCut_alt g, grCut_alt g, grCut_alt g]
  refine le_inf ?_ (inf_le_left.trans inf_le_right)
  rw [← window_inf]
  refine inf_le_inf inf_le_left ?_
  have s : veil S (y ⊔ z) = veil S y ⊔ veil S z := (tRight_exact _).sub_sup ..
  rw [s, sup_right_comm (veil S y)]
  exact sup_le_sup inf_le_left le_rfl

theorem train_veil (x : Sb X) :
    train P Y (veil S x) = veil S (fringe x P Y) := by
  rw [train, coat_veil, coat_veil]; rfl

theorem pane_point {p q : Sb S} (h : p ≤ q) (x : Sb X) (a : Sb (X ⊗ₒ P)) (b : Sb (P ⊗ₒ Y)) :
    stop (pane p q (veil S x)) (pane p q (veil S a)) b ≤
      pane p q (veil S (crosscut x a b)) := by
  rw [stop, ← pane_coat, ← pane_train, coat_veil, train_veil]
  exact pane_inf_sup h ..

end OAI.NumberTheory.Langlands.ED.Mix
