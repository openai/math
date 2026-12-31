module

public import OAI.NumberTheory.Langlands.BLTensor
public import OAI.NumberTheory.Langlands.BLWindow
import OAI.CategoryTheory.Langlands.TailTensorExact
import Mathlib.Tactic.Ring

/-!
# Tensor preserves push, pull and scales gaps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {A B A' B' A₁ B₁ A₂ B₂ D : FB C}


open BF BL MeasureTheory
variable (e : Eval C)

omit [SemTensor C] [TailTensor C] in
theorem integral_evGap (L M : BL A) :
    ∫ e, (evlen e).bGap L M ∂evalLaw C = (len C).bGap L M :=
  integral_evlen _

/-- Scaling on push gaps by the passive evaluated rank. Key calculation;
we do not need constant ranks here. -/
theorem evGap_push_tensor (L : BL A) (f : Mor (bd C B) (bd C B'))
    (M : BL B) (M' : BL B') :
    (evlen e).bGap
      (push (btensor (aid _) f) (L.tensor M) (L.tensor M')) (L.tensor M') =
      evlen e (win 1 A) * (evlen e).bGap (push f M M') M' := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  obtain ⟨Y,Z,b,c,u,d,hd,rfl,rfl,hu⟩ := exists_push_chart f M M'
  rw [(evlen e).bGap_push_chart b c hd rfl rfl hu, ← (evlen e).win_iso a]
  have hv : (bd C).map (X ◁ₐ u) =
      (btensorIso a b).hom ≫ₐ btensor (aid _) f ≫ₐ (btensorIso a c).inv := by
    rw [bd_tensor', hu, AF.map_aid, btensorIso_hom, btensorIso_inv, btensor_seq,
      btensor_seq, Mor.aid_seq, IsoA.hom_inv]
  rw [tensor_chart, tensor_act, tensor_move_right, tensor_base,
    (evlen e).bGap_push_chart _ _ hd rfl rfl hv]
  exact evrk_win_tensor e X ((win d).map u) (killed_win d Z)

theorem evGap_tensor_right (L : BL A) (M M' : BL B) :
    (evlen e).bGap (L.tensor M) (L.tensor M') =
      evlen e (win 1 A) * (evlen e).bGap M M' := by
  simpa only [btensor_aid, push_aid, Length.bGap_sup] using evGap_push_tensor e L (aid _) M M'

theorem evGap_tensor_left (L L' : BL A) (M : BL B) :
    (evlen e).bGap (L.tensor M) (L'.tensor M) =
      (evlen e).bGap L L' * evlen e (win 1 B) := by
  rw [← bGap_act ((bd C).iso (tBraid _ _)), tensor_braid, tensor_braid,
    evGap_tensor_right, mul_comm]

theorem gap_tensor_right (L : BL A) (M M' : BL B)
    (r : ℝ) (hr : ∀ e, evlen e (win 1 A) = r) :
    (len C).bGap (L.tensor M) (L.tensor M') = r * (len C).bGap M M' := by
  rw [← integral_evGap, ← integral_evGap, ← integral_const_mul]; simp [evGap_tensor_right, hr]

theorem gap_tensor_left (L L' : BL A) (M : BL B)
    (r : ℝ) (hr : ∀ e, evlen e (win 1 B) = r) :
    (len C).bGap (L.tensor M) (L'.tensor M) = (len C).bGap L L' * r := by
  rw [← bGap_act ((bd C).iso (tBraid _ _)), tensor_braid, tensor_braid,
    gap_tensor_right _ _ _ r hr, mul_comm]

theorem bRank_tensor (L : BL A) (M : BL B)
    (r s : ℝ) (hr : ∀ e, evlen e (win 1 A) = r) (hs : ∀ e, evlen e (win 1 B) = s) :
    (len C).bRank (L.tensor M) = (len C).bRank L * s + r * (len C).bRank M := by
  have h := (len C).bRank_sub (L.tensor M) ((base A).tensor M)
  rw [gap_tensor_left _ _ _ s hs, gap_tensor_left _ _ _ s hs, ← sub_mul] at h
  rw [sub_eq_iff_eq_add.mp h]
  congr 1
  unfold Length.bRank
  rw [← tensor_base, gap_tensor_right _ _ _ r hr, gap_tensor_right _ _ _ r hr, mul_sub]

omit [SemTensor C] [TailTensor C] in
theorem eq_of_evGap {L M : BL A} (h : L ≤ M)
    (he : ∀ e : Eval C, (evlen e).bGap M L = 0) : L = M :=
  le_antisymm h (((len C).bGap_eq_zero (len_faithful C)).mp <| by
    rw [← integral_evGap]; simp [he])

namespace BL

theorem tensor_push (L : BL A) (f : Mor (bd C B) (bd C B'))
    (M : BL B) (M' : BL B') :
    L.tensor (push f M M') =
      push (btensor (aid _) f) (L.tensor M) (L.tensor M') := by
  have h : push (btensor (aid _) f) (L.tensor M) (L.tensor M') ≤ L.tensor (push f M M') :=
    (push_le _).mpr ⟨(sends_aid.mpr le_rfl).tensor (sends_push _ _ _),
      tensor_mono le_rfl (le_push ..)⟩
  refine (eq_of_evGap h fun e => ?_).symm
  have k := (evlen e).bGap_add h (inf_le_right.trans (le_push ..))
  rw [evGap_tensor_right, evGap_push_tensor] at k
  exact add_left_cancel (k.symm.trans (add_zero _).symm)

theorem tensor_pull (L : BL A) (f : Mor (bd C B) (bd C B'))
    (M : BL B) (M' : BL B') :
    L.tensor (pull f M M') =
      pull (btensor (aid _) f) (L.tensor M) (L.tensor M') := by
  have h : L.tensor (pull f M M') ≤ pull (btensor (aid _) f) (L.tensor M) (L.tensor M') :=
    (le_pull _).mpr ⟨tensor_mono le_rfl (pull_le ..),
      (sends_aid.mpr le_rfl).tensor (sends_pull _ _ _)⟩
  refine eq_of_evGap h fun e => ?_
  have k := (evlen e).bGap_add (pull_le ..) (inf_le_right.trans h)
  rw [evGap_tensor_right, Length.bGap_pull_eq_push, Length.bGap_pull_eq_push,
    evGap_push_tensor] at k
  exact add_right_cancel (k.symm.trans (zero_add _).symm)

theorem tensor_sup_right (L : BL A) (M M' : BL B) :
    L.tensor (M ⊔ M') = L.tensor M ⊔ L.tensor M' := by
  rw [← push_aid, tensor_push, btensor_aid, push_aid]

theorem tensor_sup_left (L L' : BL A) (M : BL B) :
    (L ⊔ L').tensor M = L.tensor M ⊔ L'.tensor M := by
  apply (act ((bd C).iso (tBraid _ _))).injective
  rw [map_sup, tensor_braid, tensor_braid, tensor_braid, tensor_sup_right]

theorem tensor_inf_right (L : BL A) (M M' : BL B) :
    L.tensor (M ⊓ M') = L.tensor M ⊓ L.tensor M' := by
  have k {X : FB C} (P Q : BL X) : pull (aid _) P Q = P ⊓ Q :=
    BL.ext fun _ => by simp [mem_pull]
  rw [← k, tensor_pull, btensor_aid, k]

theorem tensor_inf_left (L L' : BL A) (M : BL B) :
    (L ⊓ L').tensor M = L.tensor M ⊓ L'.tensor M := by
  apply (act ((bd C).iso (tBraid _ _))).injective
  rw [map_inf, tensor_braid, tensor_braid, tensor_braid, tensor_inf_right]

end BL
end OAI.NumberTheory.Langlands
