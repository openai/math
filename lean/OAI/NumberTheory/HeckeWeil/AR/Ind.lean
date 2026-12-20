module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.NumberTheory.HeckeWeil.AR.Cut

/-!
# Indicators

Basic indicator identities by definition-level cut arguments; useful even
without the full interface `CutLaw`. See `CutLaw` on naming.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

variable {X : Type*} [Flags X]

lemma ind_len (U : Obj X) : len (ind U) = len U := by
  have h : tailLen (cut (ind U)) = (Set.Ioc 0 1).indicator (fun _ => len U) := by
    funext t
    rw [tailLen, cut_ind]
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_left ht, ite_eq_left ht, Set.indicator_of_notMem (fun h => ht.not_gt h.1)]
      exact sub_self _
    rw [ite_eq_right ht.not_ge, ite_eq_right ht.not_ge, sub_zero]
    split
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, ‹_›⟩)]
    · rw [len_bot, Set.indicator_of_notMem (fun h => ‹¬_› h.2)]
  rw [len_eq_cut, h, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp

lemma obj_total : total (Obj X) = rate X := by
  rw [total, ← ind_len, ind_top, len_anchor]
  simp

lemma inf_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊓ cut y t) :
    x ⊓ y = z := by
  apply le_antisymm
  · exact le_iff_cut.mpr fun t => (le_inf (cut_mono inf_le_left _) (cut_mono inf_le_right _)).trans
      (h t).ge
  · exact le_inf (le_iff_cut.mpr fun t => (h t).le.trans inf_le_left)
      (le_iff_cut.mpr fun t => (h t).le.trans inf_le_right)

lemma sup_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊔ cut y t) :
    x ⊔ y = z := by
  apply le_antisymm
  · exact sup_le (le_iff_cut.mpr fun t => le_sup_left.trans (h t).ge)
      (le_iff_cut.mpr fun t => le_sup_right.trans (h t).ge)
  · exact le_iff_cut.mpr fun t => (h t).le.trans
      (sup_le (cut_mono le_sup_left _) (cut_mono le_sup_right _))

lemma ind_meet (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V := by
  symm
  apply inf_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma ind_join (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V := by
  symm
  apply sup_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma dil_ind_inf (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dil t (ind U) ⊓ anchor s = dil s (ind U) := by
  apply inf_of_cut
  intro u
  simp only [cut_dil_ind, cut_anchor]
  split_ifs <;> simp <;> linarith

lemma dil_ind_sup (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) :
    dil t (ind U) ⊔ anchor s = shift (dil (t - s) (ind U)) s := by
  apply sup_of_cut
  intro u
  simp only [cut_shift, cut_dil_ind, cut_anchor, sub_nonpos, sub_le_sub_iff_right]
  split_ifs <;> simp <;> linarith

lemma ind_size_sq (U : Obj X) : size (ind U) ^ 2 = len U := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h := size_sq_sort (dil 2 (ind U)) (anchor 1)
  rw [dil_ind_inf _ zero_le_one h12, dil_ind_sup _ zero_le_one h12,
    show (2 : ℝ) - 1 = 1 by norm_num, dil_one, size_sq_shift, ind_len, size_sq_anchor,
    size_dil (by norm_num)] at h
  linarith

end OAI.NumberTheory.HeckeWeil.AR
