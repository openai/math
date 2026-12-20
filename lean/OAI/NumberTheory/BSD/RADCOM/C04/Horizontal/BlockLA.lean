module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Block
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Splitting widths on disjoint sets

Any width not on the empty set has an atom. Comparing two splittings,
if one peels off an atom, that atom fits in one of the two parts
of the other splitting (`Whole.split`).
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {s t u v : Finset ℕ} {A B C D : HMat ℕ}

namespace HMat.PD

lemma axes_subset (ha : A.PD s) (h : A.On t) : s ⊆ t := by
  intro i hi
  by_contra hn
  exact (ha.pos hi).ne' (h.diagonal_eq_zero hn)

lemma axes_eq (ha : A.PD s) (h : A.PD t) : s = t :=
  Finset.Subset.antisymm (ha.axes_subset h.on) (h.axes_subset ha.on)

lemma epsilon (ha : A.PD s) : Classical.epsilon A.PD = s :=
  (Classical.epsilon_spec (show ∃ t, A.PD t from ⟨_, ha⟩)).axes_eq ha

lemma axes_eq_of_eq (ha : A.PD s) (hb : B.PD t) (h : A = B) : s = t :=
  ha.axes_eq (h ▸ hb)

private lemma onSet_inter (ha : A.PD s) (t : Finset ℕ) :
    (A.onSet t).PD (s ∩ t) := by
  have h : A.onSet t = A.onSet (↑(s ∩ t : Finset ℕ)) := by
    rw [Finset.coe_inter, ← onSet_onSet, (onSet_eq_self_coe ..).2 ha.on]
  rw [h]
  exact ha.onSet Finset.inter_subset_left

private lemma onSet_add (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    (A+B).onSet s = A := by
  have h' := hb.onSet_inter s
  rw [Finset.disjoint_iff_inter_eq_empty.mp h.symm, pd_empty] at h'
  rw [HMat.onSet_add, h', add_zero, onSet_eq_self_coe]
  exact ha.on

end HMat.PD

namespace WidthBlocks

lemma whole_singleton {i : ℕ} (ha : A.PD {i}) : Whole A := by
  intro u v _ _ hb hc huv e
  have he := (hb.add_union hc).axes_eq_of_eq ha e
  have hcard := Finset.card_union_of_disjoint huv
  rw [he, Finset.card_singleton] at hcard
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero]
  omega

lemma Whole.split (hw : Whole A) (ha : A.PD s) (hb : B.PD t)
    (hc : C.PD u) (hd : D.PD v)
    (hst : Disjoint s t) (huv : Disjoint u v) (he : A + B = C + D) :
    s ⊆ u ∨ s ⊆ v := by
  have heq := (ha.add_union hb).axes_eq_of_eq (hc.add_union hd) he
  have hs : s ⊆ u ∪ v := heq ▸ Finset.subset_union_left
  have h : C.onSet s + D.onSet s = A := by
    rw [← HMat.onSet_add, ← he, ha.onSet_add hb hst]
  rcases hw (hc.onSet_inter s) (hd.onSet_inter s)
    (huv.mono Finset.inter_subset_left Finset.inter_subset_left) h with h|h
  · have hd := Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr h).symm
    exact .inr fun _ hi => (Finset.mem_union.mp (hs hi)).resolve_left (hd hi)
  · have hd := Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr h).symm
    exact .inl fun _ hi => (Finset.mem_union.mp (hs hi)).resolve_right (hd hi)

lemma refinement (ha : A.PD s) (hb : B.PD t) (hc : C.PD u) (hd : D.PD v)
    (huv : Disjoint u v) (he : A + B = C + D) (hs : s ⊆ u) :
    ∃ H : HMat ℕ, H.PD (t ∩ u) ∧ C = A + H ∧ B = H + D := by
  have e : C = A + B.onSet u := by
    rw [← hc.onSet_add hd huv, ← he, HMat.onSet_add, (HMat.onSet_eq_self_coe ..).2 (ha.on.mono hs)]
  refine ⟨_, hb.onSet_inter u, e, add_left_cancel (a := A) ?_⟩
  rw [he, ← add_assoc, ← e]

lemma exists_split {s : Finset ℕ} {A : HMat ℕ} (ha : A.PD s) (hw : ¬Whole A) :
    ∃ t u B C, HMat.PD B t ∧ HMat.PD C u ∧ t.Nonempty ∧ u.Nonempty ∧ Disjoint t u ∧
      Whole B ∧ B + C = A := by
  unfold Whole at hw
  push Not at hw
  obtain ⟨t, u, B, C, hb, hc, htu, he, ht, hu⟩ := hw
  by_cases hb' : Whole B
  · exact ⟨_, _, _, _, hb, hc, ht, hu, htu, hb', he⟩
  have dec : t.card < s.card := by
    rw [← (hb.add_union hc).axes_eq_of_eq ha he, Finset.card_union_of_disjoint htu]
    exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hu)
  obtain ⟨r, v, D, F, hd, hf, hr, _, hrv, hd', e⟩ := exists_split hb hb'
  have hru : Disjoint r u := htu.mono_left
    (by rw [← (hd.add_union hf).axes_eq_of_eq hb e]; exact Finset.subset_union_left)
  exact ⟨_, _, _, _, hd, hf.add_union hc, hr, Finset.union_nonempty.mpr (.inr hu),
    Finset.disjoint_union_right.mpr ⟨hrv, hru⟩, hd', by rw [← add_assoc, e, he]⟩
termination_by s.card

end WidthBlocks
end OAI.NumberTheory.BSD.RADCOM
