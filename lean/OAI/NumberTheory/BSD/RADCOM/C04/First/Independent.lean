module
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
public import Mathlib.Order.SupIndep
public import Mathlib.Data.Fintype.BigOperators

/-!
# Independent families in rank lattices
-/

public section
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {ι : Type*} {x y z : ι → L}

namespace OAI.NumberTheory.HeckeWeil.AR

lemma supIndep_iff_redundancy {s : Finset ι} : s.SupIndep x ↔ redundancy s x = 0 := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => simp [redundancy]
    | @insert i s hi ih =>
      intro h
      have hs : s.SupIndep x := fun _ ht _ hj =>
        h (ht.trans (Finset.subset_insert ..)) (Finset.mem_insert_of_mem hj)
      have hd := h (Finset.subset_insert ..) (Finset.mem_insert_self i s) hi
      rw [redundancy_insert hi, ih hs, hd.eq_bot, len_bot, zero_add]
  · rw [Finset.supIndep_iff_disjoint_erase]
    intro h i hi
    have := redundancy_insert (Finset.notMem_erase i s) x
    rw [Finset.insert_erase hi, h] at this
    rw [disjoint_iff, ← len_eq_zero]
    exact (add_eq_zero_iff_of_nonneg (redundancy_nonneg ..) (len_nonneg _)).mp this.symm |>.2

lemma iSupIndep_iff_len [Fintype ι] :
    iSupIndep x ↔ len (⨆ i, x i) = ∑ i, len (x i) := by
  rw [iSupIndep_iff_supIndep_univ, supIndep_iff_redundancy, redundancy, sub_eq_zero,
    Finset.sup_eq_iSup, eq_comm]
  simp

lemma len_iSup_le [Fintype ι] (x : ι → L) : len (⨆ i, x i) ≤ ∑ i, len (x i) := by
  simpa [Finset.sup_eq_iSup] using len_sum Finset.univ x

lemma saturate_len [Fintype ι] {w : ι → ℝ} (h : ∀ i, len (x i) ≤ w i)
    (hs : ∑ i, w i ≤ len (⨆ i, x i)) :
    iSupIndep x ∧ ∀ i, len (x i) = w i := by
  have he : (∑ i, len (x i)) = ∑ i, w i :=
    (Finset.sum_le_sum fun i _ => h i).antisymm (hs.trans (len_iSup_le _))
  refine ⟨iSupIndep_iff_len.mpr ((len_iSup_le _).antisymm (he.le.trans hs)), ?_⟩
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (Finset.mem_univ _)

end OAI.NumberTheory.HeckeWeil.AR

namespace iSupIndep

lemma len_iSup [Fintype ι] (h : iSupIndep x) : len (⨆ i, x i) = ∑ i, len (x i) :=
  iSupIndep_iff_len.mp h

lemma len_iSup_of_le [Fintype ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) :
    len (⨆ i, x i) = ∑ i, len (x i) :=
  (h.mono hx).len_iSup

/-- Gap between assemblies in independent blocks. -/
lemma gap_iSup [Fintype ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (hy : ∀ i, y i ≤ z i) :
    gap (⨆ i, x i) (⨆ i, y i) = ∑ i, gap (x i) (y i) := by
  simp only [gap_eq_sup]
  rw [← iSup_sup_eq, h.len_iSup_of_le (fun i => sup_le (hx i) (hy i)), h.len_iSup_of_le hy,
    Finset.sum_sub_distrib]

lemma inf_iSup_iSup [Finite ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (hy : ∀ i, y i ≤ z i) :
    (⨆ i, x i) ⊓ (⨆ i, y i) = ⨆ i, x i ⊓ y i := by
  cases nonempty_fintype ι
  symm
  apply eq_of_len_eq (iSup_le fun i => inf_le_inf (le_iSup x i) (le_iSup y i))
  rw [h.len_iSup_of_le (fun i => inf_le_of_left_le (hx i))]
  have he := h.gap_iSup hx hy
  simp only [gap_eq] at he
  rwa [h.len_iSup_of_le hx, Finset.sum_sub_distrib, sub_right_inj, eq_comm] at he

lemma inf_iSup_component (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (i : ι) :
    z i ⊓ (⨆ j, x j) = x i := by
  let r := ⨆ j, ⨆ (_ : j ≠ i), x j
  have he : (⨆ j, x j) = x i ⊔ r := by
    apply le_antisymm
    · refine iSup_le fun j => ?_
      by_cases hj : j = i
      · rw [hj]; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
    · exact sup_le (le_iSup x i) (iSup₂_le fun j _ => le_iSup x j)
  have hd : Disjoint r (z i) :=
    (h i).symm.mono_left (iSup₂_mono fun j _ => hx j)
  rw [he, inf_comm, sup_inf_assoc_of_le _ (hx i), hd.eq_bot, sup_bot_eq]

lemma iSup_le_iff_of_le (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (hy : ∀ i, y i ≤ z i) :
    (⨆ i, x i) ≤ ⨆ i, y i ↔ ∀ i, x i ≤ y i := by
  refine ⟨fun he i => ?_, iSup_mono⟩
  rw [← h.inf_iSup_component hx, ← h.inf_iSup_component hy]
  exact inf_le_inf le_rfl he

variable {κ : Type*} {u : ι × κ → L}

lemma prod_right (h : iSupIndep u) (i : ι) : iSupIndep (fun j => u (i,j)) :=
  h.comp (f := fun j => (i,j)) (fun _ _ e => congr_arg Prod.snd e)

lemma prod_left [Finite ι] [Finite κ] (h : iSupIndep u) :
    iSupIndep (fun i => ⨆ j, u (i,j)) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [iSupIndep_iff_len, ← iSup_prod, h.len_iSup, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (h.prod_right i).len_iSup.symm

lemma of_prod [Finite ι] [Finite κ] (hl : iSupIndep (fun i => ⨆ j, u (i,j)))
    (hr : ∀ i, iSupIndep (fun j => u (i,j))) : iSupIndep u := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [iSupIndep_iff_len, iSup_prod, hl.len_iSup, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (hr i).len_iSup

end iSupIndep
