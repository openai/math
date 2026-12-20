module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Independent

/-!
# Independence in rank lattices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {ι : Type*}

lemma len_finset_sup_le (s : Finset ι) (x : ι → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  exact len_sum s x

lemma gap_finset_sup_le (s : Finset ι) (x y : ι → L) :
    gap (s.sup x) (s.sup y) ≤ ∑ i ∈ s, gap (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_eq]
  | @insert i s h ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert h]
    exact (gap_sup_le ..).trans (add_le_add le_rfl ih)

lemma dist_finset_sup_le (s : Finset ι) (x y : ι → L) :
    dist (s.sup x) (s.sup y) ≤ ∑ i ∈ s, dist (x i) (y i) := by
  simpa only [dist_eq_d1, d1_eq, Finset.sum_add_distrib] using
    add_le_add (gap_finset_sup_le s x y) (gap_finset_sup_le s y x)

variable [Fintype ι] {x y u : ι → L}

lemma gap_iSup_le_sum (x y : ι → L) :
    gap (⨆ i, x i) (⨆ i, y i) ≤ ∑ i, gap (x i) (y i) := by
  simpa [Finset.sup_eq_iSup] using gap_finset_sup_le Finset.univ x y

lemma dist_iSup_le_sum (x y : ι → L) :
    dist (⨆ i, x i) (⨆ i, y i) ≤ ∑ i, dist (x i) (y i) := by
  simpa [Finset.sup_eq_iSup] using dist_finset_sup_le Finset.univ x y

lemma iSupIndep_of_len_le (h : ∑ i, len (x i) ≤ len (⨆ i, x i)) :
    iSupIndep x := by
  exact iSupIndep_iff_len.mpr ((len_iSup_le _).antisymm h)

omit [Fintype ι] in
lemma _root_.iSupIndep.iSup_inf_iSup [Finite ι] (h : iSupIndep u)
    (hx : x ≤ u) (hy : y ≤ u) :
    (⨆ i, x i) ⊓ (⨆ i, y i) = ⨆ i, x i ⊓ y i := by
  exact h.inf_iSup_iSup hx hy

lemma _root_.iSupIndep.dist_iSup (h : iSupIndep u) (hx : x ≤ u) (hy : y ≤ u) :
    dist (⨆ i, x i) (⨆ i, y i) = ∑ i, dist (x i) (y i) := by
  simp only [dist_eq_d1, d1_eq, h.gap_iSup hx hy, h.gap_iSup hy hx, Finset.sum_add_distrib]

omit [Fintype ι] in
lemma _root_.iSupIndep.disjoint_iSup [Finite ι] (h : iSupIndep u)
    (hx : x ≤ u) (hy : y ≤ u) (hd : ∀ i, Disjoint (x i) (y i)) :
    Disjoint (⨆ i, x i) (⨆ i, y i) :=
  disjoint_iff.mpr (by simp [h.iSup_inf_iSup hx hy, (hd _).eq_bot])

end OAI.NumberTheory.HeckeWeil.AR
