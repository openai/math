module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag
import OAI.ArithmeticGeometry.Langlands.Word.Sub

/-!
# A tag covering a family

Given a family of marker reductions, join them for the covers order.
If the cold columns span at most d dimensions, and separately likewise the hot rows,
the resulting tag is small (≤d), by saturating each span before reduction.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands

variable {ι : Type} {κ : Type*}

namespace Tag

variable {R : Type} [AddCommGroup R]

/-- Least tag covering every member of a family. -/
def joinFamily (f : κ → Tag ι R) : Tag ι R where
  S := ⨆ i, (f i).S
  T := ⨅ i, (f i).T

lemma joinFamily_covers (f : κ → Tag ι R) (i : κ) :
    (joinFamily f).Covers (f i) :=
  ⟨le_iSup (fun j => (f j).S) i, iInf_le (fun j => (f j).T) i⟩

lemma joinFamily_cross_iff (f : κ → Tag ι R) (t : Tag ι R) :
    (joinFamily f).Cross t ↔ ∀ i, (f i).Cross t := by
  simp only [joinFamily, Cross, iSup_le_iff, le_iInf_iff, forall_and]

lemma joinFamily_valid_iff (f : κ → Tag ι R) :
    (joinFamily f).Valid ↔ ∀ i j, (f i).Cross (f j) := by
  change ((⨆ i, (f i).S) ≤ ⨅ i, (f i).T) ↔ _
  rw [iSup_le_iff]
  simp only [le_iInf_iff]
  exact ⟨fun h i j => ⟨h i j, h j i⟩, fun h i j => (h i j).1⟩

end Tag

variable [Fintype ι] {L : Type} [NontriviallyNormedField L] [LocalFld L]
  [IsUltrametricDist L]

private lemma index_le_of_wordAnn_le {B : ℕ} {T : AddSubgroup (ι → Word L B)}
    {W : Submodule L (ι → L)} (h : (Word.wordAnn B W).toAddSubgroup ≤ T) :
    T.index ≤ Nat.card (Word L B) ^ Module.finrank L W := by
  have hc : Nat.card (Word.wordAnn B W) ≤ Nat.card T :=
    AddSubgroup.card_le_of_le (H := (Word.wordAnn B W).toAddSubgroup) (K := T) h
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := T))
  rw [T.index_mul_card, Nat.card_fun]
  rw [Word.card_wordAnn] at hc
  refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
  have hd : Module.finrank L W ≤ Nat.card ι := by
    rw [Nat.card_eq_fintype_card, ← Module.finrank_pi L]
    exact W.finrank_le
  rw [← pow_add, Nat.add_sub_of_le hd]

private lemma s_le {m : Marker ι L} (hv : m.Valid) (B : ℕ)
    {V : Submodule L (ι → L)} (hc : m.cold ∈ V) :
    (m.tag B).S ≤ (Word.wordSub B V).toAddSubgroup := by
  change Submodule.span (Word L B) {(m.sig B).cold} ≤ Word.wordSub B V
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact ⟨_, hc, Word.redVec_self hv.cold_unit.le⟩

private lemma le_t {m : Marker ι L} (hv : m.Valid) (B : ℕ)
    {W : Submodule L (ι → L)} (hh : m.hot ∈ W) :
    (Word.wordAnn B W).toAddSubgroup ≤ (m.tag B).T :=
  fun _ h => h _ ⟨_, hh, Word.redVec_self hv.hot_unit.le⟩

theorem small_joinFamily (f : κ → Marker ι L) (B : ℕ)
    (hv : ∀ i, (f i).Valid) {d : ℕ}
    (hc : Module.finrank L (Submodule.span L (Set.range (fun i => (f i).cold))) ≤ d)
    (hh : Module.finrank L (Submodule.span L (Set.range (fun i => (f i).hot))) ≤ d) :
    (Tag.joinFamily (fun i => (f i).tag B)).Small d := by
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_right Nat.card_pos hc)
    rw [← Word.card_wordSub]
    let V := Submodule.span L (Set.range (fun i => (f i).cold))
    refine AddSubgroup.card_le_of_le (K := (Word.wordSub B V).toAddSubgroup) ?_
    exact iSup_le (fun i => s_le (hv i) B (Submodule.subset_span ⟨i, rfl⟩))
  · refine le_trans ?_ (Nat.pow_le_pow_right Nat.card_pos hh)
    apply index_le_of_wordAnn_le
    exact le_iInf (fun i => le_t (hv i) B (Submodule.subset_span ⟨i, rfl⟩))

end OAI.ArithmeticGeometry.Langlands.Marker
