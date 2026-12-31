module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Extracting partial gluings of a paste
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {D : DivSys} {d e : D}
  {M : Type} [Lattice M] [Twists M D]
  {o x y z : M} {ι κ : Type*}
  {s t : Finset ι} {f g : ι → D} {X : ι → M}

lemma Here.cancels (h : Here d x y) (he : 0 ≤ e) (hn : Near (d+e) x y) : Near e x y := by
  obtain ⟨p, hs, hp⟩ := h
  refine (hn.both hp (add_nonneg hs.left he) hs.right).mono ?_
  calc
    _ ≤ (d+e) ⊓ (p+e) := inf_le_inf_left _ (le_add_of_nonneg_right he)
    _ = e := by rw [← inf_add, hs, zero_add]

/-- If a paste agrees with another extension of slightly
larger support on its slots, the residual is on the extra support. -/
lemma Paste.residual (p : Paste o s f X x)
    (he : 0 ≤ e) (hn : Near ((∑ i ∈ s, f i) + e) o y)
    (agree : ∀ i ∈ s, Here (f i) (X i) y) : Near e x y := by
  have xy := (p.near.symm.mono (le_add_of_nonneg_right he)).trans hn
  refine Here.cancels (Here.sum (fun i hi => (p.here i hi).symm.trans (agree i hi)) ?_) he xy
  exact xy.here (.zero_left (add_nonneg
    (Finset.sum_nonneg fun i hi => (agree i hi).nonneg) he))


lemma Paste.total_nonneg (p : Paste o s f X x) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg fun i hi => (p.here i hi).nonneg

lemma Paste.residual_subset [DecidableEq ι] (p : Paste o s f X x)
    (q : Paste o t f X y) (hst : s ⊆ t) :
    Near (∑ i ∈ t \ s, f i) x y :=
  p.residual (Finset.sum_nonneg fun i hi => (q.here i (Finset.sdiff_subset hi)).nonneg)
    (by rw [add_comm, Finset.sum_sdiff hst]; exact q.near)
    fun i hi => q.here i (hst hi)

lemma Paste.glue_union [DecidableEq ι] (p : Paste o s f X x)
    (q : Paste o t f X y) (hst : Disjoint s t)
    (r : Paste o (s ∪ t) f X z) :
    Glue (∑ i ∈ s, f i) (∑ i ∈ t, f i) x y z := by
  have n := r.near
  rw [Finset.sum_union hst] at n
  exact ⟨p.residual q.total_nonneg n fun i hi => r.here i (Finset.mem_union_left _ hi),
    q.residual p.total_nonneg (by rwa [add_comm])
      fun i hi => r.here i (Finset.mem_union_right _ hi)⟩

lemma Paste.glue_sumElim [Fintype ι] [Fintype κ] {g : κ → D} {Z : ι ⊕ κ → M}
    (p : Paste o Finset.univ f (fun i => Z (.inl i)) x)
    (q : Paste o Finset.univ g (fun i => Z (.inr i)) y)
    (r : Paste o Finset.univ (Sum.elim f g) Z z) :
    Glue (∑ i, f i) (∑ i, g i) x y z := by
  have n := r.near
  rw [Fintype.sum_sum_type] at n
  exact ⟨p.residual q.total_nonneg n fun i _ => r.here (.inl i) (Finset.mem_univ _),
    q.residual p.total_nonneg (by rw [add_comm]; exact n)
      fun i _ => r.here (.inr i) (Finset.mem_univ _)⟩


lemma Paste.singleton {i} (hd : 0 ≤ f i) (n : Near (f i) o (X i)) :
    Paste o {i} f X (X i) where
  near := by simpa
  here j hj := by rcases Finset.mem_singleton.mp hj with rfl; exact Here.refl hd _

lemma Paste.residual_one [DecidableEq ι] (p : Paste o s f X x)
    {i} (hi : i ∈ s) (n : Near (f i) o (X i)) :
    Near (∑ j ∈ s.erase i, f j) (X i) x := by
  have h := Paste.residual_subset (Paste.singleton (p.here i hi).nonneg n) p
    (Finset.singleton_subset_iff.mpr hi)
  rwa [Finset.sdiff_singleton_eq_erase] at h

lemma Split.separate_sum {u} (p : Split u f)
    (hs : s ⊆ u) (ht : t ⊆ u) (hst : Disjoint s t) :
    Separate (∑ i ∈ s, f i) (∑ i ∈ t, f i) :=
  Separate.sum (p.mono hs).total fun j hj => (Separate.sum (p.nonneg j (ht hj)) fun i hi =>
    p.apart (ht hj) (hs hi) (by rintro rfl; exact Finset.disjoint_left.mp hst hi hj)).symm

lemma Split.separate_erase [DecidableEq ι] (p : Split s f) {i} (hi : i ∈ s) :
    Separate (f i) (∑ j ∈ s.erase i, f j) :=
  Separate.sum (p.nonneg i hi) fun _ hj =>
    p.apart hi (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm

end OAI.NumberTheory.Langlands.BlochKato.Section
