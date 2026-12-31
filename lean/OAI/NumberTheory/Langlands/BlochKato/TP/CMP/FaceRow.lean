module

public import OAI.GroupTheory.Langlands.GC.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell

/-!
# Ordered rows on faces

Translate homogeneous cochain evaluations to the face indexing convention.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
noncomputable section

open GroupTheory.Langlands.GC (Row)
open Finset

variable {X Y : Type}

def rowHead (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.min' h else 0

lemma rowHead_eq {s : Finset ℕ} {i}
    (hi : i ∈ s) (small : ∀ j ∈ s, i ≤ j) : rowHead s = i := by
  have m : s.Nonempty := ⟨_,hi⟩
  rw [rowHead, dite_eq_left m]
  exact (min'_le s i hi).antisymm (small _ (min'_mem s m))

/-- Read on s in increasing order. Use with n = s.card. -/
def faceRow : (n : ℕ) → (s : Finset ℕ) → (ℕ → X) → Row X n
  | 0, _, _ => ()
  | n+1, s, g => (g (rowHead s), faceRow n (s.erase (rowHead s)) g)

lemma faceRow_succ {s : Finset ℕ} {i}
    (hi : i ∈ s) (small : ∀ j ∈ s, i ≤ j) (n) (g : ℕ → X) :
    faceRow (n+1) s g = (g i, faceRow n (s.erase i) g) := by
  rw [faceRow, rowHead_eq hi small]

lemma continuous_faceRow [TopologicalSpace X] (n) (s) :
    Continuous (fun g : ℕ → X => faceRow n s g) := by
  induction n generalizing s with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_apply (rowHead s)).prodMk (ih _)

lemma faceRow_map (f : X → Y) (n s) (g : ℕ → X) :
    Row.map f (faceRow n s g) = faceRow n s (fun i => f (g i)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [faceRow, faceRow, Row.map_cons, ih]

lemma faceRow_congr {n} {s : Finset ℕ} (hs : s.card = n)
    {g g' : ℕ → X} (e : ∀ i ∈ s, g i = g' i) :
    faceRow n s g = faceRow n s g' := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let i := rowHead s
    have hi : i ∈ s := by
      have sn : s.Nonempty := card_pos.mp (by rw [hs]; omega)
      simp [i,rowHead,sn,min'_mem]
    exact Prod.ext (e i hi) (ih (s := s.erase i)
      (by rw [card_erase_of_mem hi, hs]; omega)
      (fun _ hj => e _ (mem_of_mem_erase hj)))

lemma faceRow_singleton (i) (g : ℕ → X) :
    faceRow 1 {i} g = (g i,()) := by
  rw [faceRow_succ (mem_singleton_self i) (by simp)]

lemma faceRow_pair {i j} (ij : i < j) (g : ℕ → X) :
    faceRow 2 {i,j} g = (g i,g j,()) := by
  rw [faceRow_succ (mem_insert_self i _) (by simp [ij.le])]
  rw [erase_insert (by simpa using ij.ne), faceRow_singleton]

lemma faceRow_triple {i j k} (ij : i < j) (jk : j < k) (g : ℕ → X) :
    faceRow 3 {i,j,k} g = (g i,g j,g k,()) := by
  rw [faceRow_succ (mem_insert_self i _) (by simp [ij.le,(ij.trans jk).le])]
  rw [erase_insert (by simp [ij.ne,(ij.trans jk).ne]), faceRow_pair jk]

lemma faceRow_cob [AddCommGroup Y] {n} (f : Row X n → Y)
    {s : Finset ℕ} (hs : s.card = n+1) (g : ℕ → X) :
    Row.cob f (faceRow (n+1) s g) =
      ∑ i ∈ s, Cell.sign s i • f (faceRow n (s.erase i) g) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    simp [Cell.sign,filter_singleton,Row.cob,faceRow]
  | succ n ih =>
    have sn : s.Nonempty := card_pos.mp (by rw [hs]; omega)
    let i := s.min' sn
    have hi : i ∈ s := min'_mem _ _
    have small (j) (hj : j ∈ s) : i ≤ j := min'_le s j hj
    have sig : Cell.sign s i = 1 := by
      have e : {j ∈ s | j < i} = (∅ : Finset ℕ) := by
        ext j
        simp only [mem_filter, notMem_empty, iff_false]
        exact fun h => h.2.not_ge (small _ h.1)
      simp [Cell.sign,e]

    rw [faceRow_succ hi small, Row.cob_succ,
      ih _ (by rw [card_erase_of_mem hi, hs]; omega), sub_eq_add_neg, ← sum_neg_distrib]
    rw [← add_sum_erase _ (fun j => Cell.sign s j • f (faceRow _ (s.erase j) g)) hi,
      sig, one_smul]
    apply congrArg (_ + ·)
    refine sum_congr rfl (fun j hj => ?_)
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have lt := (small j m).lt_of_ne ne.symm
    have ie : i ∈ s.erase j := mem_erase.mpr ⟨ne.symm,hi⟩
    rw [Cell.sign_erase_of_lt hi lt, neg_smul, neg_neg,
      faceRow_succ ie (fun _ hm => small _ (mem_of_mem_erase hm)),
      erase_right_comm]

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
