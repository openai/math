module

public import OAI.NumberTheory.Langlands.FlagChain

/-! Flatten a two-level finite chain. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FlagChain

variable {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ}
  (G : FlagChain L n) {m : Fin n → ℕ} (D : ∀ i, FlagChain (G.Cell i) (m i))

namespace Flatten

def offset (m : Fin n → ℕ) (i : Fin (n+1)) :=
  ∑ j : Fin i, m (Fin.castLE (Nat.lt_succ_iff.mp i.2) j)

lemma offset_step (i : Fin n) :
    offset m i.succ = offset m i.castSucc + m i :=
  Fin.sum_univ_castSucc _

lemma offset_zero : offset m 0 = 0 :=
  Fin.sum_univ_zero _

lemma offset_last : offset m (Fin.last n) = ∑ i, m i := rfl

lemma offset_le (i) : offset m i ≤ ∑ i, m i := by
  have : Monotone (offset m) := by
    rw [Fin.monotone_iff_le_succ]
    intro i; rw [offset_step]; exact Nat.le_add_right _ _
  exact this (Fin.le_last _)

lemma offset_finSigma (i : Fin n) (j : Fin (m i)) :
    ((finSigmaFinEquiv (n := m) ⟨i,j⟩).val) = offset m i.castSucc + j :=
  finSigmaFinEquiv_apply _

def walk : ℕ → L
  | 0 => ⊥
  | k+1 =>
    if h : k < ∑ i, m i then
      let ij := (finSigmaFinEquiv (n := m)).symm ⟨k,h⟩
      ((D ij.1).hi ij.2).val
    else ⊤

lemma through (i : Fin n) (h : walk G D (offset m i.castSucc) = G.lo i)
    (j : Fin (m i+1)) :
    walk G D (offset m i.castSucc + j) = ((D i).cut j).val := by
  induction j using Fin.cases with
  | zero =>
    rw [Fin.val_zero, add_zero, h, cut_zero]
    rfl
  | succ j =>
    rw [Fin.val_succ, ←add_assoc, ←offset_finSigma, walk, dite_eq_left (Fin.isLt _)]
    exact congrArg (fun ij : (k : Fin n) × Fin (m k) => ((D ij.1).hi ij.2).val)
      (finSigmaFinEquiv.symm_apply_apply ⟨i,j⟩)

lemma walk_offset (i : Fin (n+1)) :
    walk G D (offset m i) = G.cut i := by
  induction i using Fin.induction with
  | zero => rw [offset_zero,walk,cut_zero]
  | succ i ih =>
    have h := through G D i ih (Fin.last _)
    rw [offset_step]
    rwa [Fin.val_last, cut_last] at h

lemma walk_add (i : Fin n) (j : Fin (m i+1)) :
    walk G D (offset m i.castSucc + j) = ((D i).cut j).val :=
  through G D i (walk_offset ..) j

end Flatten

open Flatten

/-- Concatenate chains in the cells of a chain. -/
def flatten : FlagChain L (∑ i, m i) where
  cut k := walk G D k
  cut_zero := by rw [Fin.val_zero,walk]
  cut_last := by rw [Fin.val_last, ←offset_last, walk_offset, cut_last]
  mono := by
    rw [Fin.monotone_iff_le_succ]
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finSigmaFinEquiv.surjective k
    rw [Fin.val_castSucc, Fin.val_succ, offset_finSigma,
      add_assoc, ←Fin.val_succ, ←Fin.val_castSucc, walk_add G D i j.castSucc, walk_add G D i j.succ]
    exact (D i).le j

@[simp] lemma flatten_lo (i) (j : Fin (m i)) :
    (G.flatten D).lo (finSigmaFinEquiv ⟨i,j⟩) = ((D i).lo j).val := by
  simp only [flatten, lo, Fin.val_castSucc]
  rw [offset_finSigma]
  exact walk_add G D i j.castSucc

@[simp] lemma flatten_hi (i) (j : Fin (m i)) :
    (G.flatten D).hi (finSigmaFinEquiv ⟨i,j⟩) = ((D i).hi j).val := by
  simp only [flatten, hi, Fin.val_succ]
  rw [offset_finSigma, add_assoc]
  exact walk_add G D i j.succ

lemma flatten_sub : Set.range G.cut ⊆ Set.range (G.flatten D).cut := by
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨offset m i, Nat.lt_succ_iff.mpr (offset_le i)⟩, walk_offset ..⟩

lemma flatten_all {P : L → Prop} (hb : P ⊥)
    (h : ∀ i j, P ((D i).cut j).val) (k) :
    P ((G.flatten D).cut k) := by
  induction k using Fin.cases with
  | zero => rwa [cut_zero]
  | succ k =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finSigmaFinEquiv.surjective k
    change P ((G.flatten D).hi _)
    rw [flatten_hi]
    exact h _ _


@[simp] lemma flatten_mass [Ranked L] (i) (j : Fin (m i)) :
    (G.flatten D).mass (finSigmaFinEquiv ⟨i,j⟩) = (D i).mass j := by
  rw [mass, flatten_hi, flatten_lo, mass, RankIcc.rk_eq, RankIcc.rk_eq,
    sub_sub_sub_cancel_right]

lemma sum_finSigma {A : Type*} [AddCommMonoid A] (f : Fin (∑ i, m i) → A) :
    ∑ k, f k = ∑ i, ∑ j, f (finSigmaFinEquiv ⟨i,j⟩) := by
  rw [←finSigmaFinEquiv.sum_comp f, Fintype.sum_sigma]

end OAI.NumberTheory.Langlands.FlagChain
