module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rect
public import Mathlib.Data.Int.Interval


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R} {n : ℕ}

namespace PathShape

variable (p : PathShape I n)

def supports : Fin (n+1) → Set I × Set I :=
  Fin.induction (∅, ∅) (fun i x =>
    let y := x.2 ∪ (p.a i).s
    (y,y ∪ (p.v i.succ).s))

/-- Past support at vertex: intermediate vertices and all
auxiliaries up to there. -/
def past (i) := (p.supports i).1
def env (i) := (p.supports i).2

lemma count (i) : (p.past i).Countable ∧ (p.env i).Countable := by
  induction i using Fin.induction with
  | zero => exact ⟨Set.countable_empty,Set.countable_empty⟩
  | succ i ih =>
    have c := ih.2.union (p.a i).countable
    exact ⟨c,c.union (p.v i.succ).countable⟩

lemma active {i} (h : 0 < i) :
    (p.past i).Infinite ∧ p.env i = p.past i ∪ (p.v i).s := by
  cases i using Fin.cases with
  | zero => exact (lt_irrefl _ h).elim
  | succ i => exact ⟨(p.a i).infinite.mono Set.subset_union_right,rfl⟩

lemma off_v (i j) (h : j=0 ∨ i < j) : Disjoint (p.v j).s (p.env i) := by
  induction i using Fin.induction with
  | zero => simp [env,supports]
  | succ i ih =>
    exact ((ih (h.imp_right (lt_trans Fin.castSucc_lt_succ))).union_right (p.va ..)).union_right
      (p.vv (h.elim (fun e => by subst j; exact (Fin.succ_ne_zero _).symm) (fun lt => lt.ne')))

lemma right (i : Fin n) : Disjoint (p.past i.succ) (p.v i.succ).s :=
  ((p.off_v _ _ (.inr Fin.castSucc_lt_succ)).union_right (p.va ..)).symm

lemma off_a (i) (j : Fin n) (h : i ≤ j.castSucc) : Disjoint (p.a j).s (p.env i) := by
  induction i using Fin.induction with
  | zero => simp [env,supports]
  | succ i ih =>
    have lt : i < j := h
    exact ((ih (Fin.castSucc_lt_succ.le.trans h)).union_right (p.aa lt.ne')).union_right
      (p.va ..).symm

end PathShape

def chainLength (d : ℤ → ℕ) (m : ℤ) := ∑ j ∈ Finset.Ico 0 m, d j

lemma chainLength_zero (d) : chainLength d 0 = 0 := by simp [chainLength]

lemma chainLength_step (d) (k : ℤ) (hk : 0 ≤ k) :
    chainLength d (k+1) = chainLength d k + d k := by
  unfold chainLength
  have e : Finset.Ico 0 (k+1) = insert k (Finset.Ico 0 k) := by
    ext
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [e,Finset.sum_insert (by simp),add_comm]

lemma chainLength_mono (d) : Monotone (chainLength d) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

namespace Series

variable (S : Series σ)

def composite (p : PathSpine I n) (i) : S.Move (p.v 0) (p.v i) :=
  Fin.induction (𝟙 _) (fun j T => T.trans (S.hop _ _ (p.vv_succ j))) i

abbrev comparison (p : PathSpine I n) :=
  S.composite p (Fin.last n)

/-- Same definition as for System (definitional equality). -/
def Vanishes (j : ℤ) (p : PathShape I n) : Prop :=
  ∀ (M : ∀ i, σ.Mod (p.v i).s)
    (L : ∀ i : Fin n, σ.Link (p.v i.castSucc) (p.a i) (p.v i.succ)
      (M i.castSucc) (M i.succ))
    (z : ∀ i, (S.H (C := AddCommGrpCat) (p.v i) j).obj (M i)),
    (∀ i : Fin n, S.linkH (L i) (p.vv_succ i) j (z i.castSucc) = z i.succ) →
    z (Fin.last n) = 0

def Bound (j : ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ n ≥ d, ∀ p : PathShape I n, S.Vanishes j p

/-- Path hypothesis up to but excluding m (a positive endpoint). -/
def Bounds (d : ℤ → ℕ) (m : ℤ) : Prop :=
  0 < m ∧ ∀ j, 0 ≤ j → j < m → S.Bound j (d j)

lemma Bounds.pos {S} {d m} (h : Bounds (σ := σ) S d m) :
    0 < Fin.last (chainLength d m) := by
  have one : 0 < chainLength d (0+1) := by
    rw [chainLength_step _ _ le_rfl,chainLength_zero,zero_add]
    exact (h.2 0 le_rfl h.1).1
  exact one.trans_le (chainLength_mono _ (Int.add_one_le_iff.mpr h.1))

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
