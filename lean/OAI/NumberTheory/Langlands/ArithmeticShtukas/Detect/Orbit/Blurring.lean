module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Averaging over color permutations

P4, pins
(`law:pins`, end of proof) use permutation averages over
the permutations of the finite color set taking a specified color to zero.

Here we form such averages of observed readings.
We would like to say the choice of color doesn't matter in the
limit. `Blurs` says this in the mass-bound sense:
differences within each finite family tend uniformly to zero,
relative to the given mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit

open Equiv Finset Filter
open scoped BigOperators

variable {n : ℕ}

def caucus (i : Fin n) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => (σ i).val = 0

lemma caucus_nonempty (i : Fin n) : (caucus i).Nonempty := by
  refine ⟨swap i ⟨0, Fin.pos i⟩, ?_⟩
  simp [caucus]

abbrev national (n : ℕ) : Perm (Fin n) →* Perm ℕ :=
  Perm.viaEmbeddingHom ⟨Fin.val, Fin.val_injective⟩

lemma national_at (σ) (i : Fin n) : national n σ i.val = (σ i).val :=
  Perm.viaEmbedding_apply _ _ _

def vote (f : Perm ℕ → ℝ) (i : Fin n) : ℝ :=
  𝔼 σ ∈ caucus i, f (national n σ)

variable {X : Type}

def Blurs (m : X → ℝ) (f : Perm ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (i j : Fin n) x,
    vote (fun σ => f σ x) i - vote (fun σ => f σ x) j ≤ ε * m x

lemma vote_twist {f g : Perm ℕ → ℝ} (i : Fin n) (τ : Perm (Fin n))
    (h : ∀ σ, f σ = g (σ * national n τ)) :
    vote f (τ i) = vote g i := by
  refine expect_equiv (Equiv.mulRight τ) ?_ ?_
  · intro σ
    change _ ↔ σ * τ ∈ _
    simp [caucus]
  · intro σ _
    change _ = g (national n (σ * τ))
    rw [map_mul, h]

lemma Blurs.prevents {m : X → ℝ} {f : Perm ℕ → X → ℝ}
    (h : Blurs m f) (x : X) (c : ℝ) (hc : 0 < c) :
    ¬∀ i j : Perm ℕ, i 0 = 0 → j 0 ≠ 0 → c ≤ f i x - f j x := by
  intro gap
  obtain ⟨ε, εp, εc⟩ : ∃ ε, 0 < ε ∧ ε * m x < c := by
    by_cases p : 0 < m x
    · obtain ⟨ε, he⟩ := exists_between (div_pos hc p)
      exact ⟨ε, he.1, (lt_div_iff₀ p).mp he.2⟩
    · exact ⟨1, one_pos, (one_mul _).trans_lt ((not_lt.mp p).trans_lt hc)⟩
  obtain ⟨n, v, l⟩ := ((h ε εp).and (eventually_gt_atTop 1)).exists
  let i : Fin n := ⟨0, Nat.zero_lt_one.trans l⟩
  let j : Fin n := ⟨1, l⟩
  apply (not_le_of_gt ((v i j x).trans_lt εc))
  rw [le_sub_iff_add_le]
  apply le_expect (caucus_nonempty i)
  intro σ hs
  rw [add_comm, ← le_sub_iff_add_le]
  apply expect_le (caucus_nonempty j)
  intro τ ht
  rw [le_sub_comm]
  apply gap
  · exact (national_at _ i).trans (mem_filter.mp hs).2
  · intro h0
    have : 0 = (1 : ℕ) := (national n τ).injective
      (h0.trans ((national_at _ j).trans (mem_filter.mp ht).2).symm)
    contradiction

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
