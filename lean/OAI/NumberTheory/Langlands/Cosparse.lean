module

public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
public import Mathlib.Order.Filter.Cofinite
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.PrimeSummable

/-! # The cosparse filter on primes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Set

/-- Ignore a sparse set of primes. -/
def cosparse : Filter Nat.Primes where
  sets := {s | IsSparse sᶜ}
  univ_sets := by simpa using isSparse_of_finite finite_empty
  sets_of_superset := by exact fun h h' => IsSparse.mono h (compl_subset_compl.mpr h')
  inter_sets := by
    intro s t hs ht
    rw [mem_ofPred, compl_inter]
    exact IsSparse.union hs ht

lemma mem_cosparse {s : Set Nat.Primes} : s ∈ cosparse ↔ IsSparse sᶜ := Iff.rfl

lemma cosparse_le_cofinite : cosparse ≤ cofinite := fun _ => isSparse_of_finite

instance : cosparse.NeBot := by
  constructor
  intro h
  have : ∅ ∈ cosparse := by rw [h]; trivial
  rw [mem_cosparse, compl_empty] at this
  exact not_isSparse_univ this

end OAI.NumberTheory.Langlands
