module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.SetLike.Basic

/-!
# Cofinite set of primes
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A cofinite set of rational primes (the "good primes"). -/
structure GoodSet where
  carrier : Set Nat.Primes
  cofinite : carrierᶜ.Finite

namespace GoodSet

instance : SetLike GoodSet Nat.Primes where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[ext] lemma ext {s t : GoodSet} (h : ∀ p : Nat.Primes, p ∈ s ↔ p ∈ t) : s = t :=
  SetLike.ext h

instance : PartialOrder GoodSet := .ofSetLike GoodSet Nat.Primes

lemma mem_cofinite (s : GoodSet) : (s : Set Nat.Primes) ∈ Filter.cofinite := s.cofinite

lemma eventually_mem (s : GoodSet) : ∀ᶠ p in Filter.cofinite, p ∈ s := s.cofinite

lemma infinite (s : GoodSet) : (s : Set Nat.Primes).Infinite := by
  change s.carrier.Infinite
  simpa using s.cofinite.infinite_compl

instance (s : GoodSet) : Infinite s := s.infinite.to_subtype

lemma exists_mem (s : GoodSet) : ∃ p : Nat.Primes, p ∈ s := s.infinite.nonempty

lemma exists_mem_ne (s : GoodSet) (p : Nat.Primes) : ∃ q : Nat.Primes, q ∈ s ∧ q ≠ p :=
  (s.eventually_mem.and (Filter.eventually_cofinite_ne p)).exists

lemma exists_pair (s : GoodSet) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q :=
  let ⟨p,hp⟩ := s.exists_mem
  let ⟨q,hq,h⟩ := s.exists_mem_ne p
  ⟨p,hp,q,hq,h.symm⟩

instance : OrderTop GoodSet where
  top := ⟨Set.univ, by simp⟩
  le_top _ := Set.subset_univ _

@[simp] lemma mem_top (p : Nat.Primes) : p ∈ (⊤ : GoodSet) := trivial

instance : Inhabited GoodSet := ⟨⊤⟩

instance : SemilatticeInf GoodSet where
  inf s t := ⟨s ∩ (t : Set Nat.Primes), Filter.inter_mem s.mem_cofinite t.mem_cofinite⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] lemma mem_inf {s t : GoodSet} {p : Nat.Primes} : p ∈ s ⊓ t ↔ p ∈ s ∧ p ∈ t := Iff.rfl

@[simp] lemma mem_mk {s : Set Nat.Primes} {h} {p : Nat.Primes} :
    p ∈ (⟨s,h⟩ : GoodSet) ↔ p ∈ s := Iff.rfl

end GoodSet
end OAI.NumberTheory.BSD.RADCOM
