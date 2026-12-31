module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Algebras of finite expansion

The property "integral over a finite-type subalgebra" will allow us to
develop dimension theory over fields in a way that also applies to
perfections.
-/

@[expose] public section

/-- `S` is integral over a finite-type `R`-subalgebra. -/
def OAI.NumberTheory.Langlands.Algebra.FiniteExpansion (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ s : Set S, s.Finite ∧ ∀ x : S, _root_.IsIntegral (Algebra.adjoin R s) x

open OAI.NumberTheory.Langlands

/-- A ring homomorphism of finite expansion. -/
def OAI.NumberTheory.Langlands.RingHom.FiniteExpansion {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.FiniteExpansion R S

lemma OAI.NumberTheory.Langlands.RingHom.finiteExpansion_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] :
    (algebraMap R S).FiniteExpansion ↔ Algebra.FiniteExpansion R S := by
  unfold FiniteExpansion
  rw [toAlgebra_algebraMap]
