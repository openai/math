module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakRing
public import Mathlib.RingTheory.FiniteType

/-!
# Weak completion: notation and test rings

We use the absolute weak completion over ℤ from the seed MW library.
Elements admit digit representatives of at most linear degree growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

abbrev WC (p : ℕ) (A : Type) [CommRing A] :=
  WeaklyComplete p (⊥ : Subring A)

abbrev DaggerRing (p : ℕ) (A : Type) [CommRing A] :=
  Weak p (⊥ : Subring A)

/-- Weakly complete tests (char p or p-torsion free). -/
structure WTest (p : ℕ) (A : Type) [CommRing A] : Prop where
  wc : WC p A
  regular : (p : A) = 0 ∨ IsRegular (p : A)

/-- Quotient of the weak completion of a finite type ℤ-algebra. -/
def DagFinite (p : ℕ) (A : Type) [CommRing A] : Prop :=
  ∃ (B : Type) (_ : CommRing B), Algebra.FiniteType ℤ B ∧
    ∃ f : DaggerRing p B →+* A, Function.Surjective f

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
