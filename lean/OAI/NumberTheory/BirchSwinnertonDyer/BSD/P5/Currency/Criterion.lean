module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Simultaneous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TankAPI

/-!
# Criteria and uniform cohomological degree for simultaneous closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open Common P4 Invariant Relative OpenPort P3 Germ
open scoped TensorProduct

open Delta Joint
variable {S T : Finset Nat.Primes} {X : Primary} {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)}
  {E : Euler Nat.Primes} {σ : ℝ} {B : Basin} (d : Datum B)

/-- Disk cohomology. -/
abbrev H (hs : Guarded S) (hx : Entry S X) (i : Precision.Index) (D : Disk) (n : ℤ) :=
  diskObj i D (d.folio hs hx) n

/-- No local zeros at newly opened primes. -/
def Clear (E : Euler Nat.Primes) (S T : Finset Nat.Primes) (D : Disk) : Prop :=
  ∀ p ∈ T, p ∉ S → ∀ z ∈ D.set, E.D p z ≠ 0

namespace License
variable (l : License S X E σ) (e : S ⊆ T) (i : Precision.Index) (D : Disk)

/-- Criterion for quasi-isomorphism on simultaneous closure. See
ClosureStep also for sequence and isomorphisms outside degree 2. -/
theorem close :
    (∀ n, IsIso ((closure d S l.guarded T (l.guarded.subset e) e i D).close ⟨X,l.entry⟩ n)) ↔
      d.degree = 0 ∨ Clear E S T D := by
  let s := closure d S l.guarded T (l.guarded.subset e) e i D
  constructor
  · intro g
    by_cases h : d.degree = 0
    · exact .inl h
    · exact .inr fun p hp hn =>
        ((l.test d p hn i D).mp ((s.close_iso_iff _ _).mp (g 2) ⟨p,hp,hn⟩)).resolve_left h
  · intro h n
    rcases eq_or_ne n 2 with rfl | hn
    · exact (s.close_iso_iff _ _).mpr fun q =>
        (l.test d _ q.notMem i D).mpr (h.imp_right fun g => g _ q.mem q.notMem)
    · exact s.close_iso _ _ hn

/-- Criterion for vanishing at enlarged puncture set. -/
theorem vanish :
    (∀ n, IsZero (H d (l.guarded.subset e) (l.entry.subset e) i D n)) ↔
      (d.degree = 0 ∨ Clear E S T D) ∧
      ∀ n, IsZero (H d l.guarded l.entry i D n) := by
  let s := closure d S l.guarded T (l.guarded.subset e) e i D
  rw [← close d l e i D, ← forall_and]
  refine forall_congr' fun n => (s.vanish_iff ⟨X,l.entry⟩ n).trans ?_
  rw [s.close_iso_iff, and_comm]

end License

/-- Outside degree 2, vanishing passes up or down on enlargement. -/
theorem higher (hs : Guarded S) (hx : Entry S X) (e : S ⊆ T)
    (i : Precision.Index) (D : Disk) {n : ℤ} (hn : n ≠ 2) :
    IsZero (H d (hs.subset e) (hx.subset e) i D n) ↔ IsZero (H d hs hx i D n) := by
  let s := closure d S hs T (hs.subset e) e i D
  have := s.close_iso ⟨X,hx⟩ _ hn
  exact (asIso (s.close ⟨X,hx⟩ n)).isZero_iff

theorem uniform_degree :
    ∃ k : ℤ, 3 ≤ k ∧
      ∀ {B : Basin} (d : Datum B) {S T : Finset Nat.Primes} {X : Primary}
        (hs : Guarded S) (hx : Entry S X) (e : S ⊆ T)
        (i : Precision.Index) (D : Disk) (n : ℤ),
        (n ≤ 1 ∨ k ≤ n) → IsZero (H d (hs.subset e) (hx.subset e) i D n) := by
  obtain ⟨k,hk⟩ := P6.typical_acyclic
  refine ⟨max 3 k, le_max_left .., ?_⟩
  intro B d S T X hs hx e i D n hn
  rcases hn with h|h
  · exact analytic_vanish _ _ _ _ _ _ _ h
  · rw [higher d hs hx e i D (by omega)]
    obtain ⟨_,_,hS⟩ := (hk B S hs ⟨X,hx⟩).2
    exact (hS d i D).1 n (.inr ((le_max_right ..).trans h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency
