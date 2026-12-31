module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts

/-! # Covering suprema of markings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
open Arith Filter

variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base} {J : Sort*}
    {a : J → ∀ i, Marking (A i)} {b : J → Marking B}

theorem liftsPlace_iSup {d : Passage U (fun i => (A i).R) B.R}
    {p : Nat.Primes} {br : PlaceBridge d (fun i => (A i).prime p) (B.prime p)}
    (h : ∀ j, LiftsPlace br (a j) (b j)) :
    LiftsPlace br (fun i => ⨆ j, a j i) (⨆ j, b j) := by
  intro e s S V hS D x hx
  simp only [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
  obtain ⟨j,hj⟩ := hx
  have l : LiftsPlace br (fun i => ⨆ j, a j i) (b j) := (h j).mono
    (Eventually.of_forall fun i => le_iSup (fun j => a j i) j p)
    le_rfl
  exact l s hS hj

theorem lifts_iSup {r : Base.Relay U A B} (h : ∀ j, Lifts r (a j) (b j)) :
    Lifts r (fun i => ⨆ j, a j i) (⨆ j, b j) :=
  fun p => liftsPlace_iSup fun j => h j p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
