module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs

/-!
# Fine errors at p

As in the simultaneous Lie approximation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

variable {p : Nat.Primes} (O : Ops p) {I : Type*} (n : I → ℕ) {a b : I → Type}
  [∀ i, Finite (a i)] [∀ i, Finite (b i)]

/-- Integral; negligible length of image modulo p^(n²). -/
structure Badge (X : ∀ i, Matrix (a i) (b i) O.F) : Prop where
  fi (i) : O.FI (X i)
  small : Negligible n (fun i => O.len (X i) (n i ^ 2))

/-- After fixed scaling, integral with negligible length of image modulo p^(n²). -/
def Brief (X : ∀ i, Matrix (a i) (b i) O.F) : Prop :=
  ∃ d : ℕ, 0 < d ∧ O.Badge n (fun i => d • X i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
