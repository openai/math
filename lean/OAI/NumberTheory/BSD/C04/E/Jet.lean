module
public import OAI.NumberTheory.BSD.C04.Layout
public import OAI.NumberTheory.BSD.C02.Tape.Table
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs

/-!
# Tensor product jet matrices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04
open C02

variable {s : Scale} {X : Coord s} {ι : Type} [Fintype ι] {a : ι → ℝ}

/-- The tensor product jet matrix. For generic calculations one can always
use the default prime; for local calculations we use the prime in question.
In particular we do not require a determinant-unit property anywhere except
at one given prime. -/
def Layout.jet (l : Layout X a) (E : Geo) (K : NF) (P : ι → Pt)
    (p : Nat.Primes := ⟨2, Nat.prime_two⟩) : Tbl X X ℂ :=
  fun n ↦ l.prod n fun i ↦ AG.jetMat E (l.d n i) K.field (P i) p

end OAI.NumberTheory.BSD.C04
