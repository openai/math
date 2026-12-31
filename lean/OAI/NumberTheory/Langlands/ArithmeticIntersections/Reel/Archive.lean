module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Diagram
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Arithmetic literal payload

Choice of ordinary-place central structures and literal diagrams on actual
global bundles, interpreted with bounded local arrows. Part of Paper 1's
simultaneous system. No assumption that this payload is related to any one
specified realization of ordinary coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

variable {R : Arith} {v : R.Place}

/-- Arithmetic literal payload at one prime. -/
structure ReelCase (p : ℕ) [Fact p.Prime] (v : R.Place) where
  [central : v.Central]
  shelf : Shelf p v.L

namespace ReelCase

/-! Central structure not registered globally; use `letI := d.central`. -/

variable {p : ℕ} [Fact p.Prime] (d : ReelCase p v)

/-- Assigned global bundle. -/
abbrev bundle (a : PosReal) (X : Block) : R.Bundle :=
  (d.shelf a).obj X

structure Valid : Prop where
  law : letI := d.central; d.shelf.Law Arith.Bundle.rank v.HasBound
  neutral (a X) : (d.bundle a X).Neutral

end ReelCase

/-- Arithmetic literal payload. -/
abbrev Archive (B : Base) :=
  ∀ p : Nat.Primes, ReelCase p (B.prime p)

def Archive.Valid {B : Base} (A : Archive B) : Prop :=
  ∀ p, (A p).Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
