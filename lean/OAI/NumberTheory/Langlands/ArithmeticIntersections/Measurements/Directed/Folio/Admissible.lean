module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Admissible generic port flags

`measurements:def:port-flags`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith} [Compatible R] {W : Set R.Place} {x : R.Bundle}

/-- Slice V/U: object in global category, image of the
sat V→x/sat U composite (used on nested cuts U≤V). -/
abbrev shard (x : R.Bundle) (U V : x.Cut) : R.C :=
  ((x.sat V).incl ≫ₐ (x.sat U).proj).range.obj

def Sheltered (R : Arith) (Y : R.C) : Prop :=
  ∃ y : R.Bundle, y.BoundedSlopes ∧ Nonempty (IsoA y.obj Y)

/-- Finite rational flag with bounded-slope slices.
`U` presents a rational filtration in the high-score-first order;
`covers` allows tied scores. Only tested up to n. -/
structure Stocks (F : Badge x) (n : ℕ) (U : ℕ → x.Cut) : Prop where
  bounded : F.Bounded
  rational (i) : i ≤ n → x.Rational (U i)
  bot : U 0 = ⊥
  top : U n = ⊤
  chain (i) : i < n → U i ≤ U (i+1)
  slices (i) : i < n → Sheltered R (shard x (U i) (U (i+1)))
  covers (s) : ∃ i ≤ n, F.ge s = U i

def Admissible (F : Badge x) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (G : Badge x) (n : ℕ) (U : ℕ → x.Cut), Stocks G n U ∧ Near (.refl _) G F ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
