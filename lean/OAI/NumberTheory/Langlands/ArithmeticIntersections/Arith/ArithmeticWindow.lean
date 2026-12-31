module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp
public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.PPLengthBasic

/-!
# Arithmetic array window

The rank PP destination of a finite-window observation on bundle arrays.
Length in (unnormalized) place window units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Packet

variable {R : Arith} {a b : ℝ} {D : Mat}

namespace Place

variable (v : R.Place)

/-- Array window destination; on shape D the predicates are that reduction's
subobjects. -/
def pane (a b : ℝ) (X : R.Bundle) : RankPP Mat ℝ where
  toPP := (v.redPP a b).pull X.arrays
  len := (v.redLen a b).pull X.arrays
  strict := (v.redLen_strict a b).pull _

/-- Read a window predicate on bundle reduction. -/
def paneRead {X : R.Bundle} :
    (v.pane a b X).pred D ≃o (v.redPP a b).pred (X.arrays D) :=
  OrderIso.refl _

theorem pane_len {X : R.Bundle} (p : (v.pane a b X).pred D) :
    (v.pane a b X).len p = v.redLen a b (v.paneRead p) := rfl

end Place

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good]

/-- Window at one place on a bundle's normalized arrays.
Destination rank unnormalized; for rank-one bundles observation scale = duration. -/
def arrayWindow (a b : ℝ) (X : R.Bundle) (hX : 0 < X.rank) :
    (X.unitPP hX).Window where
  dst := v.pane a b X
  sp {D} p := s.ppSp a b (X := X.arrays D) p
  sp_bot := s.ppSp_bot _ _
  sp_top := s.ppSp_top _ _
  inc f := (s.spMap a b).inc (X.arrays.map f)
  scale := width a b * X.rank
  nonneg := mul_nonneg (le_max_right ..) hX.le
  len {D} p := by
    refine (s.redLen_ppSp a b (A := X.arrays D) p).trans ?_
    rw [mul_assoc, X.unitPP_len, mul_div_cancel₀ _ hX.ne']
    rfl

theorem arrayWindow_sp {X : R.Bundle} (hX : 0 < X.rank) (p : (X.unitPP hX).pred D) :
    v.paneRead (X := X) (D := D) ((s.arrayWindow a b X hX).sp p) =
      s.ppSp a b (X := X.arrays D) p := rfl

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
