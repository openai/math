module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportArray

/-!
# Allowing empty arrays of tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

/-- To handle all arities including the empty one. -/
structure VoidTape (T : ETape P L) : Prop where
  mult : T.mult = 0
  tape (w) : IsZeroA (T.T w).obj
  tapeG (w) : IsZeroA (T.T w).gen
  slot (X w) : IsZeroA (T.S X w).obj
  slotG (X w) : IsZeroA (T.S X w).gen

/-- A valid tape, or a zero one (same bandwidth constraints and places). -/
structure Fit (T : ETape P L) : Prop where
  pos : 0 < L
  short : L ≤ 0.54
  places : P.Valid
  cases : T.Valid ∨ VoidTape T

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid.fit (h : T.Valid) : Fit T :=
  ⟨h.pos,h.short,h.places,.inl h⟩

theorem Fit.valid (h : Fit T) (m : 0 < T.mult) : T.Valid :=
  h.cases.resolve_right fun e => (ne_of_gt m) e.mult

abbrev Fits (T : ETape P L) := ∀ k, Fit (T.array k)

end OAI.NumberTheory.Langlands.GaloisReciprocity
