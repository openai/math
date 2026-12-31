module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place

/-!
# Maps carrying places, allowing re-indexing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace TMap

/-- Matching paths for a pair of places, allowing matched times related via `r`. -/
structure Reshape (m : TMap R S) (r : ℝ → ℝ → Prop) (v : Place R) (w : Place S) : Prop where
  zero : r 0 0
  add : ∀ ⦃a b a' b'⦄, r a a' → r b b' → r (a+b) (a'+b')
  le : ∀ ⦃a b a' b'⦄, r a a' → r b b' → (a ≤ b ↔ a' ≤ b')
  path : ∀ ⦃a a'⦄, r a a' → (m.form (v.path a)).reframe m.tg.unit.symm = w.path a'

/- Total primitives. Mirror formulas of lower-import
`OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap` with re-indexing;
this way the old operations are obtained definitionally, without changing their module. -/

variable (m : TMap R S) (v : Place R) (w : Place S)

open Classical

def lineHomAt (a a' : ℝ) : Mor (m.c (v.line a)) (w.line a') :=
  if h : (m.bundle (v.lineBundle a)).Integral (w.lineBundle a') m.tg.unit.inv then
    h.choose
  else 0

def lineInvAt (a a' : ℝ) : Mor (w.line a') (m.c (v.line a)) :=
  if h : (w.lineBundle a').Integral (m.bundle (v.lineBundle a)) m.tg.unit.hom then
    h.choose
  else 0

def windowHomAt (a b a' b' : ℝ) : Mor (m.c (v.window a b)) (w.window a' b') :=
  if h : ∃ f, m.c.map (v.windowProj a b) ≫ₐ f =
      m.lineHomAt v w b b' ≫ₐ w.windowProj a' b' then h.choose else 0

def windowInvAt (a b a' b' : ℝ) : Mor (w.window a' b') (m.c (v.window a b)) :=
  if h : ∃ f, w.windowProj a' b' ≫ₐ f =
      m.lineInvAt v w b b' ≫ₐ m.c.map (v.windowProj a b) then h.choose else 0

def reduceHomAt (a b a' b' : ℝ) (X : R.C) :
    Mor (m.c (v.reduce a b X)) (w.reduce a' b' (m.c X)) :=
  (m.tc.mul ..).inv ≫ₐ m.c X ◁ₐ m.windowHomAt v w a b a' b'

def reduceInvAt (a b a' b' : ℝ) (X : R.C) :
    Mor (w.reduce a' b' (m.c X)) (m.c (v.reduce a b X)) :=
  m.c X ◁ₐ m.windowInvAt v w a b a' b' ≫ₐ (m.tc.mul ..).hom

def shiftHomAt (a a' : ℝ) (X : R.C) :
    Mor (m.c (v.shift a X)) (w.shift a' (m.c X)) :=
  (m.tc.mul ..).inv ≫ₐ m.c X ◁ₐ m.lineHomAt v w a a'

def shiftInvAt (a a' : ℝ) (X : R.C) :
    Mor (w.shift a' (m.c X)) (m.c (v.shift a X)) :=
  m.c X ◁ₐ m.lineInvAt v w a a' ≫ₐ (m.tc.mul ..).hom

end TMap

lemma Map.reshape (m : Map R S) {v : Place R} {w : Place S} (h : m.place v = w) :
    m.Reshape Eq v w where
  zero := rfl
  add _ _ _ _ := congrArg₂ _
  le := by intros; subst_vars; rfl
  path := by intros; subst_vars; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
