module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPunctures
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import Mathlib.FieldTheory.Separable

/-!
# Existence properties of split logarithmic lattices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

/-- Success constructing a split regular rack for this coefficient. -/
def Done (s : P.Strip) (V : Coeff s.total.H n) (h : P.A[X])
    (K : SplitBundle P.A ι n) : Prop :=
  K.Match s V h ∧
  (∀ dg : Option ι → P.A[X],
    (∀ a, s.ringMap (dg a) = s.total.partialD a (s.ringMap s.poly)) →
      K.Regular s.poly h dg V.grade)

/-- Gauged success. The correction to the adapted basis is filtered
and extends across non-clean punctures. -/
def Equipped (s t : P.Strip) (V : Coeff s.total.H n) : Prop :=
  ∃ (d : s.total.Shrinks t.total) (B : GL n t.total.A) (K : SplitBundle P.A ι n),
    ShiftGE V.grade V.grade 0 B.val ∧
    Done s (V.basisChange (GeneralLinearGroup.map d.incl.ψ B)) t.poly K

/-- Achievable on shrunk bases. -/
def Achievable (s t : P.Strip) (V : Coeff s.total.H n) : Prop :=
  ∃ (Q : Plain E ι) (a : Q.Shrinks P),
    ∀ (R : Plain E ι) (b : R.Shrinks Q)
      (f : Pass (s.shrink (b.trans a)).total.H s.total.H),
      f.toHom = (s.shrink_total (b.trans a)).incl →
      Equipped (s.shrink (b.trans a)) (t.shrink (b.trans a)) (V.pull f)

class Kit : Prop where
  central {E : IntermediateField ℚ ℂ} {ι n : Type}
    [FiniteDimensional ℚ E] [Finite ι] [DecidableEq n] [Fintype n]
    {P : Plain E ι}
    (s t : P.Strip) (V : Coeff s.total.H n) (δ : n → ℤ)
    (good : V.Good)
    (mon : s.poly.Monic) (sep : s.poly.Separable)
    (mon' : t.poly.Monic) (dvd : t.poly ∣ s.poly)
    (ne : t.poly.coeff 0 ≠ 0)
    (test : ∀ p : P.H.Pt, Function.Injective p → Test s V t.poly δ p) :
    Achievable s t V
  side {E : IntermediateField ℚ ℂ} {ι n : Type}
    [FiniteDimensional ℚ E] [Finite ι] [DecidableEq n] [Fintype n]
    {P : Plain E ι}
    (s : P.Strip) (V : Coeff s.total.H n) (δ : n → ℤ)
    (good : V.Good)
    (mon : s.poly.Monic) (sep : s.poly.Separable)
    (test : ∀ p : P.H.Pt, Function.Injective p → Test s V 1 δ p) :
    ∃ K : SplitBundle P.A ι n,
      K.δ = δ ∧ K.S = 1 ∧ K.T = 1 ∧ Done s V 1 K
