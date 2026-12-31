module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pair
public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes

/-!
# Pair tests with two baths: the price in arithmetic

Supplementary target for measurements D:pair. Two agents, at input and output,
with power n of the arrow between them. Here we take the test gain by **termwise
calls** along the clock (or a local-world reindexing). Price = supremum reached
in the zero-slack limit, stated via upper bounds (§ incl. positive-slack
cost) and matching lower bounds against each strict cut of the claimed price.

Sandwich: upper against tests even without uniform bounds (still an arrow
at each index of the test); lower witnesses with one battery per slot,
generic flags elementary and gates integral.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Probability.Langlands

open Arith MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


variable {I : Type} {R : Arith}

abbrev Tests {C : Ac.{0}} [Tensor C] (p : I → Shape) (A B : C) : Type 1 :=
  ∀ i, PairTest (PairTest.powers p A i) (PairTest.powers p B i)

section Energy

variable {C : Ac.{0}} [Tensor C] (r : C → ℝ) {A B : C}

structure Pos (T : PairTest A B) : Prop where
  X : 0 < r T.X
  Y : 0 < r T.Y
  U : 0 < r T.U
  V : 0 < r T.V

abbrev src (T : PairTest A B) : ℝ := r T.X * r T.Y
abbrev tgt (T : PairTest A B) : ℝ := r T.U * r T.V
abbrev rhs (T : PairTest A B) : ℝ := r T.V / r T.Y

/-- Bath balance, output agent's rate β, and slack label constraint. -/
structure Traffic (t : Timer I) {p : I → Shape} (T : Tests p A B) (β ε : ℝ) : Prop where
  pos : ∀ᶠ i in t.fl, Pos r (T i)
  balance : ∃ a b, 0 < a ∧ ∀ᶠ i in t.fl, tgt r (T i) / src r (T i) ∈ Set.Icc a b
  rate : Tendsto (fun i => Real.log (rhs r (T i)) / t.N i) t.fl (𝓝 β)
  slack : ∀ᶠ i in t.fl, Fintype.card (T i).L ≤ Real.exp (t.N i * ε)

end Energy

abbrev Calm (t : Timer I) (X : I → R.Bundle) : Prop :=
  ∃ r, ∀ᶠ i in t.fl, Bundle.SlopesIn (X i) (-(r * t.N i)) (r * t.N i)

namespace Gen

abbrev Cat (R : Arith) : Ac := R.boundCat ∅

abbrev rk : Cat R → ℝ := Bundle.rank

variable {A B : Cat R}

abbrev arr (f : Mor A B) : Mor (Bundle.gen A) (Bundle.gen B) := f.1

variable [Coherent R]

structure Garb (T : PairTest A B) where
  X : Score (Bundle.Cut T.X)
  Y : Score (Bundle.Cut T.Y)
  U : Score (Bundle.Cut T.U)
  V : Score (Bundle.Cut T.V)

abbrev law {T : PairTest A B} (g : Garb T) (f : Mor A B) : Measure ℝ :=
  singLaw (g.X.tensor g.Y) (g.U.tensor g.V) (T.eval f).1

/-- Elementary HN flag of color c, shift s. -/
def flag (X : R.Bundle) (c : ℝ≥0) (s : ℝ) : Score X.Cut :=
  ((Bundle.hn X).scale c).addConst s

structure Honors {T : PairTest A B} (g : Garb T) (c e : ℝ≥0) (s r : ℝ) : Prop where
  X : g.X.Bounded
  Y : g.Y.Bounded
  U : g.U.Bounded
  V : g.V.Bounded
  enter (l) : (arr (T.enter l)).ScoreCost g.X (g.U.tensor (flag A c s)) 0
  exit (l) : (arr (T.exit l)).ScoreCost ((flag B e r).tensor g.Y) g.V 0

def style (T : PairTest A B) (c e : ℝ≥0) (s r : ℝ) : Garb T where
  X := flag T.X c s
  Y := flag T.Y e 0
  U := flag T.U c 0
  V := flag T.V e r

def integral (T : PairTest A B) : Prop :=
  ∀ l : T.L, Bundle.Integral T.X (T.U ⊗ₒ A) (T.enter l).1 ∧
    Bundle.Integral (B ⊗ₒ T.Y) T.V (T.exit l).1

variable {p : I → Shape}

/-- Strike u has positive limiting scaled call. -/
def Gain (t : Timer I) {T : Tests p A B} (g : ∀ i, Garb (T i)) (f : Mor A B) (u : ℝ) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ᶠ i in t.fl,
    δ * t.N i * src rk (T i) ≤
      callPayoff (law (g i) (PairTest.powersMap p f i)) (t.N i * u)

structure Offer (t : Timer I) (f : Mor A B) (c e : ℝ≥0) (s r : ℝ) {T : Tests p A B}
    (g : ∀ i, Garb (T i)) (u β ε : ℝ) : Prop where
  traffic : Traffic rk t T β ε
  honors : ∀ᶠ i in t.fl, Honors (g i) c e (t.N i * s) (t.N i * r)
  gain : Gain t g f u

structure Sharp (t : Timer I) (c e : ℝ≥0) (s r : ℝ) {T : Tests p A B}
    (g : ∀ i, Garb (T i)) : Prop where
  X : Calm t (fun i => (T i).X)
  Y : Calm t (fun i => (T i).Y)
  U : Calm t (fun i => (T i).U)
  V : Calm t (fun i => (T i).V)
  integral : ∀ᶠ i in t.fl, integral (T i)
  style (i) : g i = style (T i) c e (t.N i * s) (t.N i * r)

def baseLaw (f : Mor A B) (c e : ℝ≥0) (s r : ℝ) : Measure ℝ :=
  singLaw (flag A c s) (flag B e r) (arr f)

/-- Pair-price formula (generic). -/
structure Formula (t : Timer I) (p : I → Shape)
    (f : Mor A B) (c e : ℝ≥0) (s r d : ℝ) : Prop where
  capped : Capped (baseLaw f c e s r)
  upper {T : Tests p A B} {g : ∀ i, Garb (T i)} {u β ε : ℝ} :
    Offer t f c e s r g u β ε →
    ↑(u + d * (β - ε)) ≤ thermal (baseLaw f c e s r) d
  lower (z : ℝ) {ε : ℝ} : 0 < ε → ↑z < thermal (baseLaw f c e s r) d →
    ∃ (T : Tests p A B) (g : ∀ i, Garb (T i)) (u β : ℝ),
      Offer t f c e s r g u β ε ∧ Sharp t c e s r g ∧ z < u + d * β

end Gen

namespace Loc

variable [SlopeTensor R] {v : R.Place} [v.Central] {A B : v.L}

abbrev rk : v.L → ℝ := Bundle.rank

structure Honors (T : PairTest A B) : Prop where
  X : Bundle.BoundedSlopes T.X
  Y : Bundle.BoundedSlopes T.Y
  U : Bundle.BoundedSlopes T.U
  V : Bundle.BoundedSlopes T.V
  enter (l) : v.HasBound (T.enter l) 0
  exit (l) : v.HasBound (T.exit l) 0

def lifts (f : Mor A B) : Prop :=
  ∃ g : Mor (v.ofL A) (v.ofL B), v.atL.map g = f

structure Glass (t : Timer I) (v : R.Place) where
  J : Type
  filter : Ultrafilter J
  proj : J → I
  term : J → v.Eval
  here : v.Eval
  pushProj : Tendsto proj filter t.fl
  converges : Tendsto term filter (𝓝 here)

variable {p : I → Shape} {t : Timer I}

/-- Strike u has positive limiting scaled call. -/
def Gain (g : Glass t v) (T : Tests p A B) (f : Mor A B) (u : ℝ) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ᶠ j in (g.filter : Filter g.J),
    let i := g.proj j
    δ * t.N i * src rk (T i) ≤
      v.singCall (g.term j) ((T i).eval (PairTest.powersMap p f i)) (t.N i * u)

structure Offer (g : Glass t v) (f : Mor A B) (T : Tests p A B) (u β ε : ℝ) : Prop where
  traffic : Traffic rk t T β ε
  honors : ∀ᶠ i in t.fl, Honors (T i)
  gain : Gain g T f u

structure Sharp (t : Timer I) (T : Tests p A B) : Prop where
  X : Calm t (fun i => (T i).X)
  Y : Calm t (fun i => (T i).Y)
  U : Calm t (fun i => (T i).U)
  V : Calm t (fun i => (T i).V)
  lifts : ∀ᶠ i in t.fl, ∀ l : (T i).L, lifts ((T i).enter l) ∧ lifts ((T i).exit l)

/-- Pair-price formula (local). -/
structure Formula (g : Glass t v) (p : I → Shape)
    (f : Mor A B) (d : ℝ) : Prop where
  capped : Capped (v.singLaw g.here f)
  upper {T : Tests p A B} {u β ε : ℝ} :
    Offer g f T u β ε →
    ↑(u + d * (β - ε)) ≤ thermal (v.singLaw g.here f) d
  lower (z : ℝ) {ε : ℝ} : 0 < ε → ↑z < thermal (v.singLaw g.here f) d →
    ∃ (T : Tests p A B) (u β : ℝ),
      Offer g f T u β ε ∧ Sharp t T ∧ z < u + d * β

end Loc

/-- Main statement. We will supply this (including the SlopeTensor instance)
for any full arithmetic having a place. -/
structure PairFormula (R : Arith) [SlopeTensor R] [Coherent R] : Prop where
  gen {I : Type} (t : Timer I) (p : I → Shape)
    (_ : ∀ i, Fintype.card (p i).pos = t.n i)
    {A B : Gen.Cat R} (_ : Bundle.BoundedSlopes A) (_ : Bundle.BoundedSlopes B)
    (f : Mor A B) (c e : ℝ≥0) (s r : ℝ) {d : ℝ} (_ : 0 ≤ d) :
    Gen.Formula t p f c e s r d
  loc {I : Type} (t : Timer I) (p : I → Shape)
    (_ : ∀ i, Fintype.card (p i).pos = t.n i)
    (v : R.Place) [v.Central] (g : Loc.Glass t v)
    {A B : v.L} (_ : Bundle.BoundedSlopes A) (_ : Bundle.BoundedSlopes B)
    (f : Mor A B) {d : ℝ} (_ : 0 ≤ d) :
    Loc.Formula g p f d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
