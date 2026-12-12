module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Signal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Weight
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# Bose systems and taps

Definitions from ERH's "Coefficients and powers" and "Masks and the cost of a read".
Taps and reads are inductive predicates describing the **free** taps derivable in
a given system. Their pressure properties will be proved in subsequent modules.

Systems are defined over a coefficient ring `R`. A pricing maps coefficients
integrally into a priced field `K`. For cold price applications we can simply take
`R = K`; in general coefficients in `R` can be used freely.

## Indices and scales

We index rows by `X` and classical labels by `L`, with `L` nonempty and both finite
(at theorems that require this). The system contains a finite indexing type for
the taps. The row and tap locations are *pairs* (site plus intercept). These are
displayed, not physical: to take pressure at a scale `t > 0`, divide intercepts by
`t`. For a tap leg, the score is the physical intercept; for a row leg, it's minus
the physical intercept.

Weights (when used) are supplied at pressure evaluation, not a field of the system.
This includes the exponential weights in the local argument.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A Bose system. It specifies a centered label view, rows (for coefficient
extraction), and taps requesting powers of specified polynomials. -/
structure Bose (R L X : Type) [CommRing R] where
  /-- Classical data. Always implicitly centered as well, with full label held at
  the origin regardless of whether `label` itself records this. -/
  label : View Plane L
  /-- Row locations. -/
  row : X → Pair
  /-- Tap index. -/
  I : Type
  [fin : Finite I]
  /-- Tap locations. -/
  loc : I → Pair
  /-- Tap contents. -/
  tap : I → Signal R L X

attribute [instance] Bose.fin

namespace Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]

/-! ## Taps and reads -/

/-- Tap rules: `T.Taps z a` says that a tap of signal `z` at pair `a` is
available by finitely many such rules. -/
inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩

/-- A read: multiple tap reads combined by sums (taking minimum of profiles) and
alternatives for the same signal (taking maximum). -/
inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g

/-- "Read by taps" (stronger than `Read`): the profile is convex PL, thus a finite
maximum of pairs, and taps are available for the constituents without decomposition
as sums. -/
def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a

/-- Embedding of systems, preserving all available taps and reads; `T` is the
weaker one. Renames rows by `f`. -/
structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)

/-! ## Operations -/

/-- System consisting of classical data only. -/
def empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim

/-- Add some taps. -/
def addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z

/-- Add one tap. -/
def addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)

/-- Add fresh rows. -/
def addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)

/-- Change the coefficient ring. -/
def map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)

/-- Pull back on labels. -/
def comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)

/-- Change the classical data. -/
def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }

/-- Product of independent systems. -/
def prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))

/-- Change row and tap locations. -/
def place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }

/-- Linear model: a system consisting of rows and taps of linear forms in those rows.
No requirement here on intercepts. -/
def model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
