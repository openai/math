module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Caliber
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Reed: how the scalar action reads the elementary operators

We phrase both levels of the result in terms of an action of A,
the Witt ring of the tilt integers. At level one this is equivalently
an action of the tilt integers by reduction; the additive endomorphisms
there are killed by p.

`Reads` is the characterization, at *any* level: commutation with
elementary moves, and a fast-shift property modulo p. At level one
this property is the one in the tilt-action theorem. At higher levels,
for systems respecting coefficient change, once it's known at level
one it is automatic (elementary operators also respect reduction).

`Fine` describes additional properties, in particular the precise
integral shift rule on the untilt quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSDSpec.Timepiece.Reed

variable {p : Nat.Primes}

/-- We pin the Witt ring explicitly to use it throughout. -/
structure Witt (D : Caliber p) where
  A : Type
  [ring : CommRing A]
  equivalence : A ≃+* WittVector p (integers D.T)
  bracket : integers D.T → A
  phi : A ≃+* A
  red : A →+* integers D.T
  theta : A →+* integers D.C
  xi : A
  teich (b) : equivalence (bracket b) = WittVector.teichmuller p b
  frob (x) : equivalence (phi x) = WittVector.frobeniusEquiv p _ (equivalence x)
  coeff (x) : WittVector.constantCoeff (equivalence x) = red x
  section_red (b) : red (bracket b) = b
  reduction (x) : red x = 0 ↔ ((p : ℕ) : A) ∣ x
  sharp (b) : (theta (bracket b) : D.C) = D.coord 0 b
  onto : Function.Surjective theta
  kernel (x) : theta x = 0 ↔ xi ∣ x

attribute [instance] Witt.ring

def period (p : Nat.Primes) := Real.log (p : ℕ)

/-- Borel set of times giving speeds in the closed band B.
The system will be supported on [0, log p), thus speeds in (1/p, 1]. -/
def times (B : Band) := {t | Real.exp (-t) ∈ Set.Icc B.fst B.snd}

def Valid (p : Nat.Primes) (B : Band) := ((p : ℕ) : ℝ)⁻¹ ≤ B.fst ∧ B.snd ≤ 1

def slow (p : Nat.Primes) (B : Band) (j : ℤ) := ((p : ℕ) : ℝ)^j * B.fst

/-- I plus the speed band (scaled by p^j) lands in J, under precision w;
both frequency intervals are usable. -/
def Lands (p : Nat.Primes) (B : Band) (j : ℤ) (I J : Band) (L w : ℝ) :=
  In L I ∧ In L J ∧ 0 < I.length ∧ 0 < J.length ∧ J.length ≤ w ∧
    J.fst ≤ I.fst + slow p B j ∧ I.snd + ((p : ℕ) : ℝ)^j * B.snd ≤ J.snd

variable {C : Type 1} [SmallCategory C] [Abelian C]
  {D : Caliber p}

/-- Scalar action and commuting Boolean splitting, with continuity from
below. -/
structure Action (Z : Witt D) (len : C → ℝ) (X : C) where
  time : Set ℝ → End X
  scalar : Z.A →+* End X
  commute (S x) : Commute (time S) (scalar x)
  univ : time Set.univ = 1
  strip : time (Set.Ico 0 (period p)) = 1
  inter {S T} (h : MeasurableSet S) (g : MeasurableSet T) :
    time (S ∩ T) = time S * time T
  compl {S} (h : MeasurableSet S) : time Sᶜ = 1 - time S
  fallback {S} (h : ¬ MeasurableSet S) : time S = 0
  continuous (S : ℕ → Set ℝ) (h : ∀ n, MeasurableSet (S n)) (incr : Monotone S) :
    Tendsto (fun n => rank len (time (S n) - time (⋃ n, S n))) atTop (𝓝 0)

variable {Z : Witt D} {len : C → ℝ} {X : C}

def Action.twist (a : Action Z len X) (j : ℤ) (x) :=
  a.scalar ((Z.phi ^ j) x)

def Action.band (a : Action Z len X) (B : Band) :=
  imageSubobject (a.time (times B))

/-- Either a time projection or a scalar. -/
def Action.sel (a : Action Z len X) : Set ℝ ⊕ Z.A → End X
  | .inl E => a.time E
  | .inr x => a.scalar x

variable {M : Type} {L : Levels} {W : Windows p len L}

/-- Characterizing properties. The fast shift (Taylor projection for J
at 1) on the indicated frequency and speed band agrees modulo p with
the Teichmüller action (with Frobenius adjustment), up to the indicated
jet kernel. -/
structure Reads (k : Keys D.C M W) (i) (a : Action Z len (W.V i)) : Prop where
  commute (x μ rev t) : Commute (a.sel x) (k.op i μ rev t)
  fast (μ rev B) (hB : Valid p B) (j I J)
      (h : Lands p B j I J (k.width μ) (slow p B j - i.dur))
      (b : integers D.T) :
    push (a.band B ⊓ k.H i μ rev I)
        (k.op i μ rev (.taylor J 1) - a.twist j (Z.bracket b))
      ≤ k.jet i μ rev (D.coord 0 b) (slow p B j - i.dur) ⊔
        imageSubobject ((p : ℕ) • 𝟙 _)

/-- Further properties. -/
structure Fine (k : Keys D.C M W) (i) (a : Action Z len (W.V i)) : Prop where
  /-- Forward depth. -/
  forward (B) (hB : Valid p B) (b : integers D.T)
      (u : ℝ) (hu : D.v b = ↑u)
      (t : ℝ) (ht : t ∈ Set.Icc 0 i.dur) :
    push (a.band B ⊓ W.tail i t) (a.scalar (Z.bracket b)) ≤
      W.tail i (t + B.fst * u)
  /-- Reverse depth at coefficient level one. -/
  rebound (hi : i.m = 1) (B) (hB : Valid p B) (b : integers D.T)
      (u : ℝ) (hu : D.v b = ↑u)
      (t : ℝ) (ht : t ∈ Set.Icc 0 i.dur) :
    a.band B ⊓ pull (a.scalar (Z.bracket b)) (W.tail i t) ≤
      W.tail i (t - B.snd * u)
  /-- On the untilt quotient, shift in both directions. Namely, equality
  up to the jet kernel on the quotient means upstairs: equality up to
  that kernel plus the (twisted) xi-multiples. -/
  shift (μ rev B) (hB : Valid p B) (j I J)
      (h : Lands p B j I J (k.width μ) (slow p B j)) (x : Z.A) :
    let w := slow p B j
    let source := a.band B ⊓ k.H i μ rev I
    let eps := imageSubobject (a.twist j Z.xi)
    let jump := k.op i μ rev (.taylor J 1)
    push source (jump - a.twist j x) ≤ k.jet i μ rev (Z.theta x) w ⊔ eps ∧
    push source (a.twist j x * jump - 1) ≤ k.jet i μ (!rev) (Z.theta x) w ⊔ eps

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
