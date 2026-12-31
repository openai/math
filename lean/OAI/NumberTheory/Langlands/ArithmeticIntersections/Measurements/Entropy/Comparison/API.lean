module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market

/-!
# Finite-temperature comparison

Paper 1, interface from KRIN in measurements to realization:F (raw form of (`realization:F:pf`)).

The field constants and thresholds are in `Story.Schedule`. `Theorem S`
is the desired bound with a given such schedule. See also `Growth`
for the quadratic-growth lemma on word size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open Real (exp log)

/-- Shapes and prime set at the given (outer) scale. -/
structure Show where
  e : ℝ
  J : ℝ
  z : ℝ
  E : Finset Nat.Primes
  epos : 0 < e
  small : e < 1/8
  Jpos : 0 < J
  zpos : 0 < z
  two : ⟨2, Nat.prime_two⟩ ∈ E

namespace Show

variable (g : Show)

def κ : ℝ := g.e ^ 2
def K : ℝ := (1 + g.e) / (1 - g.e)
def H (s : ℕ) := scale s * g.J
def R : ℝ := g.E.card

end Show

variable {N X : Type}

/-- Unnormalized MGF price for alphabet scores. -/
def mgf (h : ℝ) (f : X → ℝ) : ℝ :=
  h * log (∑ᶠ x, exp (f x / h))

/-- Given seam backgrounds for the comparison. -/
structure Wire (B : Samples N) (X : Type) [Finite X] where
  /-- Supporting seam (we want this at scale z). -/
  support : ℝ → B.Pack (X × X)
  /-- Measured seam (long; we use primarily scale 1). -/
  long : ℝ → B.Pack (X × X)
  /-- Measured seam. -/
  short : B.Pack (X × X)
  /-- Standalone reference cost pertaining to old flags. -/
  base : ℝ

namespace Wire

variable {B : Samples N} [Finite X]

def stripped (w : Wire B X) (h : ℝ) (f : X → ℝ) : B.Pack (X × X) :=
  w.short * B.score (0, -h) Prod.fst f * B.record 0 Prod.snd

/-- The seam backgrounds must

* be compatible for PF;
* allow prolongation at the old reference price;
* obey MGF bounds (after stripping all tests & retaining endpoint records only). -/
structure Valid (w : Wire B X) (M : PF.Market B) (g : Show) (s : ℕ) (C : ℝ) : Prop where
  compat : M.Compatible g.R w.support w.long
  shorten : ∀ p ∈ g.E, w.long 1 p ≤
    B.shift w.short (((1 - g.κ) * w.base : ℝ) : EReal) p
  mgf_upper : ∀ p ∈ g.E, ∀ i f, (w.stripped (g.κ * g.H s) f p i).price ≤
    ((mgf (g.κ * g.H s) f + C * scale s : ℝ) : EReal)
  mgf_lower : ∀ p ∈ g.E, ∀ i, ((mgf (g.κ * g.H s) (0 : X → ℝ) - C * scale s : ℝ) : EReal) ≤
    (w.stripped (g.κ * g.H s) 0 p i).price

end Wire

def hopper (B : Samples N) (p : Nat.Primes) (i : B.sample p) : Hopper p :=
  (B.emb p i).toRatAlgHom

variable [VerticalSystem]
variable [Nontrivial N] (B : Samples N) (a : Apt N) (x : Story) (s : ℕ)

/-- Word pack at one end via `Story.ply`. -/
def sheet (t u v : ℝ) : B.Pack (x.Word s) :=
  fun p i => (x.ply (B.loc p i) a (hopper B p i) s t u v).val

section
variable {B} [Finite X]

/-- Attach sensor words. -/
def seam (z : B.Pack (X × X)) (b t : B.Pack X) : B.Pack (X × X) :=
  z * B.pull Prod.fst b * B.pull Prod.snd t

/-- Price corrected by sensor & old reference costs. -/
def diff (z : B.Pack (X × X)) (b t : B.Pack X) (old : ℝ)
    (p : Nat.Primes) (i : B.sample p) : EReal :=
  (seam z b t p i).price - (b p i * t p i).price - old

end

section
variable {B x s}

/-- Corrected supporting price. -/
def left (w : Wire B (x.Word s)) (g : Show) :=
  diff (w.support g.z)
    (sheet B a x s (-(g.z * g.H s)) g.z g.z)
    (sheet B a x s 0 g.z 0) (g.z * w.base)

/-- Corrected measured price. -/
def right (w : Wire B (x.Word s)) (g : Show) :=
  diff w.short
    (sheet B a x s (-(g.κ * g.H s)) 1 g.κ)
    (sheet B a x s 0 1 0) (g.κ * w.base)

end

/-- Uniform finite-scene comparison bound (with given schedule).

Requested closure: `∃ S, ∀ ... , Theorem S`.
Use this with scene-dependent markets along a filter refining `atTop`.
Majorants suffice for the expected-price terms (to avoid requiring a boundedness hypothesis
in the statement). The outer parameters may be arbitrary but fixed before `s` tends along
its filter. The conclusion `mass {i | ¬ ...} = 0` says that the inequality holds at
mean-a.e. supporting sample.
-/
def Theorem (S : Story.Schedule) : Prop :=
  ∀ (g : Show) (x : Story) (l : Filter ℕ) [l.NeBot], l ≤ atTop → x.Valid S g.E l g.e →
  ∀ (C ε : ℝ), 0 < ε →
  ∀ᶠ s in l, ∀ {N : Type} [Nontrivial N] (B : Samples N) (a : Apt N)
      (_ : Nonempty (Fin 3 ↪ N))
      (M : PF.Market B) [M.Law] (w : Wire B (x.Word s)), w.Valid M g s C →
    ∀ (f : ∀ p, B.sample p → ℝ), (∀ p ∈ g.E, HasBound (f p)) →
      (∀ p ∈ g.E, ∀ i, right a w g p i ≤ f p i) →
      ∀ p₀ ∈ g.E, (B.mean p₀).mass { i | ¬ (
        ((g.R / g.z : ℝ) : EReal) * left a w g p₀ i ≤
          (((∑ p ∈ g.E, B.mean p (f p)) + scale s * (g.K / g.J * x.bill S + ε) : ℝ) : EReal)
      ) } = 0

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
