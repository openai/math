module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Paid
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Stair.StairCross
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Modification venue interface
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {k : ℕ}

/-- Window overlap of absolute specialized ranks (valid `P` has weight one). -/
def meetLen (P : PrimePlaces R) (p : Nat.Primes) (d : ℝ) (x y : V.Cut) : ℝ :=
  rk (P.sp p (-d) 0 V x ⊓ P.sp p (-d) 0 V y)

def splitLen (P : PrimePlaces R) (p : Nat.Primes) (d : ℝ) (x y : V.Cut) : ℝ :=
  dist (P.sp p (-d) 0 V x) (P.sp p (-d) 0 V y)

abbrev team [Coherent R] (V T : R.Bundle) : IndepPair V.Cut T.Cut (V.tensor T).Cut :=
  Sb.pair V.gen T.gen

structure Bill where
  p : Nat.Primes
  d : ℝ
  pos : 0 < d

/-- Maximizer and supermodularity of the net gain, on paid cuts. -/
def net (g : V.Cut → ℝ) (x : V.Cut) := g x - fee x

def Wins (g : V.Cut → ℝ) (r : ℝ) (x : V.Cut) : Prop :=
  Paid x ∧ ∀ y : V.Cut, Paid y → net g y - r * rk y ≤ net g x - r * rk x

structure Venue (g : V.Cut → ℝ) : Prop where
  super {x y : V.Cut} : Paid x → Paid y →
    net g x + net g y ≤ net g (x ⊔ y) + net g (x ⊓ y)
  wins (r : ℝ) : ∃ x, Wins g r x

def Accepts (g : V.Cut → ℝ) (h : T.Cut → ℝ) (j : (V.tensor T).Cut → ℝ) : Prop :=
  ∀ ⦃x y⦄, Wins g 0 x → Wins h 0 y →
    ∀ ⦃z⦄, Paid z → net j z ≤ T.rank * net g x + V.rank * net h y

def Fresh {ι : Type} (s : Finset ι) (b : ι → Bill) : Prop :=
  Set.InjOn (fun i => (b i).p) s

variable [Coherent R]

structure Stamp (R : Arith) [Coherent R] where
  gain {V : R.Bundle} {k : ℕ} : Bill → Stair V.Cut k → V.Cut → ℝ

def Stamp.gains (m : Stamp R) {ι : Type} (s : Finset ι) (b : ι → Bill)
    (f : ι → Stair V.Cut k) (x : V.Cut) : ℝ :=
  ∑ i ∈ s, m.gain (b i) (f i) x

/-- Scope: any bill; any fresh finite assignment of bills. The per-cut gain
includes an intercept `-d * k/2 * rk x`. It is a real-valued function on
*all* cuts, even where not directly used in an optimizer. -/
structure Stamp.Sound (P : PrimePlaces R) (m : Stamp R) : Prop where
  upper {k : ℕ} (hk : 0 < k) {V : R.Bundle} (b : Bill) (f : Stair V.Cut k) (x : V.Cut) :
    m.gain b f x ≤
      (∑ i ∈ Finset.range k, meetLen P b.p b.d (f.rung (i+1)) x)
        - b.d * (k / 2 : ℝ) * rk x
  lower {k : ℕ} (hk : 0 < k) {V : R.Bundle} (b : Bill) (f : Stair V.Cut k) (x : V.Cut) :
    b.d * ((∑ i ∈ Finset.range k, rk (f.rung (i+1) ⊓ x)) - (k / 2 : ℝ) * rk x)
      ≤ m.gain b f x
  lip {k : ℕ} (hk : 0 < k) {V : R.Bundle} (b : Bill) (f : Stair V.Cut k) (x y : V.Cut) :
    |m.gain b f x - m.gain b f y| ≤ 2 * splitLen P b.p (k * b.d) x y
  venue {k : ℕ} (hk : 0 < k) {ι : Type} {s : Finset ι} {b : ι → Bill} (hb : Fresh s b)
    {V : R.Bundle} (f : ι → Stair V.Cut k) : Venue (m.gains s b f)
  accepts {k : ℕ} (hk : 0 < k) {ι : Type} {s : Finset ι} {b : ι → Bill} (hb : Fresh s b)
    {V T : R.Bundle} (f : ι → Stair V.Cut k) (g : ι → Stair T.Cut k) :
    Accepts (m.gains s b f) (m.gains s b g)
      (m.gains s b (fun i => (f i).tensor (team V T) (g i)))

class Modification : Prop where
  stamp {R : Arith} [Full R] (P : PrimePlaces R) : P.Valid → ∃ m : Stamp R, m.Sound P

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
