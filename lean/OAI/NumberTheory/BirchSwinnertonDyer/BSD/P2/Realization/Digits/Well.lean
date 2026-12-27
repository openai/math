module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank

/-!
# An ultrafilter parameter
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

/-- A free ultrafilter along primes, as parameter. -/
structure Well where
  u : Ultrafilter Nat.Primes
  free : u.toFilter ≤ cofinite

/-- A choice. -/
def chosen : Well where
  u := Ultrafilter.of cofinite
  free := Ultrafilter.of_le cofinite

/-- Sets at primes. No assumptions. -/
abbrev PrimeSets (R : Realization) :=
  ∀ p : Nat.Primes, Set (At R (p.val ^ 1))

/-- Rank-closed as a subset of all words. -/
def Sealed {R : Realization} (s : Set (Word R)) : Prop :=
  ∀ ⦃x : Word R⦄ (a : ℕ → Word R), (∀ n, a n ∈ s) →
    Tendsto (fun n => (a n - x).coeHom.rank) atTop (𝓝 0) → x ∈ s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
