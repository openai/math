module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Rack
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Admissibility at the clock

The calculations take place along a fixed ultrafilter, with clock stage `n`
tending to infinity there.

Bonds:

* `Sized X e`: energy makes normalized rank tend to a positive limit.
* `Stable X`: slopes O(n).
* `WireSize`: Sized for boxes with energy O(n²).
* `Rack.Valid`: leafwise the relevant conditions.
* `Temp`: arrow families admitted (there is a uniform cap rate).
* `Safe`: call computation supported, including exact balance of total energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Filter
open scoped Ac NNReal Topology

structure Timer (I : Type) where
  u : Ultrafilter I
  n : I → ℕ
  pos : ∀ i, 0 < n i
  top : Tendsto n (u : Filter I) atTop

variable {I H : Type} {C : Ac.{0}} [Tensor C]

abbrev Timer.fl (t : Timer I) : Filter I := (t.u : Filter I)

abbrev Timer.N (t : Timer I) (i : I) : ℝ := (t.n i : ℝ)

section
variable (t : Timer I)

/-- Size as a property of a bare rank profile. -/
def Size (r e : I → ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ Tendsto (fun i => r i * Real.exp (-e i)) t.fl (𝓝 m)

structure WireSize (B : I → Box) (e : I → ℝ) : Prop where
  size : Size t (fun i => Nat.card (B i).Ix) e
  energy : ∃ M, ∀ᶠ i in t.fl, e i ≤ M * t.N i ^ 2

def Timer.duration (e : I → ℝ) : ℝ :=
  limUnder t.fl (fun i => e i / t.N i ^ 2)

variable (k : Kit C)

def Stable (X : I → C) : Prop :=
  ∃ r, ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i)

abbrev Sized (X : I → C) : (I → ℝ) → Prop :=
  Size t (fun i => k.rank (X i))

structure Healthy (X : I → C) (e : I → ℝ) : Prop where
  sized : Sized t k X e
  stable : Stable t k X

-- use conjunctions internally (definitional wrt category)
def Loom.ok {V : Type} (p : (I → V) → (I → ℝ) → Prop) : Loom I V → Prop :=
  Loom.rec True p (WireSize t) (fun _ _ => And)

def Rack.Valid (A : Rack I C H) : Prop :=
  Loom.ok t (fun X e => Size t (fun i => k.rank (X i)) e ∧
    ∃ r, ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i)) A.shape

def Rack.mass (A : Rack I C H) : ℝ :=
  limUnder t.fl (fun i => k.rank (A.obj i) * Real.exp (-A.energy i))

end

section
variable (t : Timer I) (k : Kit C)

abbrev Arr (X Y : I → C) : Type := ∀ i, Mor (X i) (Y i)

/-- Tempered (budget grows at most linearly in the clock). -/
def Temp {X Y : I → C} (f : Arr X Y) : Prop :=
  ∃ c : k.Cap, ∀ᶠ i in t.fl, k.Pays (t.n i • c) (f i)

structure Safe (A B : Rack I C H) (f : Arr A.obj B.obj) : Prop where
  src : A.Valid t k
  tgt : B.Valid t k
  balance : A.energy = B.energy
  temp : Temp t k f

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
