module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Programs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cloud space specification

A complete tight Shift lattice realizing finite-volume programs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H2 CAT MeasureTheory

variable {A B : Slot} {e : Env}

namespace Program

/-- Directed displacement area is finite: upper bound by integrable function. -/
def Affordable (a : Gauge) (x y : Program e A) : Prop :=
  ∃ f : ℝ → ℝ, IntegrableOn f (Set.Ioi 0) ∧
    ∀ t : ℝ, 0 ≤ t → fee a x (shift t y) ≤ e.cash (f t)

variable [Live A]

/-- A finite-energy presentation, own dimension scale. -/
structure Warm (x : Program e A) : Prop where
  pp : x.PP A.own
  forward : Affordable A.own x 0
  backward : Affordable A.own 0 x

/-- Also nice, so tensor calculus is exact. -/
structure Admitted (x : Program e A) : Prop extends Warm x where
  nice : x.Nice A.own

end Program

/-- Space specification. -/
structure Vessel [Live A] (P : Program e A → Prop) where
  X : Type 1
  [lattice : Lattice X]
  [zero : Zero X]
  [shifted : Shifted X]
  [metric : MetricSpace X]
  [based : Based X]
  [loose : Loose X]
  [tight : Tight X]
  [complete : CompleteSpace X]
  [cat : CAT0 X]
  mass_one : mass X = 1
  take : Program e A → X
  take_zero : take 0 = 0
  take_sup {x y} : P x → P y → take (x ⊔ y) = take x ⊔ take y
  take_inf {x y} : P x → P y → take (x ⊓ y) = take x ⊓ take y
  take_shift (t : ℝ) {x} : P x → take (x.shift t) = shift t (take x)
  vol_take {x} : P x → e.cash (vol (take x)) = x.v A.own
  dense : Dense (take '' {x | P x})

attribute [instance] Vessel.lattice Vessel.zero Vessel.shifted Vessel.metric
  Vessel.based Vessel.loose Vessel.tight Vessel.complete Vessel.cat

namespace Env

/-- A register change of finite drift. -/
def Ready (e : Env) [Live A] [Live B] (u : BasisChange B A) : Prop :=
  (Program.push u.mat (0 : Program e A)).Warm

/-- Usable operator: can be carried by some pair of admitted programs.
This includes all tame operators on comparable sizes. -/
structure Admits (e : Env) [Live A] [Live B] (f : Op B A) : Prop where
  peers : e.Peers A B
  wit : ∃ (x : Program e A) (y : Program e B),
    x.Admitted ∧ y.Admitted ∧ x.push f ≤ y

/-- Volume shift of a ready register change. -/
def drift (e : Env) [Live B] (u : BasisChange B A) : ℝ :=
  (e.tally B.own (e.jac u.mat)).std

end Env

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
