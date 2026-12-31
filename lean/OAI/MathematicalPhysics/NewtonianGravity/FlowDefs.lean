module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic

namespace OAI.MathematicalPhysics.NewtonianGravity

public section

noncomputable section

open Set Filter
open scoped Topology ENNReal

/-- A choice of end of a trajectory. -/
inductive Side
  | future
  | past
deriving DecidableEq, Inhabited

instance : Fintype Side where
  elems := { .future, .past }
  complete := by rintro (_|_) <;> simp

/-- Signed time for elapsed time `t` toward the given end. -/
@[expose] def Side.time (s : Side) (t : ℝ) : ℝ :=
  match s with
  | .future => t
  | .past => -t

@[simp] theorem Side.time_future (t : ℝ) : Side.future.time t = t := rfl
@[simp] theorem Side.time_past (t : ℝ) : Side.past.time t = -t := rfl

/-- Exchange past and future. -/
@[expose] def Side.flip : Side → Side
  | .future => .past
  | .past => .future

/-- Approach the endpoint from below in elapsed time. -/
@[expose] def endFilter (T : ℝ≥0∞) : Filter ℝ :=
  if T = ⊤ then atTop else 𝓝[<] T.toReal

/-- A C¹ vector field on an open subset. -/
structure VF (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dom : Set E
  vec : E → E
  isOpen : IsOpen dom
  contDiff : ContDiffOn ℝ 1 vec dom

namespace VF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)

/-- Ordinary solution on a set `s` (usually an interval). -/
structure SolvesOn (f : ℝ → E) (s : Set ℝ) : Prop where
  mem ⦃t : ℝ⦄ : t ∈ s → f t ∈ X.dom
  deriv ⦃t : ℝ⦄ : t ∈ s → HasDerivWithinAt f (X.vec (f t)) s t

/-- Times of ordinary existence through the initial state `x`. -/
def times (x : E) : Set ℝ :=
  {t | ∃ f, X.SolvesOn f (uIcc 0 t) ∧ f 0 = x}

theorem mem_times {x : E} {t : ℝ} :
    t ∈ X.times x ↔ ∃ f, X.SolvesOn f (uIcc 0 t) ∧ f 0 = x := Iff.rfl

/-- Domain of the time-`t` map. -/
@[expose] def source (t : ℝ) : Set E :=
  {x | t ∈ X.times x}

/-- Domain of the maximal flow, in spacetime. -/
@[expose] def domain : Set (ℝ × E) :=
  {z | z.1 ∈ X.times z.2}

open Classical in
/-- Value of the maximal ordinary flow. Totalized by `x` outside its domain. -/
def flow (t : ℝ) (x : E) : E :=
  if ht : t ∈ X.times x then (X.mem_times.mp ht).choose t else x

theorem flow_spec {x : E} {t : ℝ} (ht : t ∈ X.times x) :
    ∃ f, X.SolvesOn f (uIcc 0 t) ∧ f 0 = x ∧ X.flow t x = f t :=
  ⟨_, (X.mem_times.mp ht).choose_spec.1, (X.mem_times.mp ht).choose_spec.2, dite_eq_left ht⟩

theorem flow_of_notMem {x : E} {t : ℝ} (ht : t ∉ X.times x) :
    X.flow t x = x := by
  rw [flow, dite_eq_right ht]

/-- Maximal lifetime toward one end (always nonnegative). Zero off the domain. -/
def life (s : Side) (x : E) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : s.time t ∈ X.times x, ENNReal.ofReal t

theorem life_eq (s : Side) (x : E) :
    X.life s x = ⨆ t : ℝ, ⨆ _ : s.time t ∈ X.times x, ENNReal.ofReal t := by unfold life; exact Eq.refl _

/-- Forward lifetime. -/
abbrev Tplus (x : E) : ℝ≥0∞ := X.life .future x

/-- Backward lifetime. -/
abbrev Tminus (x : E) : ℝ≥0∞ := X.life .past x

/-- Approach the end in elapsed time. -/
abbrev endFilter (s : Side) (x : E) : Filter ℝ := OAI.MathematicalPhysics.NewtonianGravity.endFilter
    (X.life s x)

/-- Time reversal. -/
@[expose] def reverse : VF E where
  dom := X.dom
  vec := -X.vec
  isOpen := X.isOpen
  contDiff := X.contDiff.neg

/-- Orient forward time toward the given end. -/
@[expose] def orient : Side → VF E
  | .future => X
  | .past => X.reverse

end VF

end
end
end OAI.MathematicalPhysics.NewtonianGravity
