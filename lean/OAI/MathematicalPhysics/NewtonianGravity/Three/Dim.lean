module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

abbrev Axis (d : ℕ) := Fin d ⊕ Fin d

/-- An ordered block of canonical pairs (positions, momenta). -/
abbrev Pairs (d : ℕ) (K : Type*) := Axis d → K

structure Dim where
  N : ℕ
  p : ℕ
  d : ℕ
  hd : d = 2 ∨ d = 3
  hp : d - 1 ≤ p
  size : N = p + 3

namespace Dim

variable (D : Dim)

abbrev Body := Fin D.N
abbrev Ext := Fin D.p
abbrev Z := Pairs D.d ℝ

theorem two_le : 2 ≤ D.d := by have := D.hd; omega
instance : NeZero D.d := ⟨by have := D.two_le; omega⟩
instance : NeZero D.p := ⟨by have := D.two_le; have := D.hp; omega⟩
instance : NeZero D.N := ⟨by have := D.size; omega⟩

/-! ## Sensor indices and the observation array (§CH, §CI) -/

/-- Largest moment. -/
def maxMoment : ℕ := 2 * D.p + 1

/-- Moment required by the gravitational observation. -/
def Required (m : ℕ) : Prop :=
  2 ≤ m ∧ m ≤ D.maxMoment

theorem required_two : D.Required 2 := by
  refine ⟨le_rfl, ?_⟩
  unfold Dim.maxMoment
  have : 0 < D.p := Nat.pos_of_ne_zero (NeZero.ne _)
  omega

/-- Highest differentiation order (§CI). -/
def rmax : ℕ := D.maxMoment ^ 2 + 4 * D.maxMoment - 1

abbrev Sensor := Axis D.d ⊕ Fin D.rmax

/-- The scalar channel. -/
def firstAxis : Axis D.d := .inl 0

def sensorCount := Fintype.card D.Sensor

def sensorEquiv : Fin D.sensorCount ≃ D.Sensor :=
  (Fintype.equivFin _).symm

def sensor (i : ℕ) : D.Sensor :=
  if h : i < D.sensorCount then D.sensorEquiv ⟨i, h⟩ else .inl D.firstAxis

theorem sensor_fin (i : Fin D.sensorCount) : D.sensor i = D.sensorEquiv i :=
  dite_eq_left i.isLt

/-- Measurements (CH4) from component observables `f` and drift operator `A`. -/
def measure {R : Type*} [Add R] (f : Axis D.d → R) (A : R → R) : D.Sensor → R
  | .inl i => if i = D.firstAxis then f D.firstAxis else f D.firstAxis + f i
  | .inr r => f D.firstAxis + A^[r.val + 1] (f D.firstAxis)

end Dim
end OAI.MathematicalPhysics.NewtonianGravity.Three
