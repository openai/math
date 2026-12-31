module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinRaw
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Einstein reduction (V E1): equations

Three levels of prescribed settings:

* `Frozen`: local equations, or with all readings already incorporated
  as known quantities.
* `Law`: feedback still active. Its feedback maps are intended as linear (in
  regularity regimes of interest); their implementation doesn't affect the principle
  that the full equation is equivalent to freezing the readings.
* `Settings` (next file): channels on one block. These supply a Law;
  we can also repeat the channels.

All equations are written as operators (residuals with respect to
`...` = 0), on classical fields in cylinder coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

abbrev VecF := X 4 → X 4
abbrev ScalF := X 4 → ℝ
abbrev AuxF := X 4 → Aux ℝ

/-- Inverse symmetric form. -/
def invTen (g : Ten ℝ) : Ten ℝ := pack (Mat.inv (unpack g))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def grad4 (f : X 4 → E) (x : X 4) : Four E := fun i => pd i f x

def hes4 (f : X 4 → E) (x : X 4) : Four (Four E) := fun i j => pd i (pd j f) x
end

/-- Inputs to the local reduced operator: one array `a` of first-order
inputs (see `ER.Raw`: z, connection coefficients, T, b), and zeroth-order
forcing `lam` and `f` (cosmological term and prescribed stress). -/
structure Frozen where
  a : AuxF
  lam : ScalF
  f : TenF

namespace Frozen
variable (s : Frozen)

/-- Stress form. -/
def stress (g : TenF) (x : X 4) : Ten ℝ :=
  Raw.stress (g x) (invTen (g x)) (grad4 g x) (hes4 g x)
    (s.a x) (grad4 s.a x) (s.lam x) (s.f x)

/-- Acceleration form. -/
def F (g : TenF) (x : X 4) : Ten ℝ :=
  let u := invTen (g x)
  (unpack u 0 0)⁻¹ • Raw.reduced (g x) u (grad4 g x) (hes4 g x)
    (s.a x) (grad4 s.a x) (s.lam x) (s.f x)

/-- Gauge constraint. -/
def C (g : TenF) (x : X 4) : X 4 :=
  Raw.C (g x) (invTen (g x)) (grad4 g x) (s.a x)

/-- Gauge generator. -/
def J (g : TenF) (v : VecF) (x : X 4) : Ten ℝ :=
  Raw.J (g x) (grad4 g x) (Raw.z (s.a x)) (v x) (grad4 v x)

/-- Gauge correction. -/
def B (g : TenF) (c : VecF) (x : X 4) : Ten ℝ :=
  Raw.B (g x) (invTen (g x)) (s.a x) (c x) (grad4 c x)

end Frozen

/-- Settings plus feedback. The base includes prescribed stress;
ia may have nonzero z (scale feedback) and/or b (gauge feedback) slots.
ilog controls cumulative log scale when adding cosmological constant
(effective lam is multiplied by exp(2 ilog)). ic and cap are V's
constraint and cap feedbacks respectively. -/
structure Law where
  base : Frozen
  ia : TenF → AuxF
  ilog : TenF → ScalF
  ic : VecF → TenF
  cap : TenF → TenF

namespace Law
variable (s : Law)

/-- Freeze up to, but not including, the constraint feedback. -/
def pre (g : TenF) : Frozen where
  a := s.base.a + s.ia g
  lam x := s.base.lam x * Real.exp (2 * s.ilog g x)
  f := s.base.f + s.cap g

def C (g : TenF) : VecF := (s.pre g).C g

/-- Freeze all feedbacks at g. Constraint actuation moves to
the right-hand side, giving a minus sign. -/
def freeze (g : TenF) : Frozen :=
  {s.pre g with f := (s.pre g).f - s.ic (s.C g)}

def B (g : TenF) (c : VecF) : TenF := (s.pre g).B g c + s.ic c

def stress (g : TenF) : TenF := (s.freeze g).stress g

/-- Full reduced equation in acceleration form (residual). -/
def F (g : TenF) : TenF := (s.freeze g).F g

def J (g : TenF) : VecF → TenF := (s.pre g).J g

end Law

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
