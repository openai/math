module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Stage

/-! # Routes for simplex/digit tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- A generator in the recognition step. -/
inductive Target (E : Curve) (g : ℕ)
  | sim (f : Sim E g)
  | digit (p : Nat.Primes)

variable {E : Curve} {g : ℕ}

namespace Target

def val {X : Type*} (S : Tuner E g X) : Target E g → X
  | .sim f => S.sim f
  | .digit p => S.digit p

/-- Admissibility as generator. -/
def Allowed (W : ℝ) : Target E g → Prop
  | .sim f => f.Fixed W
  | .digit p => E.PGood p

def axisCoeff : Target E g → (Fin g → ℝ)
  | .sim f => f.c
  | .digit _ => 0

def weight (W : ℝ) : Target E g → ℝ
  | .sim f => f.box.mass / (W * f.color.degree)
  | .digit _ => 1

def width : Target E g → ℝ
  | .sim f => f.box.ell
  | .digit _ => 0

/-- Theoretical call at strike u ≥ 0. -/
def call (W : ℝ) (f : Target E g) (u : ℝ) : ℝ :=
  f.weight W * Cube.moment 1 Finset.univ (Fin.cons 1 f.axisCoeff : Axis g → ℝ) u

/-- Replacement prices including the initial width discount. -/
def γ (W : ℝ) (f : Target E g) : Axis g → ℝ :=
  Fin.cons (Real.exp f.width / f.weight W) f.axisCoeff

def β (W : ℝ) (n : ℕ) (f : Target E g) (i : Axis g) : ℝ :=
  f.γ W i + 1 / n

/-- Extra bounds required for replacements at this stage, holding eventually. -/
def Fits (depth n : ℕ) : Target E g → Prop
  | .sim f => f.color.depth ≤ depth ∧ 1 / (n : ℝ) ≤ f.box.h ∧ 1 / (n : ℝ) ≤ f.box.ell
  | .digit p => Real.log p.val ≤ n

end Target

class Navigate : Prop where
  route {E : Curve} {g} (s : Play E g) (h : s.Ready) (deck : Finset (Cluster E g))
      (ok : s.Usable Finset.univ deck)
      (tor : ∀ c ∈ deck, ∀ i, c.P i ∈ E.grid (2 ^ s.k))
      (f : Target E g) (good : f.Allowed s.W) (fits : f.Fits s.depth s.n)
      (bound : ∀ i, f.γ s.W i ≤ s.n) :
    s.Route (f.β s.W s.n) ⟨Finset.univ, deck, f.val s.S⟩

end OAI.NumberTheory.BSD.RADCOM.Find
