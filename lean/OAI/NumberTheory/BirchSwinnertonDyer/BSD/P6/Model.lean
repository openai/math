module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Control

/-!
# Finite models for detectors

For the grid-profile pivot T and column h of a detector we consider finite
models indexed by cutoff depth D. Their agreement with actual operators
is after rescaling by level differences as explained in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spot`. We will compare solvability on finite jets
of the models with solvability in the germ probe equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {X Y : RList}

def ModelError (sx : Spot X) (sy : Spot Y)
    (M : PMMF W sy.sh sx.sh) (f : RM W X Y) : PMMF W sy.sh sx.sh :=
  fun D i j =>
    Real.exp (sy.lvl (sy.ι D i) - sx.lvl (sx.ι D j)) • M D i j - f (sy.ι D i) (sx.ι D j)

/-- Discrepancy between finite models and true operators has moment
weight gaining a constant times cutoff depth. -/
def ModelAgrees (sx : Spot X) (sy : Spot Y)
    (M : PMMF W sy.sh sx.sh) (f : RM W X Y) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ PMMWeight (fun D : ℕ => ell D)
    (fun _ => 0) (fun _ => B) (fun D => -c * D) (ModelError sx sy M f)

variable [CostLinear ℝ C]

structure Detector.Model (q : Detector W) where
  G : Grid q.S
  step : G.Step q.T
  col : G.Col q.h
  spot : Spot q.S
  T : PMMF W spot.sh spot.sh
  h : PMMF W spot.sh 1
  agree_T : ModelAgrees spot spot T q.T
  agree_h : ModelAgrees Spot.unit spot h q.h

namespace Detector.Model

variable {I : Type*} {q : I → Detector W}

/-- Finite shapes for a family of models. -/
abbrev shapes (m : ∀ i, (q i).Model) (j : I × ℕ) : Log.Shape :=
  (m j.1).spot.sh j.2

def Tall (m : ∀ i, (q i).Model) : PMMF W (shapes m) (shapes m) :=
  fun j => (m j.1).T j.2

def hall (m : ∀ i, (q i).Model) : PMMF W (shapes m) 1 :=
  fun j => (m j.1).h j.2

end Detector.Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
