module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.CAT0ResidualMetric
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lift of an entropy geometry

The lift needn't be isometric (due to escaping tails in local systems in
the ultralimit step), but we require a metric splitting property
`HasResidual`. This will imply isometry on capped states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab ProbabilityTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit}

structure LiftGeo (G : Geo K) (S : LMS C) (F : SGFun K.groupoid (Row.core C)) where
  map {A : Lab K} : State G A → S (F.row A)
  centered {A} (x : State G A) : S.Centered (map x)
  dim (A : Lab K) : (F.row A).dim = 1
  map_zero (A : Lab K) : map (0 : State G A) = 0
  map_push {A B : Lab K} (e : Gate A B) (x : State G A) :
    map (push e x) = S.act (F.iso e) (map x)
  map_tens {A B : Lab K} (x : State G A) (y : State G B) :
    map (x ⊗ₑ y) = S.act (F.mulIso A B) (S.mul (map x) (map y))
  hasResidual (A : Lab K) : HasResidual (map (A := A))
  dist_anchor (A : Lab K) (t : ℝ) : dist (map (anchor G A t)) 0 = dist (anchor G A t) 0
  gaussian_anchor (A : Lab K) (t : ℝ) :
    displacement 0 (map (anchor G A t)) =
      gaussianReal 0 (dist (anchor G A t) 0 ^ 2).toNNReal

namespace LiftGeo

variable {G : Geo K} {S : LMS C} {F : SGFun K.groupoid (Row.core C)} (L : LiftGeo G S F)

def Isometric : Prop :=
  ∀ {A} (x y : State G A), dist (L.map x) (L.map y) = dist x y

def Tight {A} (x : State G A) : Prop := dist (L.map x) 0 = dist x 0

end LiftGeo
end OAI.NumberTheory.Langlands.EN
