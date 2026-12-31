module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Closed background & right inverse of the linearization: interface

We use density weight two on the contravariant metric variable. In particular
its coordinate formula uses the ordinary determinant in each chart; the
principal differential operator has constant coefficients even for the closed
manifold. Compare the manuscript (Simultaneous preparation), which uses an
auxiliary volume to trivialize this density.

This closed component is "exterior" in the gluing (but lives on the
whole manifold). `CData` here carries H and K, not the physical covariant
fields; see `Global.Q1` for local formulas. `Background` is the input
from closed elliptic theory.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Atlas

variable {d : ℕ}

/-- The bundle associated to a matrix action. -/
def tensorBundle (M : Atlas d) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : Mat d → V →L[ℝ] V) : Bundle M V where
  jac c p := r (c.jac p)
  ijac c p := r (c.jac p).inv

/-- Matrix pullback as a linear map. -/
def pullMap (A : Mat d) : Mat d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => g.pull A
      map_add' := fun g h => Mat.add_pull g h A
      map_smul' := fun r g => Mat.smul_pull r g A }

variable (M : Atlas d)

def vecBundle : Bundle M (X d) :=
  M.tensorBundle Mat.clm

def cov2Bundle : Bundle M (Mat d) :=
  M.tensorBundle fun A => pullMap A.inv

def contra2Bundle : Bundle M (Mat d) :=
  M.tensorBundle fun A => pullMap A.tp

/-- Scalar densities of weight two. -/
def densityBundle : Bundle M ℝ :=
  M.tensorBundle fun A => (A.inv.det ^ 2) • ContinuousLinearMap.id ℝ ℝ

/-- Contravariant 2-tensor densities of weight two. -/
def density2Bundle : Bundle M (Mat d) :=
  M.tensorBundle fun A => (A.inv.det ^ 2) • pullMap A.tp

end Atlas

namespace ClosedPrep
open Global Global.HK

variable (M : Atlas 3)

/-- Scalar densities and vectors: constraint sources. -/
def yBundle : M.Bundle Y := M.densityBundle.prod M.vecBundle

/-- H, K in a chart. -/
def ecoord (c : Chart 3 M) (v : CData M) : CData (X 3) :=
  (M.density2Bundle.coord c v.1, M.contra2Bundle.coord c v.2)

/-- Globalized constraints. -/
def ePhi (Λ : ℝ) (v : CData M) (p : M) : Y :=
  let c := M.chart p
  (yBundle M).ijac c p (phi Λ (ecoord M c v) (c.coord p))

/-- Exterior unknown (without positivity). -/
structure EMem (j : ℕ) (v : CData M) : Prop where
  symmH : ∀ p, (v.1 p).Symm
  symmK : ∀ p, (v.2 p).Symm
  regH : M.density2Bundle.IsH j v.1
  regK : M.contra2Bundle.IsH (j - 1) v.2

def eNorm (j : ℕ) (v : CData M) : ℝ :=
  M.density2Bundle.hNorm j v.1 + M.contra2Bundle.hNorm (j - 1) v.2

/-- Separate closed piece of the gluing problem. We ask for estimates
at full gluing regularity and above. -/
structure Background where
  u : CData M
  reg (j) : 1200 ≤ j → EMem M j u
  pos : ∀ p, (u.1 p).PosDef
  eqn : ePhi M 0 u = 0
  solver : (M → Y) → CData M
  solver_zero : solver 0 = 0
  solver_mem (j) : 1200 ≤ j → ∀ f, (yBundle M).IsH (j - 2) f → EMem M j (solver f)
  solver_bound (j) : 1200 ≤ j → ∃ C : ℝ,
    ∀ f g, (yBundle M).IsH (j - 2) f → (yBundle M).IsH (j - 2) g →
      eNorm M j (solver f - solver g) ≤ C * (yBundle M).hNorm (j - 2) (f - g)
  solves (j) : 1200 ≤ j → ∀ f, (yBundle M).IsH (j - 2) f →
    ∀ c ∈ M.charts, ∀ x ∈ c.box,
      dphi 0 (ecoord M c u) (ecoord M c (solver f)) x = (yBundle M).coord c f x

end ClosedPrep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
