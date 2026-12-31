module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate

/-!
# Screen reading

Physical reading of a state at a normalized null conormal in the
launch region. It depends only on the time component of the augmented
gradient variable. Below, conventions for exact calibration of this
reading against the action current. We use the actual metric screen
to avoid near-conformal approximations in this calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open CEFE Filter Matrix
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

def cov (θ : V 3) : V 4 := vecT (-1) θ

/-- Raised frame vector in internal components. -/
def ray (e : Mat 4 4) (θ : V 3) : V 4 :=
  e *ᵥ raised e (cov θ)

/-- Internal unit spatial direction. -/
def dir (e : Mat 4 4) (θ : V 3) : V 3 :=
  (ray e θ 0)⁻¹ • space (ray e θ)

def tf (e : Mat 4 4) (θ : V 3) (h : Mat 4 4) : Mat 3 3 :=
  scrTF (dir e θ) ((e⁻¹)ᵀ * h * e⁻¹)

def read (e : Mat 4 4) (θ : V 3) (v : State) : Mat 3 3 :=
  tf e θ (solderVar e (legPart (v.grad 0)))

/-- Flattened matrix. -/
def matrix (e : Mat 4 4) (θ : V 3) :
    Matrix (Fin 3 × Fin 3) Ix.State ℂ :=
  Matrix.of fun i j =>
    read e θ (Pack.state.symm (Pi.single j 1)) i.1 i.2

/-- Weight in the reading versus wave action. -/
def weightAt (z : ℝ) (e : Mat 4 4) (θ : V 3) : ℝ :=
  2 * z ^ 2 / (bias * e.det * raised e (cov θ) 0)

def weight (q : S3) := weightAt (S3.z q)

def regular (e : Mat 4 4) (θ : V 3) : Prop :=
  0 < e.det ∧ 0 < raised e (cov θ) 0 ∧ 0 < ray e θ 0

class API : Prop where
  tf_lin (e θ) : IsLinearMap ℝ (tf e θ)
  read_lin (e θ) : IsLinearMap ℝ (read e θ)
  tf_one (θ h) : tf 1 θ h = scrTF θ h
  apply_matrix (e θ v) :
    matrix e θ *ᵥ (fun i => (Pack.state v i : ℂ)) =
      fun i => (read e θ v i.1 i.2 : ℂ)
  regular_one (θ) : regular 1 θ
  regular_open : IsOpen {x : Mat 4 4 × V 3 | regular x.1 x.2}
  weight_one (q θ) : weight q 1 θ = 2 * S3.z q ^ 2 / bias
  weight_pos {q e θ} (hz : S3.z q ≠ 0)
    (h : regular e θ) : 0 < weight q e θ
  tf_smooth {e θ} (h : regular e θ) (w) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 × Mat 4 4 => tf x.1 x.2.1 x.2.2)
    (e, θ, w)
  read_smooth {e θ} (h : regular e θ) (v) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 × State => read x.1 x.2.1 x.2.2)
    (e, θ, v)
  matrix_smooth {e θ} (h : regular e θ) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 => matrix x.1 x.2)
    (e, θ)
  weightAt_smooth {e θ} (h : regular e θ) (z) : ContDiffAt ℝ ∞
    (fun x : ℝ × Mat 4 4 × V 3 => weightAt x.1 x.2.1 x.2.2)
    (z, e, θ)
  tf_kernel {e θ} (h : regular e θ) (hn : cov θ ⬝ᵥ raised e (cov θ) = 0)
    (a b : V 4) (r : ℝ) :
    tf e θ (vecMulVec (cov θ) a + vecMulVec b (cov θ) + r • solderMetric e) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen
