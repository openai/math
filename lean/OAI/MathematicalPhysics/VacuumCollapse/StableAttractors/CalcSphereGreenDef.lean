module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpinDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Angular Green operators

On the two-sphere we use fixed kernels on Spin. Defining them by
specification makes the API independent of the explicit construction.
Centrality isn't required. The specification is a pair of identities
at the unit in Spin (`IsGreen`). Transport them by the action, doubling
the degree as dictated by `Spin.angLap_act`. See `Green` for proofs.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifted angular Laplacian. -/
def angShift {d : ℕ} (l : ℕ) (f : X d → E) (x : X d) : E :=
  angLap f x + angEig d l • f x

namespace Spin

/-- Difference of finite measures supported on the spin group. -/
structure Kernel where
  pos : Measure (X 4)
  neg : Measure (X 4)
  finite_pos : IsFiniteMeasure pos
  finite_neg : IsFiniteMeasure neg
  ae_pos : ∀ᵐ q ∂pos, q ∈ shell 4
  ae_neg : ∀ᵐ q ∂neg, q ∈ shell 4

attribute [instance] Kernel.finite_pos Kernel.finite_neg

instance : Nonempty Kernel :=
  ⟨⟨0, 0, inferInstance, inferInstance, by simp, by simp⟩⟩

def Kernel.eval (k : Kernel) (f : X 4 → E) : E :=
  (∫ q, f q ∂k.pos) - ∫ q, f q ∂k.neg

def Kernel.apply (k : Kernel) (f : X 3 → E) (x : X 3) : E :=
  k.eval fun q => f (act q x)

/-- A kernel pair implementing resonant projection and partial inverse. -/
def IsGreen (l : ℕ) (p g : Kernel) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : X 4 → E), COn 2 f (shell 4) →
    p.eval (angShift l f) = 0 ∧ g.eval (angShift l f) = f one - p.eval f

def green (l : ℕ) : Kernel × Kernel :=
  Classical.epsilon fun k => IsGreen l k.1 k.2

end Spin

/-- Projection to angular mode l. -/
def angProj (l : ℕ) (f : X 3 → E) : X 3 → E :=
  (Spin.green (2*l)).1.apply f

/-- Partial inverse for `angShift l`; no condition that this kills mode l. -/
def angSolve (l : ℕ) (f : X 3 → E) (x : X 3) : E :=
  (4 : ℝ) • (Spin.green (2*l)).2.apply f x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
