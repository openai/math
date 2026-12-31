module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset

/-!
# Tile coefficient decorations

We use sharp tile masks and fiberwise matrices (e.g., symbol values).
For weighted estimates use also the coefficient scale with frequency offset.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open Torus

variable {d : ℕ} (g : Grid d)

/-- Coefficient scale with frequency offset. -/
abbrev scaleR (R : ℝ) : HScale g.Coeff :=
  HScale.seq (fun t => wtR R t.2) (fun t => (t.1, -t.2))
    (fun _ => one_le_wtR _ _) (fun _ => Prod.ext rfl (neg_neg _)) (fun _ => wtR_neg _ _)

theorem scaleR_one : g.scaleR 1 = g.scale := by
  unfold scaleR scale
  congr 1
  rw [wtR_one]

/-- Tile mask. -/
def mask (A : Set g.Idx) (v : g.Coeff) : g.Coeff := A.indicator v

variable {ι κ : Type}

def maskV (A : Set g.Idx) (v : ι → g.Coeff) : ι → g.Coeff :=
  fun i => g.mask A (v i)

def fiber (v : ι → g.Coeff) (t : g.Idx) : ι → ℂ := fun i => v i t

variable [Fintype κ]

/-- Matrix action fiberwise. -/
def diagV (a : g.Idx → Matrix ι κ ℂ) (v : κ → g.Coeff) : ι → g.Coeff :=
  fun i t => (a t).mulVec (g.fiber v t) i

/-- Sample a matrix symbol; apply fiberwise. -/
def freezeM (a : (X d × X d) → Matrix ι κ ℂ) : (κ → g.Coeff) → (ι → g.Coeff) :=
  g.diagV (fun t => a (g.phase t))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
