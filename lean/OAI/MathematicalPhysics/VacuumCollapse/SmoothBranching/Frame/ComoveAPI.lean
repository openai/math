module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI

/-!
# Hamiltonian dynamics in comoving coordinates: API

At any finite time, the alignment gives a Hamiltonian change
of frame. Here `Aligned.motion` gives the derivative of comoving
phase along rays. This is the dynamics used in the zoom construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

/-- Hamiltonian vector corresponding to a differential. -/
def hamVec (d : Phase →L[ℝ] ℝ) : Phase :=
  (fun i => d (0, Pi.single i 1), fun i => -d (Pi.single i 1, 0))

variable {a : ℕ}

/-- Hamiltonian vector field of `movingH`. -/
def movingField (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (l : Phase) : Phase :=
  hamVec (fderiv ℝ (movingH g r s t) l)

structure Motion (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop where
  left (t : ℝ) : Function.LeftInverse (ofComoving r s t) (comoving r s t)
  right (t : ℝ) : Function.RightInverse (ofComoving r s t) (comoving r s t)
  domain (t : ℝ) (l : Phase) :
    (t, ofComoving r s t l) ∈ Bichar.domain g ↔
      Regular g (tx t (ofComoving r s t l).1) ∧ l.2 ≠ 0
  cd {t : ℝ} {l : Phase} (h : (t, ofComoving r s t l) ∈ Bichar.domain g) :
    ContDiffAt ℝ 2 (Function.uncurry (movingH g r s)) (t, l)
  deriv {t₀ t : ℝ} {e : Phase} (h : Lives g t₀ e t) :
    HasDerivAt (fun u => comoving r s u (ray g t₀ e u))
      (movingField g r s t (comoving r s t (ray g t₀ e t))) t

class ComoveAPI : Prop where
  motion {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} :
    Aligned P g r s → Motion g r s

namespace Aligned
export ComoveAPI (motion)
end Aligned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
