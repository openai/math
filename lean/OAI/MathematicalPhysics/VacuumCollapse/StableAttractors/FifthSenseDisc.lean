module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScreenPoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSenseSZ

/-!
# Comparison discrepancy

See Screen. Frequencies in units of Q,
we use the same plus sign convention on both beams. Early launch
(`sender` false). Comparing this discrepancy at two spots on the same
ray cancels an unknown common response.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Ep
open Fifth Ray

variable [Epoch] [Cur]

/-- Position on a short ray (early printer). -/
def trialX (w : ℝ × Phase 3) : X 4 :=
  Ray.event w.1 (flow (print0 false) 0 0 w.1 w.2)

/-- Wave covector on the same ray. -/
def trialP (w : ℝ × Phase 3) : X 4 :=
  Ray.cov (print0 false (trialX w)) 0 (flow (print0 false) 0 0 w.1 w.2).2

/-- Rate of eikonal variation per unit time. -/
def phiRate (i : ℤ) (l : LF) (w : ℝ × Phase 3) : ℝ :=
  let x := trialX w
  let v := (print0 false x).inv.mv (trialP w)
  K.val ^ q * (ER.tensor (dCanon i l) x).bil v v / (2 * v 0)

/-- Eikonal variation from t=0 to t. -/
def rayPhi (i : ℤ) (l : LF) (w : ℝ × Phase 3) : ℝ :=
  ∫ t in 0..w.1, phiRate i l (t, w.2)

/-- Beam reading on an individual modulation (space-time covector). -/
def reading (i : ℤ) (l : LF) (f : Fibre) (x s : X 4) : ℂ :=
  let o := printObs i l f
  let ξ := K.val ^ q • (labelRows f x).mv s
  o.p (printBias i l) x ξ + Complex.I * Complex.ofReal (ξ ⬝ᵥ o.δY x)

/-- Trio for evaluating a split. -/
def trialTrio (loom : Loom) (x k : X 4) : Trio :=
  (print0 loom.sender x, (sight (loom.beam false)).cov x, (sight (loom.beam true)).cov x, k)

/-- Sum of readings minus the eikonal correction. -/
def trialDisc (i : ℤ) (l : LF) (z : Phase 3) (t r : ℝ) (loom : Loom) (xy : X 2) : ℂ :=
  let x := trialX (t, z)
  let T := trialTrio loom x (trialP (t, z))
  let U := fun j => reading i l (loom.beam j) x (r • T.part xy j)
  U false + U true - Complex.I * Complex.ofReal (r * rayPhi i l (t, z))

end Ep
end

namespace Fifth.Aim

/-- Comparison discrepancy at the central frequency and position
of one spot. -/
def disc [Epoch] [Cur] (a : Aim) (i : ℤ) (l : LF) (j : Fin 3) : ℂ :=
  Ep.trialDisc i l a.origin (a.time j) (a.L / Ep.K.val ^ Ep.q) (a.loom j) (a.xy j)

end Fifth.Aim

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
