module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Operator

/-!
# Scaled comoving metric

See `ShellCov` for properties, `Frames` for implementation.
Component scaling corresponds to a frame pullback: the pushed-forward
comoving frame has spatial widths d (vertical) and √d (angular).
So for example dividing by d is exactly right on the angular block.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- Actual comoving covariant metric, weighted in angular variables
and divided by depth d (cf. frame weights in scaled operator). -/
def scaledCov (b : Rates) (τc : ℝ) (g : GField) (x : X 4) : Mat 4 :=
  let d := depth b τc (x 0)
  fun i j => sVec b d i * sVec b d j *
    pullMetric (com focus b τc) g x i j / d

/-- Leading metric. Keeps only tz,zt and angular block of aligned metric. -/
def covModel (m : Mat 4) : Mat 4 :=
  Fin.cons (X.cons 0 (X.cons (m 0 1) 0))
    (Fin.cons (X.cons (m 1 0) 0)
      (fun i => X.cons 0 (X.cons 0 (fun j => m i.succ.succ j.succ.succ))))

/-- Leading scaled covariant metric, evaluated at the axis of the aligned chart. -/
def leadingCov (g : GField) (t : ℝ) : Mat 4 :=
  covModel (g (X.cons t focus))

namespace Shell

variable {n : ℕ} (T : Shell n)

/-- Actual scaled covariant metric. -/
def scm (g : ℋ (X n → GField)) : ℋ (X n → GField) :=
  fun p => scaledCov T.b T.τc (g p)

/-- Error from model. -/
def scmErr (g g₀ : ℋ (X n → GField)) : ℋ (X n → GField) :=
  fun p x => T.scm g p x - leadingCov (g₀ p) (x 0)

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
