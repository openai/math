module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.JetMatrix

/-!
# Finite-equation comparison body
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol P3.Precision

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}

/-- Feasible body for finite jump equations. Parameters `k` and `N`
for slope of truncation and precision, respectively. -/
def jumpBody {m : Type} [Finite m] [DecidableEq m] (p : End W)
    (T : Matrix m m (End (Formal.of W))) (h : Matrix m Unit (End (Formal.of W)))
    (c r : ℂ) (k N : ℕ) : W.obj.Part :=
  feasibleMat (residual p T h c r (k*N+1)) (.inl ()) (Real.exp (-N)) + W.ball (Real.exp (-N))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
