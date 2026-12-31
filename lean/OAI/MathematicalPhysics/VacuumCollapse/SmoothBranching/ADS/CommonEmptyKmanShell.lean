module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Analytic continuation on closed shells

Spatial shells with time. The inner radius may also be zero (ball).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

/-- Sampling radially about a shell. This formula need not retract globally at
the origin when the inner radius is positive. -/
@[expose] def Seeley.inwardShell [Zoom] (a b : K) (x : Fin 4 → K) (t : K) : Fin 4 → K :=
  let s := krad (space x)
  vecT (x 0) ((Seeley.inwardIcc a b s t / s) • space x)

class KShellTheory : Prop where
  throughSet_shell [Zoom] {a b : K} {r} (ha : 0 ≤ a) (hab : a ≤ b) (hl : Low r (b - a))
      (ha' : a = 0 ∨ Low r a) :
    Seeley.ThroughSet (Seeley.inwardShell a b) r
      {p : Fin 4 → K | krad (space p) ∈ Set.Icc a b}

export KShellTheory (throughSet_shell)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
