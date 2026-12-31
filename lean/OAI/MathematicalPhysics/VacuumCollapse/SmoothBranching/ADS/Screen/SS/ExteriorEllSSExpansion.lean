module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear

/-!
# AF expansion for the stationary screen solves

A decaying solution with expanding data itself has an expansion, starting at
degree \(-1\) (with log dependence). Compare ADS. Also
basic mapping properties of operators used in the expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext

section

variable [Zoom]

def AFlat (h : Ten) : Ten := EE.Spot.linEinstein 0 (fun _ => keta 4) h

def DFlat (h : Ten) : Vec := EE.Spot.divCov (fun _ => keta 4) h

def LFlat (X : Vec) : Ten := EE.Spot.lieCov X (fun _ => keta 4)

/-- Ear behavior of the stationary differential operators. -/
structure EarOps (p : Pilot) (w a : ℝ) (T : K) : Prop where
  metric : Ear w a T (-1) (p.g - fun _ => keta 4)
  inv_metric : Ear w a T (-1) (fun x => (p.g x)⁻¹ - keta 4)
  A_ear {h : Ten} {k} :
    Ear w a T k h → Ear w a T (k - 2) (A p h) ∧ Ear w a T (k - 3) (A p h - AFlat h)
  D_ear {h : Ten} {k} :
    Ear w a T k h → Ear w a T (k - 1) (D p h) ∧ Ear w a T (k - 2) (D p h - DFlat h)
  L_ear {X : Vec} {k} :
    Ear w a T k X → Ear w a T (k - 1) (L p X) ∧ Ear w a T (k - 2) (L p X - LFlat X)
  LY_ear (v : KV 4) : Ear w a T (-2) (L p (Y v))

/-- Expansion at infinity. -/
structure Expansion (p : Pilot) (w a : ℝ) (T : K) : Prop where
  ten {h f : Ten} {q} :
    TenOK w h → BoundAF w 0 0.8 q h → Set.EqOn (App p h) f (extAF w) →
    Ear w a T (-3) f → Ear w a T (-1) h
  vec {u f : Vec} {q} :
    VecOK w u → BoundAF w 0 0.8 q u → Set.EqOn (rough p u) f (extAF w) →
    Ear w a T (-3) f → Ear w a T (-1) u

end

class EarOpsTheory : Prop where
  ops : ∀ [Zoom] {p : Pilot} {w a : ℝ} {T : K},
    Okay p w → 0 ≤ a → a ≤ w → 1 ≤ T → EarOps p w a T

class ExpansionTheory : Prop where
  expansion : ∀ [Zoom] {p : Pilot} {w a : ℝ} {T : K},
    Okay p w → 0 ≤ a → a ≤ w → 1 ≤ T → Expansion p w a T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
