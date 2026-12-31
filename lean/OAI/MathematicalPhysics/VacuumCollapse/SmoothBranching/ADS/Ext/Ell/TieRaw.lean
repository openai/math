module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Nominal

/-!
# Supported stress tie

We want to solve a divergence equation for a stress source B supported in a
given waste basin W, **accounting also for** the response of the metric via
`cr`. We can handle two different parts of preexisting stresses (entering into
the divergence goal via the change of connection): one very small and one
supported in the terminal region.

We privilege one nominal metric (variable gd) for setting up transport along
paths; apart from this device, T is our baseline source, B is the correction
to be tied, and `cr ... (T+B) ...` is the metric we can then take.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra EE.Spot
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Difference of stress divergences, depending algebraically on S
in the region of interest. -/
def diffConn (g g₀ : FieldM) (S : FieldM) : FieldV :=
  divDen g S - divDen g₀ S

namespace Tie

/-- Scale h and anchor data. Two old stresses P and Vt (path and vertical).
Input force f. -/
structure Data where
  h : ℝ
  a : ℝ
  Λ : ℝ
  T : FieldM
  H : FieldV
  θ : ℝ
  W : Set (V 4)
  D : Set (V 4)
  gd : FieldM
  P : FieldM
  Vt : FieldM
  f : FieldV

section
variable [Respond]

namespace Data

def anchor (d : Data) : FieldM := cr d.h d.a d.Λ d.T d.H

def corrected (d : Data) (B : FieldM) : FieldM := cr d.h d.a d.Λ (d.T + B) d.H

end Data

structure Valid [Threshold] (d : Data) : Prop where
  fine : Fine d.h
  anchor : Allowed 0.01 (d.h ^ (0.01 : ℝ) / 2) d.h d.a d.Λ d.T d.H
  basin : Basin d.h d.θ d.W d.D
  nominal : NomCap d.h d.a d.θ d.gd
  close : X 0.01 d.h (d.θ ^ (5*tieLoss)) (d.anchor - d.gd)
  sourceP : SourceM d.P
  sourceVt : SourceM d.Vt
  sourceF : SourceV d.f
  supportP : Function.support d.P ⊆ d.W
  supportVt : Function.support d.Vt ⊆ d.D
  supportF : Function.support d.f ⊆ d.W
  smallP : Y 0.01 d.h (d.θ ^ (5*tieLoss)) d.P
  smallVt : Y 0.01 d.h (d.h ^ (0.01 : ℝ)) d.Vt
  smallF : Y 0.01 d.h (d.θ ^ (10*tieLoss)) d.f

structure Goal (d : Data) (B : FieldM) : Prop where
  source : SourceM B
  support : Function.support B ⊆ d.W
  bound {C : ℝ} : Y 0.01 d.h C d.f → Y 0.01 d.h (C / d.θ ^ tieLoss) B
  safe : Safe d.h d.a d.Λ (d.T + B) d.H
  equation : divDen (d.corrected B) B =
    d.f - diffConn (d.corrected B) d.anchor (d.P + d.Vt)

end

/-- The additional `tame` criterion below is useful e.g. when f has been
arranged flat and we need a flat correction with an **exact** divergence
equation for sealing. -/
structure Works [Respond] [Threshold] (solve : Data → FieldM) : Prop where
  goal (d : Data) : Valid d → Goal d (solve d)
  tame [Zoom] (d : Hy Data) :
    Ev (Valid d) →
    (∃ t : K, Reads t d.θ ∧ t ≠ 0) →
    TameZ d.gd kBelt →
    TameZ d.T (Set.univ : Set (KV 4)) →
    TameZ d.H (Set.univ : Set (KV 4)) →
    TameZ d.P (Set.univ : Set (KV 4)) →
    TameZ d.Vt (Set.univ : Set (KV 4)) →
    TameZ d.f (Set.univ : Set (KV 4)) →
    TameZ (solve d) (Set.univ : Set (KV 4))
  rate [Zoom] (d : Hy Data) (w : ℝ) :
    Ev (Valid d) →
    (∃ t : K, Reads t d.θ ∧ ExactPrice 0 t) →
    RateZ d.gd kBelt 0 0 →
    0 ≤ w →
    RateZ d.T (Set.univ : Set (KV 4)) 0 w →
    RateZ d.H (Set.univ : Set (KV 4)) 0 w →
    RateZ d.P (Set.univ : Set (KV 4)) 0 w →
    RateZ d.Vt (Set.univ : Set (KV 4)) 0 w →
    RateZ d.f (Set.univ : Set (KV 4)) 0 w →
    RateZ (solve d) (Set.univ : Set (KV 4)) 0 w

end Tie

class TieRawTheory [Respond] [Threshold] : Prop where
  raw : ∃ solve, Tie.Works solve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
