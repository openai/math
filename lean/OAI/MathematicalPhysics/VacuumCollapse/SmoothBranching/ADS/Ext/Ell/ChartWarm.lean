module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Germ

/-!
# Elliptic estimates before the horizon extension

Assume the reduced solution is in the regime for the horizon extension
theorem. Here is what we need from the elliptic solver: the Wick companion
used to pose regularity at the horizon, the equation there, and propagation
of error through the bolt (at the given scale, irrespective of source cap).
This is in the original bolt/exterior charts, **before** any analytic
continuation. No control behind the horizon is asserted here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ax Ultra
open scoped Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Chart

structure Inner (a Λ : ℝ) (b g : FieldM) (w : V 4 → CM₄) : Prop where
  exterior : ∀ p, srad p ∈ Set.Ioo 2 2.77 →
    Coord.IsMetricAt ∞ g p ∧ ToricAt g p ∧ Coord.ricci g p = Λ • g p
  agree : ∀ p, srad p ∈ Set.Icc 2.4 2.75 → g p = b p
  linked : Linked (k := .m) (center .m a g, w)
  wick_cd : ∀ y ∈ wickDom, ContDiffAt ℝ ∞ w y
  wick_symm : ∀ y ∈ wickDom, (w y).IsSymm
  wick_det : ∀ y ∈ wickDom, (w y).det ≠ 0
  red : ∀ y ∈ wickDom, DeT.red w (model a).2 0 y = (Λ : ℂ) • w y

structure Warm (a Λ C : Hy ℝ) (b g : Hy FieldM) (w : Hy (V 4 → CM₄)) : Prop where
  inner : Ev (Inner a Λ b g w)
  jets : ∀ δ : ℝ, 0 < δ → ∀ p : Hy (V 4), Ev (srad p ∈ Set.Icc (2+δ) 2.75) →
    AllJetAt .base C (g - base a) p
  wick : ∀ y : V 4, rho y = 0 → Reg.HAt 0.01 2 y (C⁻¹ • (w - (model a).2))

end Chart

open Chart

class WarmTheory [Respond] : Prop where
  warm {h a Λ C : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} :
    ClearSky h a Λ C S H →
    ∃ (g : Hy FieldM) (w : Hy (V 4 → CM₄)), Warm a Λ C (cr h a Λ S H) g w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
