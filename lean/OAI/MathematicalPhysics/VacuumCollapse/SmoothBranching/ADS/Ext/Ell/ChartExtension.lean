module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.HarborClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber

/-!
# From the bolt to a horizon-penetrating chart

Output interface, formulated for the response function in the situation
of vanishing sources near the inner edge of the belt and exact gauge
recovery (divergence-free source).

Pass in an exterior belt error estimate at any infinitesimal scale,
including one much better than the cap on sources. Get an estimate at
the **same** scale up to and across what would be the horizon in the
Kerr model. Both metrics for comparison are returned in matched EF-type
charts, with logarithmic time shift and small screw as needed for gluing
to exterior fields.

The radii, e.g. 2.75 in the conclusion, leave slack for gluing and are
in core units with Schwarzschild radius 2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Ax Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Chart

structure Clear [Respond] (h a Λ : ℝ) (S : FieldM) (H : FieldV) : Prop where
  safe : Safe h a Λ S H
  zero : ∀ p : V 4, srad p ≤ 2.78 → S p = 0 ∧ H p = 0
  div : ∀ p ∈ belt, EE.Spot.divDen (cr h a Λ S H) S p = 0

/-- Regime of the horizon extension theorem. -/
structure ClearSky [Respond] (h a Λ C : Hy ℝ) (S : Hy FieldM) (H : Hy FieldV) : Prop where
  h_pos : Ev (0 < h)
  h_small : h ≺ 1
  a_pos : Ev (0 < a)
  a_small : a ≺ 1
  C_pos : Ev (0 < C)
  C_small : C ≺ 1
  cosmo : Λ ≲ C
  clear : Ev (Clear h a Λ S H)
  collar : ∀ p : Hy (V 4), Ev (srad p ∈ Set.Ioo 2.69 2.78) →
    JetAt .base 3 C (cr h a Λ S H - Kerr.bl a) p

def unitClock : HarborClock := ⟨1,0,1⟩

structure TightClock (C : Hy ℝ) (f : Hy HarborClock) : Prop where
  ratio : f.a - 1 ≲ C
  speed : f.b ≲ C
  mass : f.mass - 1 ≲ C

def efBelt (δ R : ℝ) : Set (V 4) :=
  {p | srad p ∈ Set.Icc (2 - 2 * δ) R}

structure Extended (δ R Λ : ℝ) (f : HarborClock) (b g : FieldM) : Prop where
  vacuum : ∀ p ∈ efBelt δ R, Seed.Chamber.Vacuum Λ g p
  toric : ∀ p ∈ efBelt δ R, ToricAt g p
  glue : ∀ p : V 4, srad p ∈ Set.Icc 2.4 R → g p = Coord.pullback f.cap b p

structure Extensions (δ : ℝ) (a Λ C : Hy ℝ) (f : Hy HarborClock)
    (b g k : Hy FieldM) : Prop where
  actual : Ev (Extended δ 2.75 Λ f b g)
  model : Ev (Extended δ 4.5 0 unitClock (Kerr.bl a) k)
  error : ∀ p : Hy (V 4), Ev (p ∈ efBelt δ 2.75) → AllJetAt .base C (g - k) p
  spin : ∀ p : Hy (V 4), Ev (p ∈ efBelt δ 4.5) → AllJetAt .base a (k - Align.schw) p

end Chart

open Chart

class WickTheory [Respond] : Prop where
  /-- Extension, with a (possibly problem-dependent) standard collar width. -/
  extend {h a Λ C : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} {f : Hy HarborClock} :
    ClearSky h a Λ C S H → TightClock C f →
    ∃ δ ∈ Set.Ioc (0:ℝ) 0.01, ∃ g k : Hy FieldM, Extensions δ a Λ C f (cr h a Λ S H) g k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
