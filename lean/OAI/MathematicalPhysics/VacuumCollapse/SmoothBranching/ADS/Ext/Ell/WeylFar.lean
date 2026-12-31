module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Input data for stationary AF normalization

This file specifies what is needed from the compact source solver for the
asymptotically flat part of the construction.

In the problem with Λ=0, with conserved sources supported in a smaller
annulus, we use the response also on the entire end. If on an intermediate
belt the response agrees closely with Kerr (through a **few** derivatives),
we need this agreement also on the end in a conormal class. Thus it is
the *actual size* on this belt that controls the error; losses from estimates
from source data could be too expensive here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EE.Spot Ax

/-- Unnormalized AF data, in a vacuum region. Conormal remainder with
0.8 decay and size C relative to Kerr. -/
structure FarData (a C : Hy ℝ) (g : Hy FieldM) : Prop where
  spin : a ≺ 1
  small : C ≺ 1
  pos : Ev (0 < C)
  metric : Ev (∀ x, 3.8 ≤ srad x →
    IsMetricAt g x ∧ ricci g x = 0 ∧ ToricAt g x ∧ ReversibleAt g x)
  decay (x : Hy (V 4)) (hx : Ev (3.8 ≤ srad x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (g - Kerr.bl a) x‖ ≲ C * srad x ^ (-0.8 - j : ℝ)

structure FarSource [Respond] (h a : ℝ) (S : FieldM) (H : FieldV) : Prop where
  safe : Safe h a 0 S H
  short : ∀ x, 3.45 ≤ srad x → S x = 0 ∧ H x = 0
  conserved : Set.EqOn (divDen (cr h a 0 S H) S) 0 belt

class FarTheory [Respond] : Prop where
  decay {h a C : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} :
    Ev (0 < h) → h ≺ 1 → Ev (0 < C) → C ≺ 1 →
    Ev (FarSource h a S H) →
    (∀ x : Hy (V 4), Ev (srad x ∈ Set.Icc 3.65 4.4) →
      JetAt Budget.base 3 C (cr h a 0 S H - Kerr.bl a) x) →
    FarData a C (cr h a 0 S H)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
