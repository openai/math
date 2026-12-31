module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# Raw crossing property

Cf. Xe1. A path of actual stations, vacuum through the cap,
with split at the first end (favorably accessible from the
anchor), clear at the other. The header and regularity invariants
are as for calibration, except there is no distinction of real
and fake metrics.

This is used just before pin-rank preparation and the calibration
procedure. In particular, at this point:

* we don't need the skewness/winding preparation or separate red
  curvature mark;
* the regularity requested here needn't be the final `.95S`
  of Xe3 (restoration need not be done along the raw path);
* we use the same sector tests on both branches.

A single period works for the path. In the unpinned variant, only
an actual station (with walk to the anchor) is needed: use the
constant path, since "clear" is automatic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cal Cyl

def Crossing [SiteCore] (k : ℕ) (φ : Farm) : Prop :=
  ∃ p : ℕ, ∃ g : ℝ → Cyc p k (EAlg.Ten ℝ), Continuous g ∧
    (∀ t, Dwells φ 0.202 ⟨p, (g t).val, (g t).val⟩) ∧
    PlusAccess φ.zone φ.anchor p (g 0).val ∧
    Clear φ.zone p (g 1).val

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
