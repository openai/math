module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams

/-!
# Comoving labels of beams

A beam has a comoving label with nonzero angular position. Cf. Hb2,
Hc3–4. This past reading is insensitive even to changes outside a
small chamber (here: radius .106). Used to choose page support
for probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Frame Cal
open scoped Matrix.Norms.Elementwise

namespace Stab.Laser.Ray

class LabelAPI [SiteCore] : Prop where
  hasLabel {φ : Farm} {R : ℝ} {s : Shell} {r : Rates} {slot : ℝ → Slot φ.θ.a} {z p} :
    Header φ R s → Aligned s.P s.i r slot → seam slot = s.red 0 →
    (∀ t, ContDiffAt ℝ (φ.θ.a + 20 : ℕ) s.i ((slot t).pt t)) → Beam φ s z p →
      HasLabel s.i r slot (z 0) (sp z, p)
  angle_ne {φ : Farm} {R : ℝ} {s : Shell} {r : Rates} {slot : ℝ → Slot φ.θ.a} {z p} :
    Header φ R s → Aligned s.P s.i r slot → seam slot = s.red 0 →
    (∀ t, ContDiffAt ℝ (φ.θ.a + 20 : ℕ) s.i ((slot t).pt t)) → Beam φ s z p →
      sp (label s.i r slot (z 0) (sp z, p)).1 ≠ 0
  label_copy {φ : Farm} {R : ℝ} {s : Shell} {r : Rates} {slot : ℝ → Slot φ.θ.a} {z p} :
    Header φ R s → Aligned s.P s.i r slot → seam slot = s.red 0 →
    (∀ t, ContDiffAt ℝ (φ.θ.a + 20 : ℕ) s.i ((slot t).pt t)) → Beam φ s z p →
      ∀ g : Bichar.Met, (∀ x, rad (sp x) < 0.106 → g x = s.i x) →
        Frame.Label g r slot (z 0) (sp z, p) (label s.i r slot (z 0) (sp z, p))

end Stab.Laser.Ray

namespace Cal.Header
export Stab.Laser.Ray.LabelAPI (hasLabel angle_ne label_copy)
end Cal.Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
