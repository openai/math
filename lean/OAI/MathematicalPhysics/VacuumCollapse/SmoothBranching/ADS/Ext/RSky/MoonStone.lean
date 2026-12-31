module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Whirls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale

/-!
# One high-inclination window per generation

For every positive generation of the compact iteration there is a
long-window approximate photon invariant. The guarantee applies even
after small metric changes (such as the remaining renewals).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section

noncomputable section

open Sky.Photon Silo Stage Ultra
open scoped Matrix.Norms.Elementwise

def window (ε s L : ℝ) (g : Field4) : Prop :=
  ∃ G : Pt → V 3, ∀ z : Pt,
    z.1 ∈ Ax.polarDom → z.1 2 = 3 → z.2 1 = 0 → J z = 1 →
    z.2 0 ≤ -0.097 → |z.1 0| ≤ L → |z.1 1| ≤ L → HighAt ε s L g G z

def robust (ε s L δ : ℝ) (b : Field4) : Prop :=
  ∀ g : Field4, (∀ x : V 4, 0.089 ≤ R s x → R s x ≤ 2.01 → |x 0| ≤ L →
    DifferentiableAt ℝ g x ∧ jnorm 1 (g - b) x ≤ δ) → window ε s L g

variable [Request] [Design] [Forecast] [Block] [Warden.Home]

def Stone : NoteTest :=
  fun p _ old _ _ =>
    p.lane = .main → 0 < p.mark.i →
      letI : UIdx := p.world
      robust (d ^ s 190) photonWidth (p.mark.X ^ p.mark.page.v 219)
        (p.mark.X ^ p.mark.page.v 220)⁻¹ (Warden.Home.bed p old)

stage_note Stone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
