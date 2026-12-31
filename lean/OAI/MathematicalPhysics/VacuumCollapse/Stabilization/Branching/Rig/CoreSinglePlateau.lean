module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMCorePlateau
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Single pulse specifications are plateaux

Rules to use in the `plateau` tactic. In particular the requirements to pass
from the single pulse construction to the build are presentable by countably
many internal conditions. We will use this in going to deep scales.

All rules permit internal families; for the Singly specifications, depth
and bench may themselves vary (pointwise; `weak` fixed).
-/

set_option autoImplicit false
public section

open scoped Extensions.Matrix SmoothBranching.Ultra.Plateau.Tac
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.EAlg SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Zoom
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable [Zoom] [Early] {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Phase
open SmoothBranching.Rig.Phase

lemma plat_slack (z : Hy (α → V 4)) (f g : Hy (α → ℝ)) :
    Plateau (fun x : Hy α => f x ≲[slack (z x)] g x) :=
  Plateau.bound_subpow (fun x => b⁻¹ * M (z x)) f g (fun _ =>
    b_huge.mono (b_huge.pos.mono fun h => le_mul_of_one_le_right h.le
      (le_add_of_nonneg_right (rad_nonneg _))))

lemma plat_radiating (f : Hy (α → Tensor)) : Plateau (fun x : Hy α => Radiating (f x)) := by
  plateau [plat_slack]

lemma plat_base (p : Hy (α → Profile)) (k₂ : Hy (α → Tensor)) :
    Plateau (fun x : Hy α => Phase.Base (p x) (k₂ x)) := by plateau [plat_radiating]

lemma plat_input (p : Hy (α → Profile)) (k : Hy (α → ℝ → Tensor)) :
    Plateau (fun x : Hy α => Input (p x) (k x)) := by plateau [plat_base, plat_radiating]

end Phase

namespace Pulse
open SmoothBranching.Rig.Pulse

lemma plat_seen (e : Hy (α → Eye)) (A : Hy (α → ℝ)) (f : Hy (α → V 4 → E)) :
    Plateau (fun x : Hy α => Seen subp (e x) (A x) (f x)) := by plateau [plat_allJet]

lemma plat_polar (r A : Hy (α → ℝ)) (f : Hy (α → Fabric)) (z : Hy (α → V 4)) :
    Plateau (fun x : Hy α => Polar subp (r x) (A x) (f x) (z x)) := by plateau [plat_seen]

lemma plat_ax (r A : Hy (α → ℝ)) (f : Hy (α → V 4 → E)) (z : Hy (α → V 4)) :
    Plateau (fun x : Hy α => Ax subp (r x) (A x) (f x) (z x)) := by plateau [plat_seen]

variable (k : Hy (α → ℕ)) (w : Bool) (per : Hy (α → ℕ)) (c₀ c B δ ρ Ch : Hy (α → ℝ))
    (Y : Hy (α → Kit → V 4 → V 4)) (patch : Hy (α → Kit → Lift → ConePatch))
    (u : Hy (α → Kit)) (j : Hy (α → ℕ)) (keys : Hy (α → Keys))
    (k₂ f₁ f₂ f : Hy (α → Fabric)) (z : Hy (α → V 4))

local notation "desk(" x ")" =>
  Bench.mk w (per x) (c₀ x) (c x) (B x) (δ x) (ρ x) (Ch x) (Y x) (patch x)

omit [Zoom] [Early] in
private lemma weak_eq (w y : Bool) : Plateau (fun _ : Hy α => ¬ w = y) := by plateau

lemma plat_verse :
    Plateau (fun x : Hy α => @Verse _ ⟨k x⟩ desk(x) (u x) (j x) (keys x)
      (k₂ x) (f₁ x) (f₂ x) (f x) (z x)) := by
  plateau [weak_eq, plat_seen, plat_polar, plat_ax]

variable (i : Hy (α → Lift)) (s : Hy (α → Suite))

lemma plat_tone :
    Plateau (fun x : Hy α => @Tone _ ⟨k x⟩ desk(x) (u x) (i x) (keys x) (s x) (z x)) := by
  plateau [weak_eq, plat_seen, plat_verse]

lemma plat_score :
    Plateau (fun x : Hy α => @Score _ desk(x) (u x) (j x) (keys x) (k₂ x)) := by
  plateau [weak_eq, Phase.plat_base, Phase.plat_input]

lemma plat_soloist :
    Plateau (fun x : Hy α => @Soloist _ ⟨k x⟩ desk(x) (u x) (keys x) (s x)) := by
  plateau [weak_eq, plat_tone, plat_score]

lemma plat_singly (a : Hy (α → Lot)) (song : Hy (α → Songs)) :
    Plateau (fun x : Hy α => @Singly _ ⟨k x⟩ desk(x) (a x) (song x)) := by
  plateau [plat_soloist]

end Pulse

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
