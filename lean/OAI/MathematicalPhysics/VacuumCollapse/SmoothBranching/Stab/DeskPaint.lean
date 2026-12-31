module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNMirror

/-!
# Rendering a station

See Xm. Input: geometric site with full rank disk at high regularity.
Output: station, with actual chamber playback and full play rank.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

public section

open Cal

class PaintAPI [SiteCore] [SiteData] [Stage] : Prop where
  paint {e : Env} {s : Site} :
    Legit e → SiteGood e false s →
    Rig.Disk e.farm (cap false) (97 * e.θ.S / 100 : ℕ) (e.job s.P) s →
    ∃ t, Rendered e false t

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
