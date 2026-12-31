module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskDraft
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Rendering a station

See Xm. Input: geometric site with physical tangent ranks.
Output: station, with actual chamber playback and full play rank.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab

open Cal

class PaintAPI [SiteCore] [SiteData] [Stage] : Prop where
  paint {e : Env} {s : Site} {kit z d k} :
    Legit e → SiteGood e false s →
    Draft e s kit z d k →
    ∃ t, Rendered e false t

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
