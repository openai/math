module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Invariants of attachments
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped ContDiff

class InvariantAPI : Prop where
  equiv {M M' N N' : Mfd 4} {g : Lor M} {g' : Lor M'} {R : Set M} {R' : Set M'}
      {F : M → M'} {G : M' → M}
      {a : Attachment M N} {a' : Attachment M' N'} {short short' : Prop} :
    g.Regular ∞ R → g'.Regular ∞ R' →
    g.IsoEmb g' ∞ R R' F → g'.IsoEmb g ∞ R' R G → InvOn G F R R' →
    a.Valid g R short → a'.Valid g' R' short' →
    F '' a.visible = a'.visible ∧ g.kretsch '' a.visible = g'.kretsch '' a'.visible

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
