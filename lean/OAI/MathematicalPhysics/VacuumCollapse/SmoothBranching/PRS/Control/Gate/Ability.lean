module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Slate

/-!
# Vertex choice interface

Ordinary vertex selection (`Press`). External connector certificates
via negligible-continuous two-parameter families. At zero gains the
connector metric is very close to the raw background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cyl Stab.Laser.GlobalK Games

abbrev Press := Settle → Bool → Fabric
abbrev Model := Theater → Hy Gain → Hy Fabric → Prop

structure Leaf (F : Model) (w : Theater) (f : Hy (Gain → Fabric)) : Prop where
  zero : CdNegl w.site.K (f 0 - w.site.g)
  forecast {d : Hy Gain} : Limited d → F w d (f d)
  micro {d e : Hy Gain} : Limited d → Limited e → ‖d - e‖ ≺[w.scale.poly] 1 →
    CdNegl w.site.K (f d - f e)

structure Printed (F : Model) (p : Press) : Prop where
  vertex (w : Theater) : w.Online → ∀ b : Bool, F w (Gain.tip b) (p w.settle b)
  leaf (w : Theater) : w.Online →
    ∃ f : Hy (Gain → Fabric), Leaf F w f ∧
      ∀ b : Bool, CdNegl w.site.K (f (Gain.tip b) - p w.settle b)
  edge (w : Theater) : w.Online →
    ∀ v : Bool → Theater, (∀ b, (v b).Online) → (∀ b, w.Inherits (v b) b) →
    ∃ f : Hy (Gain → Fabric), Leaf F w f ∧
      ∀ b : Bool, CdNegl w.site.K (f (Gain.tip b) - p (v b).settle b)
  single (w v : Theater) (b : Bool) :
    w.Online → v.Online → w.Inherits v b →
    ∃ g : Hy Fabric, F w (Gain.tip b) g ∧ CdNegl w.site.K (g - p v.settle b)

def Ability (F : Model) : Prop := ∃ p, Printed F p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate
