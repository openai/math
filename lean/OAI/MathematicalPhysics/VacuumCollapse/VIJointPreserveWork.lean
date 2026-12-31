module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.VIJointMiddleWorkspace

/-!
# The visible payload on the pilot mission
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace SmoothBranching.World.Workspace
open Set

variable (w : Workspace)

/-- Visibility within the MG workspace covered with its boundary. -/
def lit := {x ∈ w.preC ∩ w.P | w.h.Visible (w.preC ∩ w.P) w.preC x}

/-- Strictly black, and beyond the fold. -/
def hidden := ((w.preC ∩ w.P) ∩ {x | 0 < w.fold x}) \ closure w.lit

def eh := frontier w.lit ∩ (w.preC ∩ w.P)

end SmoothBranching.World.Workspace

namespace BlackHoleFormation.Joint
open SmoothBranching
open Set Filter SmoothBranching.World Physical

class WinRefined [Worlds] [Skies] : Prop where
  ok : ∀ᶠ n in atTop, Refined (Worlds.w n) (Skies.sky n)

class WinCreased [Worlds] [Skies] : Prop where
  ok : ∀ᶠ n in atTop, Creased ((Skies.sky n).cut (Worlds.w n).preC)

class WinEH [Worlds] : Prop where
  ok : ∀ᶠ n in atTop,
    let w := Worlds.w n
    Generators w.g (w.preC ∩ w.P) w.eh

class WinEHExpands [Worlds] : Prop where
  ok : ∀ᶠ n in atTop,
    let w := Worlds.w n
    Fan.Expands w.g (w.preC ∩ w.P) w.eh

class VisibleWin [Worlds] : Prop where
  certificate : ∀ᶠ n in atTop,
    let w := Worlds.w n
    w.mission.Valid ∧ ∃ a A W s γ,
      Preserve.Certificate w.mission.toRegion w.hidden a A W s γ ∧ a.seen = w.lit

lemma VisibleWin.ok [Worlds] [VisibleWin] : ∀ᶠ n in atTop,
    let w := Worlds.w n
    Preserve.Payload w.mission.toRegion w.hidden := by
  refine VisibleWin.certificate.mono ?_
  rintro n ⟨_, _, _, _, _, _, c, _⟩
  exact ⟨_, _, _, _, _, c⟩

lemma VisibleWin.ok_full [Worlds] [VisibleWin] [Preserve.API] : ∀ᶠ n in atTop,
    let w := Worlds.w n
    ∃ a : Account w.mission, a.Visible ∧ a.vis = w.lit := by
  refine VisibleWin.certificate.mono ?_
  rintro n ⟨x, _, _, _, _, _, c, v⟩
  exact (Preserve.API.expose x c).imp fun _ h => ⟨h.1, h.2.trans v⟩

end BlackHoleFormation.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse
