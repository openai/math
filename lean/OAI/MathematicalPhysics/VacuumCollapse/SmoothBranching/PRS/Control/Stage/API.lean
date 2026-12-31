module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlStageFlame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job.StageValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Node
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace

/-!
# Combined WKB games

The concrete assembly of all focus-interior and exterior histories.
Contract: production of tracks, synchronizing prescribed tips, and
arbitrary finite-order responses to jobs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Stab.Laser Stab.Laser.GlobalK Stab.Laser.Polar Games

/-- Record of all cells at one expansion parameter value. -/
abbrev Book := Team UnitID Shop.State Optic.Film

def node (w : Theater) : Node UnitID Shop.State Optic.Film where
  v := w.venue
  iView := fun i => Through.view (w.site.inlet i)
  eView := w.site.eView
  interior i := Through.slate (w.venue.harbor i) (w.site.lamp i)
  exterior := Optic.slate w

abbrev slate (w : Theater) : Slate Book := (node w).slate

def brief (w : Theater) (d : Hy Gain) (j : Job) : Brief UnitID Shop.State Optic.Film where
  uses := (Optic.Ask.reply j).cue.uses w.site
  interior q := Through.trial (w.venue.harbor q.idx) (w.site.lamp q.idx) d
    (Optic.Ask.reply j).kind (Optic.force w (.reply j) q.val)
  exterior := Optic.trial w d j

abbrev trial (w : Theater) (d : Hy Gain) (j : Job) : Trial Book (Bool → Book) :=
  (brief w d j).trial (node w)

class API : Prop where
  writes : ∃ make : Settle → Maker Book, ∀ w : Theater, w.Online →
    (slate w).Law Way.L ∧ (slate w).Productive Way.L (make w.settle)
  responds {w : Theater} {d : Hy Gain} {j : Job} :
    w.Online → Limited d → j.Valid w d →
    (trial w d j).Achievable Way.L (slate w) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage
