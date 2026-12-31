module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlStageFlame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# The geometry qualifies for interior games

Contract: any online theater projects to the required zoom geometry
and beam lamp parameters at every active tile (even at echoes).
The interior problems agree **identically** for echoed tiles and
for tiles retained in inheritance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Stab.Laser.GlobalK Games

class Setup : Prop where
  core {w : Theater} (hw : w.Online) {i : Hy UnitID} :
    Ev (w.site.has i) → (w.venue.harbor i).Core
  flux {w : Theater} (hw : w.Online) {i : Hy UnitID} :
    Ev (w.site.has i) → (w.venue.harbor i).FluxOK
  ready {w : Theater} (hw : w.Online) {i : Hy UnitID} :
    Ev (w.site.has i) → Through.Ready (w.venue.harbor i) (w.site.lamp i)
  echo {w : Theater} (hw : w.Online) :
    Ev (∀ i, w.site.has i → ∀ n : ℤ,
      w.site.inlet (i.shift (n * w.site.ticks)) = w.site.inlet i ∧
      w.site.lamp (i.shift (n * w.site.ticks)) = w.site.lamp i)
  copy {w v : Theater} (hw : w.Online) (hv : v.Online) {b : Bool} :
    w.Inherits v b →
      Ev (∀ i, v.site.has i →
        w.site.inlet i = v.site.inlet i ∧ w.site.lamp i = v.site.lamp i)

lemma Setup.sharp [Setup] [Through.Light]
    {w : Theater} (hw : w.Online) {i : Hy UnitID} (hi : Ev (w.site.has i))
    {d : Hy Gain} (hd : Limited d) :
    Through.Sharp (w.venue.harbor i) (w.site.seed d i) :=
  Through.Light.sharp (Setup.core hw hi) (Setup.flux hw hi) (Setup.ready hw hi) hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage
