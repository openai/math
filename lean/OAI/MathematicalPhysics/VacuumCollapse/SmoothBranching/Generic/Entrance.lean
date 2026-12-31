module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets

/-!
# Features for stages of the genericity argument

Basic geometry at every point and visibility from the gallery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cal Stab

/-- The direction has a label with angular position nonzero, position
in the box for the available tape perturbations. -/
structure Spot {θ : Turf} (τ : Take θ) (R : ℝ) (z : V 4) (q : V 3) : Prop where
  has : Frame.HasLabel τ.I τ.rates (fun t => (τ.slots t).1) (z 0) (sp z, q)
  angle : sp (Frame.label τ.I τ.rates (fun t => (τ.slots t).1) (z 0) (sp z, q)).1 ≠ 0
  box : (Frame.label τ.I τ.rates (fun t => (τ.slots t).1) (z 0) (sp z, q)).1 ∈
    interior (Page.box R)

class Entrance [Stadium] [SiteCore] [SiteData] : Prop where
  basic {u : Arena} : u.Good → u.a.Basic u.s u.R u.U u.V
  pos {u : Arena} : u.Good → 0 < u.R
  story {u : Arena} {p} : u.Good → u.Has p → Story u.env true (u.star p).toShow
  k {u : Arena} {p} : u.Good → u.Has p → (u.star p).k = 0
  site {u : Arena} {p} : u.Good → u.Has p → SiteGood u.env true (u.star p).site
  keyed {u : Arena} {p} : u.Good → u.Has p → Keyed u.env (u.star p).site (u.star p).cmd
  grand {u : Arena} {p} : u.Good → u.Has p → Grand u.env true (u.star p).site u.gallery
  labelDir {u : Arena} {p z q q'} : u.Good → u.Has p → (z, q) ∈ closure u.gallery →
    dir q' = dir q → Spot (u.star p).toTake u.R z q'

namespace Arena.Good

export Entrance (basic pos story k site keyed grand labelDir)

variable [Stadium] [SiteCore] [SiteData] [Entrance] {u : Arena} {p : Page}

theorem cast (h : u.Good) (hp : u.Has p) : (u.star p).Cast u.s (u.a.feed u.s p) :=
  h.basic.cast _ hp

theorem chamber (h : u.Good) (hp : u.Has p) {z : SmoothBranching.V 4} (hz : rad (sp z) ≤ 0.133) :
    (u.star p).site.i z = (u.star p).I z :=
  (h.story hp).mantle.i z hz

theorem eqOn (h : u.Good) (hp : u.Has p) :
    Set.EqOn (u.star p).site.i (u.star p).I keyhole := by
  intro z hz
  exact h.chamber hp ((show rad (sp z) < 0.130 from hz).le.trans (by norm_num))

theorem label (h : u.Good) (hp : u.Has p) {z q} (hz : (z, q) ∈ closure u.gallery) :
    Spot (u.star p).toTake u.R z q :=
  h.labelDir hp hz rfl

end Arena.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
