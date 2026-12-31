module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickFrame

/-!
# Stage setting and inheritance

`Settle` is the **ordinary** part of the station data. It feeds the WKB construction
at vertices wherever we have to make an ordinary choice. `Theater` is the full
scenario for such a choice or an edge interpolation; it permits extra data (anchor)
which can be chosen at hypervertices.

`Inherits` describes keeping a vertex's sibling in a larger roster, possibly at a
larger period, for the purpose of rebasing. The background and damping can change,
but not germinally on the inherited rays and zoom regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra
open scoped Topology FastInstances FastInstances.Normed

/-- Ordinary part of the setting. -/
structure Settle where
  site : Site
  box : House.Box
  deriving Inhabited

open scoped Classical in
/-- Reserved region (for commands and tapes).

At a vertex in the unpinned construction we use an enlarged reserve, to cover
even diamonds that will be added later. -/
def Settle.reserve (p : Settle) (pinned : Prop) : Set (V 4) :=
  if pinned ∨ p.site.split then
    {x | ∃ i, p.site.has i ∧
      x ∈ putAt i.origin '' p.site.way.diamond i (15 * Way.L)}
  else House.tube p.site.ticks p.box.δ

/-- Reference station data. -/
structure Anchor where
  raw : Hy Fabric
  dRaw : Hy Render.VField
  toll : Hy ℝ
  exact : Hy Fabric

/-- Full WKB scenario, except for the sibling gains. -/
structure Theater extends Loc where
  box : Hy House.Box
  anchor : Anchor

/-- Projection to data used for ordinary choices. -/
def Theater.settle (w : Theater) : Hy Settle :=
  ⟨w.site, w.box⟩

/-- The associated desk. -/
def Theater.desk (w : Theater) : House.Desk where
  K := w.site.K
  p := w.site.ticks
  raw := w.anchor.raw
  exact := w.anchor.exact
  base := w.site.g
  dRaw := w.anchor.dRaw
  d := w.site.T
  toll := w.anchor.toll

/-- `s` retains `a`'s packets, including germs up to the required age. -/
structure Site.Copies (s a : Site) : Prop where
  wait (i : UnitID) : a.has i → s.wait i = a.wait i
  width (i : UnitID) : a.has i → s.width i = a.width i
  amplitude (i : UnitID) : a.has i → s.amplitude i = a.amplitude i
  stitch (i : UnitID) : a.has i → s.way.Stitch a.way i (8 * s.H i)
  germ (i : UnitID) : a.has i → ∀ x ∈ s.way.range i (8 * s.H i), s.T =ᶠ[𝓝 x] a.T

/-- Inheritance of the `b`-sibling from the `a`-vertex by the mixed station `w`. -/
structure Theater.Inherits (w a : Theater) (b : Bool) : Prop where
  solo : Ev (a.site.Solo b)
  split : Ev w.site.split
  height : Ev (w.site.height b = a.site.height b)
  ticks : Ev (a.site.ticks ∣ w.site.ticks)
  freq : Ev (a.site.K ≤ w.site.K)
  close : w.site.K - a.site.K ≺[w.scale.poly] 1
  base : CdNegl w.site.K (w.site.g - a.site.g)
  tilt : CdNegl w.site.K (w.site.T - a.site.T)
  inheritRows : Ev (w.site.Copies a.site)
  safe : Ev (w.site.way.Centered a.box.δ)

namespace Theater.Inherits

variable {w v : Theater} {b : Bool} (h : w.Inherits v b)
include h

theorem poly : w.scale.poly = v.scale.poly :=
  (RebaseKeys.budgets (s := w.scale) (t := v.scale) h.close).1

theorem sub : w.scale.sub = v.scale.sub :=
  (RebaseKeys.budgets (s := w.scale) (t := v.scale) h.close).2

theorem a_le : Ev (w.scale.a ≤ v.scale.a) := by
  filter_upwards [v.scale.K_pos, h.freq] with _ hp hf
  exact Real.rpow_le_rpow_of_nonpos hp hf (by norm_num)

theorem a_near : w.scale.a - v.scale.a ≺[w.scale.poly] 1 :=
  RebaseKeys.a_near (s := w.scale) (t := v.scale) h.close

theorem a_comparable : w.scale.a ≐ v.scale.a :=
  RebaseKeys.a_comparable (s := w.scale) (t := v.scale) h.close

end Theater.Inherits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
