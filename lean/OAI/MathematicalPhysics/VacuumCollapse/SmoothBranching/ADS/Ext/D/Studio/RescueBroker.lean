module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Calls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueCard

/-!
# Rescue options in a cabinet

Availability of constrained rescue on an untiled pen of an era studio.
The same roster can offer many options. Thus various customers can rescue
on different pens or batches, each producing an edit (or a parameterized
family of edits) within this one roster. Cf. ADS (D, T).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast]

/-- Service at one cell, wing, batch index; optionally also drive. -/
def Cabinet.booth [Zoom] [Pen.Press] [Pen.Chief] (b : Cabinet)
    (R : Sky → Sky → Rotate.Iso → Prop) (l : Year.Cell) (e : Bool)
    (t : Fin b.staff.size) (iso : Bool) : Rescue.Booth b.studio where
  wing a := ((b.lobby a).stave l).wing e
  slots := b.slots l e (false,t) ∪ {m | iso = true ∧ m ∈ b.slots l e (true,t)}
  sync := R

class RescueTheory [Pen.Press] [Pen.Chief] : Prop where
  hardCard [Zoom] {b : Cabinet} (h : b.Open)
      (R : Sky → Sky → Rotate.Iso → Prop) (l : Year.Cell) (e : Bool)
      (t : Fin b.staff.size)
      (hsync : ∀ a a' i, R a a' i → b.Facing a a' i)
      (hl : b.enabled l (false,t))
      (hplain : (b.scene.aux l).tiled = false)
      (hr : ∀ a x, Rescue.InApron (((b.lobby a).stave l).wing e) 1 x →
        Price (b.y.x * c 190) (Raw.E b.Λ (b.venue a) x)) :
    Rescue.HardCard b.drive b.y l.rank (b.booth R l e t false)
  card [Zoom] {b : Cabinet} (h : b.Open)
      (R : Sky → Sky → Rotate.Iso → Prop) (l : Year.Cell) (e : Bool)
      (t : Fin b.staff.size)
      (hsync : ∀ a a' i, R a a' i → b.Facing a a' i)
      (hl : b.enabled l (false,t))
      (hplain : (b.scene.aux l).tiled = false)
      (hdrive : b.enabled l (true,t))
      (hmute : Pen.muted (true,t) = false)
      (hrank : l.rank.val < 4) :
    Rescue.Card b.drive b.y l.rank (b.booth R l e t true)

namespace Cabinet.Open
export RescueTheory (hardCard card)
end Cabinet.Open

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
