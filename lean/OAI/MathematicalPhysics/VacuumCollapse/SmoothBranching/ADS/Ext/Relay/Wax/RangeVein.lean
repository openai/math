module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.VenueLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake

/-!
# Secancy in the first polar chamber

Secancy request (`Vein`) specific to pacing active polar lines:
two sufficiently close thin crossings must be exceedingly close,
even through different sheets. "Close" needn't be uniform
across launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Room.Polaris DSL Stave

variable [Request] [Design] [Forecast] [Block] [Grain] [Keel]

section

variable [Zoom]

def hit (P : Pier) (f : Half K) (l : Launch K) (i : Bool) (r : K) : Prop :=
  let x := f.win.pos (l,r)
  x ∈ P.lines.active ∧ Bright (f.light (l,r)) ∧
    0 ≤ P.lines.dot i x ∧ High (s 302) (P.lines.z i x)

structure VeinCross (P : Pier) (f : Half K) (l : Launch K) : Prop where
  transverse {i r} : hit P f l i r →
    Low 0 (difZ (fun u => P.lines.z i (f.win.pos (l,u))) r 1)
  secant : ∃ δ : ℝ, 0 < δ ∧ ∀ {i r j t},
    hit P f l i r → hit P f l j t → |r-t| ≤ K.real δ →
    (∀ u ∈ Set.uIcc r t, Bright (f.light (l,u))) →
    High (s 302) (r-t)

structure VeinMark (P : Pier) : Prop where
  pair (i) : ∀ x ∈ P.lines.active,
    (P.lines.dot i x)^2 + (P.lines.z i x)^2 = 1
  unique : ∀ x ∈ P.lines.active, ∀ {i j}, P.Hot i x → P.Hot j x → i = j
  hol (i) (x : Pin) : x.2 ∈ P.lines.active →
    Hol (fun y : Pin => P.lines.z i y.2) {y | P.lines.frame.pace x y}
  move (i) (x y : Pin) : x.2 ∈ P.lines.active → P.lines.frame.pace x y →
    High (s 302) (P.lines.z i y.2 - P.lines.z i x.2) ∧
    High 0 (P.lines.dot i y.2 - P.lines.dot i x.2)

end

variable [PiecerAll] [Aperture] [Silo.Vista] [Bell] [Rider]

/-- Secancy credit on active lines. -/
class Vein : Prop where
  mark [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Fresh →
      VeinMark (Keel.pier g.coupon.y)
  crosses [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Fresh →
    ∀ a : Take, a.plays → a.b = g.coupon.y → a.crop = .full →
      a.role = .wall ∨ a.role = .pole →
      ∀ e v l, VeinCross (Keel.pier g.coupon.y) (a.half e v) l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
