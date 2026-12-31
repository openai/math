module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake

/-!
# Tip matching criterion

In the dynamics of the relay (ADS rattach), the solving may
switch from actual to synthetic extensions. Compare also switching
aperture crops, e.g. `Crop.lite`.

On the common working zone we may want the wing solver not
to distinguish the two constructions. We specify a criterion
*at a common snapshot* to use for matching. It's pointwise at
positions (tips of rays). It's for use away from the global
symmetry requirements; we target the mode with no remote ink
sample.

To turn this into a matching lemma we want a zone:
* wider than the patch displacements
* respecting transport to the switches (cf. `Rotate.Trail`).

So there is also the footprint requirement, `Escorts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL

namespace Half
variable [Zoom]

/-- Showing at all. -/
def Shows (f : Half K) (a : Coord K) : Prop :=
  0 < f.light a ∨ 0 < f.flag a

/-- Comparison at a launch label on the nose. -/
structure Twin (f g : Half K) (l : Launch K) : Prop where
  point : f.guide.q l = g.guide.q l
  lead : f.guide.lead l = g.guide.lead l
  j : f.guide.j l = g.guide.j l
  tile : f.fringe.tile l = g.fringe.tile l
  base : f.fringe.base l = g.fringe.base l
  tilt : f.fringe.tilt l = g.fringe.tilt l
  focus : f.fringe.focus l = g.fringe.focus l
  bias : f.fringe.bias l = g.fringe.bias l
  q : f.q l = g.q l
  p : f.p l = g.p l
  knit : f.knit l = g.knit l
  fine : f.fine l = g.fine l

/-- Test at a tip on the first half. Requires local metric
agreement up to launch; does not directly require positional
agreement. -/
structure Tip (f g : Half K) (a : Coord K) : Prop where
  light : f.light a = g.light a
  flag : f.flag a = g.flag a
  shine : f.shine a.1 = g.shine a.1
  canvas : f.canvas a = g.canvas a
  hinge : f.hinge a = g.hinge a
  twin : f.bare.Twin g.bare a.1
  metric {s} : s ∈ Set.uIcc 0 a.2 →
    f.guide.g =ᶠ[nhdsZ (f.guide.Z (a.1,s))] g.guide.g

/-- Preservation of a region under ruling movements
towards switches from the active canvas. -/
def Escorts (f : Half K) (U : Set K4) : Prop :=
  ∀ ⦃l : Launch K⦄ ⦃s t : K⦄, 1 / 2 ≤ f.shine l → 1 / 10 ≤ f.canvas (l,s) →
    ((s ≤ t ∧ f.hinge (l,t) < 1) ∨ (t ≤ s ∧ 0 < f.hinge (l,t))) →
    f.win.pos (l,s) ∈ U → f.win.pos (l,t) ∈ U

theorem Twin.refl (f : Half K) (l) : f.Twin f l :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Tip.refl (f : Half K) (a) : f.Tip f a :=
  ⟨rfl, rfl, rfl, rfl, rfl, .refl .., fun _ => Filter.EventuallyEq.rfl⟩

end Half

variable [Request] [Design] [Forecast] [Zoom]

abbrev Take.pitch (a : Take) : ℝ :=
  a.b.slip.year.pen a.cell 20000

abbrev Take.ratio (a : Take) : K :=
  a.b.slip.leaflet.ratio a.cell

/-- Same cell, ticket. -/
structure Take.Same (a b : Take) : Prop where
  role : a.role = b.role
  color : a.color = b.color
  ticket : a.b.toTicket = b.b.toTicket

variable [PiecerAll]

/-- Go from one take to the other. -/
def Take.Tip (a b : Take) (v w : K) (x : K4) : Prop :=
  ∀ ⦃e c⦄, (a.half e v).Shows c → (a.half e v).win.pos c = x →
    (a.half e v).Tip (b.half e w) c ∧ a.band v x = b.band w x

theorem Take.Tip.of_eq {a b : Take} {v w : K} {x : K4}
    (hh : ∀ e, a.half e v = b.half e w) (hb : a.band v x = b.band w x) :
    a.Tip b v w x :=
  fun _ _ _ _ => ⟨by rw [hh]; exact .refl .., hb⟩

def Take.Escorts (a : Take) (v : K) (U : Set K4) : Prop :=
  ∀ e, (a.half e v).Escorts U

/-- Tip agreement on a wide, transport-respecting zone. -/
structure Take.Overlap (a b : Take) (v w : K) (U : Set K4) : Prop where
  same : a.Same b
  wide : ∀ x ∈ U, disc (a.pitch / 2) x ⊆ U
  left : ∀ x ∈ U, a.Tip b v w x
  right : ∀ x ∈ U, b.Tip a w v x
  escortsLeft : a.Escorts v U
  escortsRight : b.Escorts w U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
