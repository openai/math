module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIPost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPILawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# G transition waves: fees for unary insertion

A small capsule to record the basic geometry requirements and the
fees we will want admitted by a ground field basis. Examples:

* The gear phase need not itself be cheap. We ask to admit the
  affine-coordinate derivatives, since they appear in the chain
  rule. Only the windless version is needed here.
* For transactions, the offset will be paired with the wave action
  primitive. We ask to admit that phase, not the main chirp phase.

This part doesn't even specify a geometry bandwidth, unlike e.g.
the conditions for blank pairing. And all fees are static.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc DSL ChirpPair Head

variable [SmoothBranching.ADS.Request] [Design] [Forecast] {m : Menu}
variable [Zoom] {σ β α : Type} {ι : α → Type} {ρ : Type}

open Lyre

/-- The ruling pump at the given pairing bandwidth. -/
def pump (s : Skin m) (h : Hue m) (band : ℝ) : Pump m :=
  ⟨s.b, h, s.f, band⟩

/-- For accessing yard constructions that don't need wind or poses. -/
def yard (s : Skin m) : Yard m Unit where
  skin := s
  wind _ := 0
  poses := ∅
  limit := 0
  mask := 0

/-- Offset contribution for transactions, in affine coordinates. -/
def toll (b : Roll m K) (h : Hue m) (p : Pool m) (a : Coord K) : KC :=
  KC.phase (contract ((b.wing h).w 0 a) (b.shift p))

variable [E.Size]

section
variable (s : Skin m) (h : Hue m) (A : Ground β ρ → Prop)

/-- Admission test for a static fee. -/
abbrev Paid (f : Coord K → KC) : Prop :=
  Chart.Admits (fun _ _ => s.b.chart h) A (fun _ z => f z.2)

/-- Geometry and coefficient conditions. -/
structure Coffers : Prop where
  geom : ∃ r g, (s.b.wing h).Legal r g ∧
    Wing.Quality r (fun _ : ρ → K => s.b.wing h) ∧ 0 ≤ r.b ∧ 0 ≤ r.cost
  P (l) : s.b.P h = (s.b.wing h).p l
  Q (l) : s.b.Q h = (s.b.wing h).q l
  installed : ∃ W, ((pump s h 0).palette 0).Installed W A
  cut : Paid s h A (fun a => s.kit.cut ((s.b.chart h).pos a))
  hinge : Paid s h A (fun a => (s.b.wing h).hinge a)
  dif (u i) : Paid s h A (fun a => difZ (Yard.calm s.b h) a u i)
  brace (e : Leaf m) : e.hue = h → e.Valid → ∀ i j,
    Paid s h A (fun a => (yard s).brace e a i j) ∧
    Paid s h A (fun a => star ((yard s).brace e a i j))
  tolls (p) : solo p = false →
    Paid s h A (toll s.b h p) ∧ Paid s h A (star (toll s.b h p))

end

/-- Positions paying into unary insertion. -/
abbrev aperture (s : Skin m) (h : Hue m) : Set K4 :=
  (yard s).patch h

namespace Coffers

variable {s : Skin m} {h : Hue m} {A : Ground β ρ → Prop}

theorem mono (g : Coffers s h A) {B} (hb : ∀ f, A f → B f) :
    Coffers s h B where
  geom := g.geom
  P := g.P
  Q := g.Q
  installed := g.installed.imp (fun _ hw => hw.mono hb)
  cut := g.cut.mono hb
  hinge := g.hinge.mono hb
  dif u i := (g.dif u i).mono hb
  brace e he v i j := by
    obtain ⟨x,y⟩ := g.brace e he v i j
    exact ⟨x.mono hb, y.mono hb⟩
  tolls p t := by
    obtain ⟨x,y⟩ := g.tolls p t
    exact ⟨x.mono hb, y.mono hb⟩

theorem attached (g : Coffers s h A) {a} (ha : Attached (s.b.wing h) a) :
    (s.b.chart h).light a = 1 := by
  obtain ⟨_,_,hl,_⟩ := g.geom
  apply hl.aperture.light
  exact lt_of_lt_of_le (by norm_num [map_ofNat]) (ha.2 0.5 (by norm_num))

theorem pad (g : Coffers s h A) {x} (hx : x ∈ aperture s h) :
    (s.b.chart h).pad x = 1 := by
  obtain ⟨_,_,hl,_⟩ := g.geom
  obtain ⟨a,ha,rfl⟩ := hx.2.2
  have t := g.attached ha
  exact (hl.chart.pad_at (t.symm ▸ one_pos)).trans t

end Coffers

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary
