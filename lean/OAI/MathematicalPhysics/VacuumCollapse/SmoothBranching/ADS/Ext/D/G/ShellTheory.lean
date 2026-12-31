module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.ShellDate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.ShellUsage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Attached
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.ShellShore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post

/-!
# Transition waves: staging theorem

Given the inputs to the transition packet (`Issue` with `Credible`), we
carry the phases on both skins of `Stage`. Here are warranties:

* Supply calendar/oscillator setting with actual apertures,
  with or without extra clock as appropriate. Both settings share a
  "cold" region recovered under extension to all bands.
* The region has useful motion closure. Both it and the area used by
  these waves are wide. A metric close on that area can serve as oscillator
  input.
* Axial invariance of the cuts and shutters.
* Quality through the shallow plateau for activation checks.
* Preparation for rendering with the long-band kit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open DSL Rotate Lyre Head

variable [Request] [Design] [Forecast] [Flute] [E.Size]

namespace Issue

variable [Zoom]

structure Suite (i : Issue) : Prop where
  shelter (o) : Wx.Shelter i.y i.concert (i.skin o)
  setting (o) : i.Usage o → (i.skin o).Setting i.ann i.d
  piece (o) : i.Usage o → (i.skin o).Package i.ann

  upgrade (e) : (i.alter e).Upgrade i.base i.cold
  holds_cold (o) : (i.skin o).Holds i.cold
  wide_cold (o) : (i.skin o).Wide i.cold

  area_wide : ∀ x ∈ i.area, disc (i.y.x * c 65) x ⊆ i.area
  cold_wide : ∀ x ∈ i.cold, disc (i.y.x * c 65) x ⊆ i.cold

  shift {g : MF} : i.warm g →
    (∀ x ∈ i.area, Hol g (disc (i.y.f / 1000) x)) →
    ∀ o, ∀ x ∈ i.area, (i.skin o).Shift x (g - nominal i.ann)
  warm {g : MF} : i.warm g → UniformZ (i.y.f / 1000) g →
    (∀ x, (g x).IsSymm) → (∀ x, (g x).det.re < 0) →
    ∀ o, (i.skin o).Weather i.ann g

  az_cut (o a b x) : (i.skin o).kit.cut ((Iso.az a b).pos x) = (i.skin o).kit.cut x
  az_shutter (o a b x) : (Iso.az a b).pos x ∈ (i.skin o).shutter ↔ x ∈ (i.skin o).shutter
  climate : Wx.Climate i.y i.ann
  cut_probe (o) : i.Still (i.skin o).kit.cut

  lamp (h x) : Lamp (i.roll.wing h) x → x ∈ i.area
  cold_lamp (h x) : x ∈ i.cold → Lamp (i.roll.wing h) x → h.band = 0
  fuzzy (e x) : x ∈ (i.alter e).shutter ↔ x ∈ i.area ∧ Fuzzy (1e-20 * i.d.Ldiam) (i.h.level x)
  attune (h) (a : Coord K) :
    let w := i.roll.wing h
    0 < w.shine a.1 → 0 < w.chart.light a →
    Fuzzy (1e-20 * i.d.Ldiam) (i.h.level (w.chart.pos a)) → w.canvas a = 1
  attune_level (h) (a : Coord K) :
    let w := i.roll.wing h
    0 < w.shine a.1 → 0 < w.chart.light a →
    0 ≤ i.h.level (w.chart.pos a) → w.canvas a = 1

  render : i.base.kit.Feed (kitR i.menu i.h₀ i.y₀)
  render_post : Post.Renders ⟨i.cotton⟩ ⟨cottonR i.menu i.y₀⟩
  length : Post.Length ⟨i.cotton⟩ i.y.f

end Issue

/-- Staging guarantee. -/
class Shell : Prop where
  suite [Zoom] {i : Issue} : i.Credible → i.Suite

theorem Issue.Credible.suite [Shell] [Zoom] {i : Issue} (hi : i.Credible) : i.Suite :=
  Shell.suite hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
