module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage

/-!
# The inputs to the axial year

This connects a multi-oracle year (with its several echo programs) to
the office that is calibrated to that year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora Elastic Elastic.Symbol G.Head

/-- Extra luminosity threshold except in the suffix. -/
def gleam : Stage → ℝ
  | .late => 0.75
  | _ => 0.8

variable [Request] [Design] [Forecast] [Touch.Battery]

/-- Situation to start a year in. -/
structure Prerequisites [Zoom] (i : G.Issue) (z : Slip) (r : Oracle) : Prop where
  legacy : Campaign.Legacy i z r
  credible : i.Credible
  ready : (Place.Book.openSet i.y i.h).Ready
  touched : (Place.Book.openSet i.y i.h).Touched
  page : i.y.page.Next z.page
  x : z.x = i.y.f
  vac (X) : Campaign.halo i X →
    Raw.E i.h.lam (fun y => (i.ann.gCart y).map (algebraMap K KC)) X = 0
  price (X) : Campaign.halo i X → Price 0 (i.ann.gCart X)
  time_low : Low (i.y.x * i.y.page.v 235.5) i.y.time.inherited
  slow_price : Price (i.y.f * i.y.page.v 234.8) i.y.time.slow

variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]

/-- The ingredients and the common geometry of an office. -/
structure Guide [Zoom] (i : G.Issue) (z : Slip) (r : Oracle)
    (j : Jar (.openSet i.y i.h)) : Prop extends Prerequisites i z r where
  sprite : ∃ s : Sprite (program i) i.roll,
    s.Faithful ∧ j.a.Credential s (testPack (program i)) Touch.Battery.tests
  roll : j.g = i.roll
  width : j.wide = Campaign.width i.y
  soft (X h e) : j.soft X h ↔ X ∈ (i.alter e).shutter ∧ X ∈ (i.alter e).footprint h
  hard (st X h) : j.hard st X h ↔
    ∀ a, G.Lyre.Attached (i.roll.wing h) a → (i.roll.chart h).pos a = X →
      ∀ r : ℝ, r < gleam st → K.real r ≤ (i.roll.wing h).shine a.1
  stamp (h) : j.toll h dims.stamp = i.y.f * h.band.pulse
  toll (h) {t} : t ≠ dims.stamp → j.toll h t = i.y.f * h.band.gap * 256.99

/-- Calibrated offices and their relation to their years. -/
class Binder [Size] [Charter] : Prop where
  get [Zoom] {i z r} : Prerequisites i z r → ∃ o, Office.Honest i z o ∧ o.oracle = r
  guide [Zoom] {i z o} : Office.Honest i z o → Guide i z o.oracle o.toJar

namespace Office.Honest
export Binder (guide)
end Office.Honest

/-- A choice of common geometry. -/
theorem Prerequisites.guide [Nominee] [Zoom] {i z r} (H : Prerequisites i z r) :
    ∃ j, Guide i z r j := by
  classical
  obtain ⟨s, hs, a, ha⟩ := Nominee.nominate H.credible H.ready H.touched
  let e : G.EChi := ⟨0, ∅, 0, ∅⟩
  let j : Jar (.openSet i.y i.h) :=
    { a := a
      g := i.roll
      wide := Campaign.width i.y
      soft := fun X h => X ∈ (i.alter e).shutter ∧ X ∈ (i.alter e).footprint h
      hard := fun st X h => ∀ a, G.Lyre.Attached (i.roll.wing h) a → (i.roll.chart h).pos a = X →
        ∀ r : ℝ, r < gleam st → K.real r ≤ (i.roll.wing h).shine a.1
      toll := fun h t =>
        if t = dims.stamp then i.y.f * h.band.pulse else i.y.f * h.band.gap * 256.99 }
  exact ⟨j, H, ⟨s, hs, ha⟩, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ => by simp [j], fun _ _ ht => by simp [j, ht]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
