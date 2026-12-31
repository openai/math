module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop.DioramaAction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide.AuroraDioramaBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraEntryTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands

/-!
# Success of the EH design

Collect the properties of the performance. Then we tie back
to the era inputs (up to a few intermediate goals, supplied
for the final assembly in a separate file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

variable [Size] [Socket]

namespace Backdrop.Good
variable [Wire] [Pane.Factory] [ArcTheory] [RailTheory]

variable [Axis.Theory] [GenericTheory] [IntegrationTheory]
variable {a : Backdrop j} (h : a.Good) (v : Weave a.lens a.vignette)
include h v

theorem cues : Cues a.vignette a.box a.dock where
  locator := h.locator
  fanfare := h.fan
  admission _ := h.admission
  proscenium := h.proscenium v
  valid := h.valid
  calibrated := h.calibrated
  emitters := h.emitters
  illuminated _ hs := v.illuminated hs _ _
  scan _ hs := h.scan hs.sound
  party := h.prelude.party

theorem authentic {seed} (u : Casts a.vignette a.box a.dock seed) :
    Authentic j a.vignette seed a.dock where
  lens := h.prelude.lens
  fanfare := h.fan
  admission _ := h.admission
  hall := u.hall
  drizzle := v.drizzle
  proscenium := h.proscenium v
  focus := h.focus
  linear := u.linear
  presents := ⟨a.box, h.valid, h.calibrated, v.sensitive, u.debut⟩
  closeup := h.prelude.closeup
  illuminated := (h.cues v).illuminated
  flash _ hs := ⟨h.hush hs.sound, v.seat hs, v.mode hs⟩
  troupe _ hs := h.troupe hs.sound
  assembles := u.assembles
  fireworks := u.fireworks

end Backdrop.Good

/-- Extend illumination along the small angle band in the shutter. -/
def LitBand (j : Jar b) : Prop :=
  ∀ ⦃p q h⦄, b.Shutter p → b.Shutter q → Price b.d (q 3 - p 3) →
    j.soft (b.ann.pocketChart p) h →
    j.soft (b.ann.pocketChart q) h ∧ ∀ st,
      j.hard st (b.ann.pocketChart p) h → j.hard st (b.ann.pocketChart q) h

omit [Size] [Socket] in
theorem LitBand.span (band : LitBand j) {s : Show j} {p q g}
    (hp : b.Shutter p) (hq : b.Shutter q) (t : Price b.d (q 3 - p 3))
    (v : s.LitUp (b.ann.pocketChart p) g) :
    s.LitUp (b.ann.pocketChart q) g where
  soft h n := (band hp hq t (v.soft h n)).1
  hard h n := (band hp hq t (v.soft h (fun z => n (z ▸ rfl)))).2 _ (v.hard h n)

/-- Estimates on the EH optics, after fanfare. -/
def Polished (j : Jar b) :=
  ∃ f : Fresnel j, f.Ready ∧
    ∀ {c job e}, Anchor j c job e →
      ∀ {q}, Arc q → (∀ t ∈ delta, q t ∈ Glass.patch) →
      (∀ t ∈ delta, Price (Weather.dust b)
        ((j.a.lensAt c).port (q t) 1 - (j.a.lensAt c).port (q 0) 1)) →
        Pixelwise (fun t => f.pixel c e (q t)) Arc

/-- Every window is clear (for the zero profile). -/
def ClearSeats (i : ReelBox j) : Prop :=
  ∀ {c job l}, Anchor j c job l.1 → ∀ {q}, q ∈ (i.window c l).S →
    Fuzzy b.stepup (b.ann.level ((i.window c l).chart q)) → (i.window c l).Clear q 0

open Elastic Elastic.Symbol G.Head

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    {i : G.Issue} {z : Slip} {r : Oracle} {j : Jar (.openSet i.y i.h)}
    (g : Guide i z r j)
include g

open scoped G.BandPrice in
omit [Size] [Socket] in
private theorem toll_cap (h t) : j.toll h t ≤ (Book.openSet i.y i.h).i 2 := by
  change _ ≤ i.y.f * Rung.interm (Book.openSet i.y i.h).page 2
  have n : 0 ≤ i.y.f := by eprice [i.y.pos]
  by_cases e : t = dims.stamp
  · rw [e, g.stamp]
    apply mul_le_mul_of_nonneg_left _ n
    eprice []
  · rw [g.toll h e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ n
    eprice []

variable [Wire] [EntryTheory] [Geo.Camera] [Pen.Press] [G.Heads]
    (geo : j.Geometry) (band : LitBand j)
    (prelude : j.Locator → Prelude j)
    (shine : j.Fanfare → Polished j)

include geo band prelude shine

private theorem set_stage : ∃ a : Backdrop j, a.Good := by
  have l := g.locator geo
  have p := prelude l
  have fan := EntryTheory.fanfare g p.usher
  obtain ⟨f, F, S⟩ := shine fan
  obtain ⟨_, _, mask⟩ := geo.mask
  exact ⟨⟨f, _, _⟩, g.parcel geo, F, mask, l, p, fan,
    g.roll.symm ▸ ⟨_, g.credible.receipt.copy⟩, g.width, toll_cap g,
    fun _ _ _ u _ v pq m => S u v pq m,
    fun _ _ _ _ => band.span⟩

variable [Pane.Factory] [ArcTheory] [RailTheory] [Axis.Theory]
  [GenericTheory] [IntegrationTheory]

/-- With some remaining goals as premises. -/
theorem success
    (weave : ∀ {f v}, Display (j:=j) f v → Weave f v)
    (start : ∀ {v w d}, Cues (j:=j) v w d → ClearSeats w → ∃ seed, Casts v w d seed) :
    ∃ v seed d, Authentic j v seed d := by
  obtain ⟨_, h⟩ := set_stage g geo band prelude shine
  have v := weave h.display
  obtain ⟨_, u⟩ := start (h.cues v) (fun z _ pq => h.clear_glow z pq)
  exact ⟨_, _, _, h.authentic v u⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
