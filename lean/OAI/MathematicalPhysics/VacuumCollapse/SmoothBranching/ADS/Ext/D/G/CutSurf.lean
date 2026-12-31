module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Transition waves: slides

A little geometry from the camera laws and rotation theory
for a ready concert (ADS `dann`). In particular, sliding a
marker in the time and axial directions, by amounts specified
in pocket coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom]

omit [Request] [Design] [Forecast] in
theorem Lyre.Attached.canvas_positive {w : Wing K} {a} (h : Attached w a) :
    0 < w.canvas a :=
  Stave.Bright.pos ⟨0.5, by norm_num, h.2 0.5 (by norm_num)⟩

open T.Glide Rotate

namespace Head.Roll

variable (b : Roll m K) (A : Ann K) (h : Hue m)

/-- Slide the position by (t,z) in pocket units. -/
def cartSlide (A : Ann K) (t z : K) : Iso :=
  Iso.az (t * A.pocketUnit * A.red) (z * A.pocketUnit / 3)

/-- Slide coordinates in the marker chart. -/
def surf (t z : K) (a : Coord K) : Coord K :=
  let l := a.1
  let s := b.spindle h
  (l + s.delta (s.center l) t z, a.2)

structure Surf (t z : K) (a a' : Coord K) : Prop where
  center : (b.spindle h).center a'.1 = (b.spindle h).center a.1
  shine : (b.wing h).shine a'.1 = (b.wing h).shine a.1
  light : (b.chart h).light a' = (b.chart h).light a
  canvas : (b.wing h).canvas a' = (b.wing h).canvas a
  w : (b.wing h).w 0 a' = (b.wing h).w 0 a
  pos : (b.chart h).pos a' = (cartSlide A t z).pos ((b.chart h).pos a)
  latch : (b.wing h).latch a'.1 = (b.wing h).latch a.1

variable {b A h}

theorem Surf.tick {t z a a'} (s : b.Surf A h t z a a') :
    (b.wing h).tick a'.1 = (b.wing h).tick a.1 := by
  funext _
  unfold Wing.tick
  rw [s.latch]

theorem Surf.attached {t z a a'} (s : b.Surf A h t z a a') :
    Attached (b.wing h) a → Attached (b.wing h) a' := by
  unfold Attached
  rw [s.shine, s.canvas]
  exact id

theorem Surf.lit {t z a a'} (s : b.Surf A h t z a a') :
    b.Lit h a → b.Lit h a' := by
  unfold Lit
  rw [s.light]
  exact id

theorem Lit.light_pos {a} (ha : b.Lit h a) : 0 < (b.chart h).light a := Stave.Bright.pos ha

/-- Palette rotation facts, and a few other geometry facts. -/
structure Coast (b : Roll m K) (A : Ann K) (h : Hue m) : Prop where
  chart : (b.chart h).Legal
  glide {a} : 0 < (b.chart h).light a →
    ∀ t z, b.Surf A h t z a (b.surf h t z a)
  duplicate {a a'} : (b.chart h).Same a a' →
    ∃ z, Turn (z * A.pocketUnit / 3) ∧ a' = b.surf h 0 z a
  step : 0 < (b.spindle h).step
  equipped : ∃ r : Stave.Gear, (b.wing h).Aperture r ∧
    Wing.Quality r (fun _ : Unit → K => b.wing h) ∧
    UniformZ r.b (b.spindle h).center

namespace Coast

variable (c : b.Coast A h)
include c

theorem light_canvas {a} (ha : 0 < (b.wing h).canvas a) : (b.chart h).light a = 1 := by
  obtain ⟨_, e, _⟩ := c.equipped
  exact e.light ha

theorem light {a} (ha : Attached (b.wing h) a) : (b.chart h).light a = 1 :=
  c.light_canvas ha.canvas_positive

theorem lit {a} (ha : Attached (b.wing h) a) : b.Lit h a := by
  unfold Lit
  rw [c.light ha]
  exact Stave.bright_one

theorem surf {a} (ha : b.Lit h a) (t z) :
    b.Surf A h t z a (b.surf h t z a) :=
  c.glide ha.light_pos t z

theorem same {a a'} (haa : (b.chart h).Same a a') : ∃ z, b.Surf A h 0 z a a' := by
  obtain ⟨z, _, rfl⟩ := c.duplicate haa
  exact ⟨z, c.glide haa.left ..⟩

end Coast

/-- Retrieving the geometry facts from a tuned coil. -/
private theorem toCoast [Return] {c : Coil} (hc : c.Tuned) (s : b.spindle h = c.spindle)
    (r : Stave.Gear) (fit : c.Fits r) (rev : c.rev = false) : b.Coast c.b h := by
  have w : b.wing h = c.wing := congrArg Spindle.wing s
  have d : b.chart h = c.wing.chart := congrArg Wing.chart w
  have u (t z a) : b.surf h t z a = c.move a t z := by
    unfold surf
    rw [s]
    rfl
  constructor
  · rw [d]
    exact hc.chart_legal
  · intro a ha t z
    rw [d] at ha
    rw [u]
    have ha := hc.lit.wavy ha
    have g := hc.roll ha t z
    constructor
    · rw [s]; exact g.center
    · rw [w]; exact g.shine
    · rw [d]; exact g.light
    · rw [w]; exact g.canvas
    · rw [w]; exact g.w 0
    · have az : c.az t z = cartSlide c.b t z := by
        simp [cartSlide, Coil.az, rev]
      rw [d, ← az]
      exact g.pos
    rw [w]
    funext x
    have pure : c.Pure (a.1, x).1 := by
      obtain ⟨y, k, p, _⟩ := ha
      exact ⟨y, k, p⟩
    exact (hc.roll_long pure t z).hinge
  · intro a a' haa
    rw [d] at haa
    simpa only [u] using hc.duplicate haa.left haa.right haa.pos.symm
  · rw [s, hc.step]
    exact lt_of_lt_of_le (mul_pos (by norm_num) hc.pattern.ℓ_pos) hc.thread.ribbon.spacing
  · rw [w, s]
    have l : c.wing.Legal r c.model := hc.legal fit fun _ _ => rfl
    exact ⟨r, l.aperture, hc.quality fit Unit, (hc.displays fit.fee).center⟩

end Head.Roll

variable [Pen.Press] [Camera] [Flute] [Heads] [Return] [CameraLaw]

theorem Head.Concert.Ready.coast {p : Concert m} (r : p.Ready) (h) :
    p.roll.Coast p.A h := by
  obtain ⟨a, ha⟩ := CameraLaw.album _ (r.picture h.band)
  exact Roll.toCoast (ha.tuned h.seat) (r.receipt.spindle h) _ (ha.fits h.seat) rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
