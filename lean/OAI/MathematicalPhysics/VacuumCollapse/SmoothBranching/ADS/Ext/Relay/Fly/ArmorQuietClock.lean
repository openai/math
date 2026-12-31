module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shelf

/-!
# Time on a glider wing

Use depth and angle as a common footprint for views and frame
labels (cf. ADS rgeo, `Glide.Shelf`). Travel from the hinge uses a
signed speed. This file: elementary clock formulas and inverse frame
address.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL T.Glide

variable [Request] [Design] [Zoom]
variable (h : Hall K) (j : Year.Color) (e : Bool) (d : Drum)

namespace Drum

def tick (x : K) : K := Wing.sign e / (h.ann.a * d.gain x)

def time (x Y : K) : K :=
  (Y - h.ann.a * ((model j).leg e).hinge) * d.tick h e x

def angle (x t : K) : K :=
  h.ann.a * (((model j).leg e).hinge + Wing.sign e * (d.gain x * t))

theorem time_add (x Y H : K) :
    d.time h j e x (Y + H) = d.time h j e x Y + H * d.tick h e x := by
  unfold time; ring

variable {h j e d} {x : K}

theorem time_angle (ha : h.ann.a ≠ 0) (gd : d.gain x ≠ 0) (t : K) :
    d.time h j e x (d.angle h j e x t) = t := by
  unfold time tick angle
  field_simp
  cases e <;> unfold Wing.sign <;> ring

theorem angle_time (ha : h.ann.a ≠ 0) (gd : d.gain x ≠ 0) (Y : K) :
    d.angle h j e x (d.time h j e x Y) = Y := by
  unfold angle time tick
  field_simp
  cases e <;> unfold Wing.sign <;> ring

end Drum

variable [Block] [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory]
local notation "entry" => Table.entry h (model j) (Table.of h (model j)) e
local notation "cast" => d.frame h j e

namespace Drum

theorem frame_x (c : Coord K) : (cast c).x = level h.ann c.1 := rfl
theorem frame_Y (c : Coord K) :
    (cast c).Y = d.angle h j e (level h.ann c.1) c.2 := rfl

def address (v : View) : Coord K :=
  ((entry v).1, (entry v).2 / d.gain v.x)
end Drum

variable {h j e d} {v : View} {dw : ℝ} {c : Coord K}
variable (p : Circuit h (model j) (Table.of h (model j)) e dw)

theorem Drum.time_frame (ha : h.ann.a ≠ 0) (gd : d.gain (level h.ann c.1) ≠ 0) :
    d.time h j e (cast c).x (cast c).Y = c.2 :=
  Drum.time_angle ha gd _

namespace Circuit
include p

theorem scale_address (vs : v.Span h) (vk : v.leg = (model j).leg e) (gd : d.gain v.x ≠ 0) :
    scaleTime h d.gain (d.address h j e v) = entry v := by
  have x : level h.ann (entry v).1 = v.x := congrArg View.x (p.cast_entry vs vk)
  simp [scaleTime, Drum.address, x, mul_div_cancel₀ _ gd]

theorem frame_address (vs : v.Span h) (vk : v.leg = (model j).leg e) (gd : d.gain v.x ≠ 0) :
    cast (d.address h j e v) = v := by
  rw [Drum.frame, p.scale_address vs vk gd, p.cast_entry vs vk]

theorem address_frame (vs : (cast c).Span h) (gd : d.gain (level h.ann c.1) ≠ 0) :
    d.address h j e (cast c) = c := by
  have f : entry (cast c) = scaleTime h d.gain c := p.entry_cast vs
  rw [Drum.address, f, Drum.frame_x]
  simp [scaleTime, gd]

theorem frame_bend (vs : (cast c).Span h) (t : K) :
    cast (c.1, t) = (cast c).bend h.ann (cast (c.1, t)).Y :=
  p.bend vs _

end Circuit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
