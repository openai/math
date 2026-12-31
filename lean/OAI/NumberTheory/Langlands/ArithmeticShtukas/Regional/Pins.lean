module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.RProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Pins at the booked hubs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

variable (s : Sign) (j : ℚ)

abbrev Sign.pins : Cabaret.Pins :=
  ⟨(s.pair.x, s.left.val.2), (s.pair.y, s.right.val.2), j⟩

section
omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit]

private lemma pin {f : Face} {x} (h : f.slots = {x}) (c : f) :
    (x, c.val.2) = c.val := by
  have : c.val.1 ∈ f.slots := Finset.mem_image_of_mem _ c.property
  rw [h, Finset.mem_singleton] at this
  rw [← this]

lemma Sign.pin_x (h : s.pair.Good) : (s.pins j).x = s.left.val :=
  pin h.left s.left

lemma Sign.pin_y (h : s.pair.Good) : (s.pins j).y = s.right.val :=
  pin h.right s.right

end

variable {W s}
variable {U : UFrame I}
variable {X : I → WireSys W.bg.N} {z : Mood W X}
variable {L : Daylight g.setup}
variable {d : Deck U} {f : Face} {sched : I → Schedule g.clock}
variable {fc : Col → g.clock.Color}
variable (k : z.Calm L d f sched s fc)

include k

lemma pin_x : (s.pins j).x ∈ f := by
  rw [s.pin_x _ k.sky.pair]
  exact k.sky.sub (z.tune s fc).left_mem

lemma pin_y : (s.pins j).y ∈ f := by
  rw [s.pin_y _ k.sky.pair]
  exact k.sky.sub (z.tune s fc).right_mem

def Measured {B : Backdrop} (U : UFrame I) {Y : I → WireSys B.N}
    (p : Cabaret.Pins) (M : Stereo.Meeting g.setup Y) : Prop :=
  ∀ c, c = p.x ∨ c = p.y →
    Tendsto (fun i => g.clock.speed ((M.run.site i).colors c))
      (M.run.during U).f (𝓝 M.b.w)

omit [Arith.HaveSun] [Wires.ExtensionKit] k in
lemma measured_velocity {B : Backdrop} {Y : I → WireSys B.N}
    {p : Cabaret.Pins} {a : Cabaret.Program g.setup Y J p}
    {M} (meas : Measured U p M) (agree : M = a.meeting) :
    Cabaret.Velocity a U := by
  subst M; exact meas

lemma velocity : Measured U (s.pins j) (z.meeting s fc j) := by
  have hx := k.sky.sub (z.tune s fc).left_mem
  have left : Tendsto (fun i => g.clock.speed ((z.run.site i).colors s.left))
      (z.run.during U).f (𝓝 (z.w s fc)) := by
    change Tendsto _ _ (𝓝 (g.clock.speed (z.fold fc s.left)))
    rw [← k.paints _ hx]
    exact (g.clock.continuous_speed.tendsto _).comp (k.sky.climate.colors _ hx)
  unfold Measured
  rw [s.pin_x _ k.sky.pair, s.pin_y _ k.sky.pair]
  rintro c (rfl|rfl)
  · exact left
  · exact left.congr' (k.sky.sync.mono fun _ e => congrArg g.clock.speed e.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
