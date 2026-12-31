module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- internal

/-!
# Spacing helpers; power closeness along a cast

Extract the speed bounds from the flight atlas, for use at various
places (duct tracking, ray separation, ...). No `Cast.Here`
hypothesis needed — station flow has global speed bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing

set_option autoImplicit false

public section
open scoped VDom

variable [Epoch] (a : Spacing) {c : ℋ Cast} {t s : ℋ ℝ}
include a

lemma atlas_pos : ∃ C : ℝ, 0 < C ∧ Ev (Atlas C) := /-impl-/ by
  obtain ⟨C, h⟩ := a.atlas
  exact ⟨C, Ev.const_iff.mp (h.mono fun k => k.pos), h⟩

lemma cast_flight (hc : Ev c.Ok) : ∃ C : ℝ, 0 < C ∧ Ev (c.Flight C) := /-impl-/ by
  obtain ⟨C, pos, h⟩ := a.atlas_pos
  exact ⟨C, pos, (h.and hc).mono fun k => k.1.flight k.2⟩

lemma cast_unit (hc : Ev c.Ok) : Ev (Ray.freq c.z = 1) := /-impl-/ by
  obtain ⟨_, _, h⟩ := a.cast_flight hc
  exact h.mono fun k => k.unit

lemma cast_dir_self (hc : Ev c.Ok) : Ev (Ray.dir (c.pose c.u) = c.z) := /-impl-/ by
  evt [a.cast_unit hc] with h
  simp [Cast.pose, Ray.dir, h, Ray.dil]

/-- Continuity along a cast for both event and direction. -/
lemma cast_close (hc : Ev c.Ok) (h : Close t s) :
    Close (c.pt t) (c.pt s) ∧ Close (c.dir t) (c.dir s) := /-impl-/ by
  obtain ⟨C, _, f⟩ := a.cast_flight hc
  have speed : Ev (dist (c.pt t) (c.pt s) ≤ C * dist t s ∧
      dist (c.dir t) (c.dir s) ≤ C * dist t s) :=
    f.mono fun k => k.lip t s
  constructor <;> vdom [h, speed]

/-- Near launch time, event and direction are power-close to those at launch. -/
lemma cast_base (hc : Ev c.Ok) (h : Close t c.u) :
    Close (c.pt t) c.knot.pt ∧ Close (c.dir t) c.z.2 := /-impl-/ by
  obtain ⟨_, _, f⟩ := a.cast_flight hc
  obtain ⟨p, d⟩ := a.cast_close hc h
  have p0 : Ev (c.pt c.u = c.knot.pt) := f.mono fun k => k.base
  have d0 : Ev (c.dir c.u = c.z.2) := (a.cast_dir_self hc).mono fun k => congrArg Prod.snd k
  exact ⟨by vdom [p, p0], by vdom [d, d0]⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing
