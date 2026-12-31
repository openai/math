module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Aperture claim for an active ray

ADS `dann`, F.D9. A test in pocket coordinates at birth certifies
an aperture for the payment associated to a ray: if the slot is
active and the ray hits, the location in spacetime automatically
lies in the aperture. This is used to enforce that as we advance
the day we don't disturb either the outer angles or deeper levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Engine.Aurora Engine.Microwave

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

private theorem pad_pos (b : Book) : 0 < b.pad := by
  eprice [b.yr.pos]

section

variable {j : Jar b} (h : Shelter j.a) (g : j.Geometry)
    {s : Show j} (sound : s.Sound)

variable {c : j.a.Cell} {d : SeatPoint} {job : Job b.page}
    (active : s.Active d c job)

include h g active

theorem active_ap (α : K) :
    b.dial.Admit b.ann α d.2.2 ↔ b.dial.Ap b.ann α (j.a.y c) := by
  obtain ⟨q,point,at_cell⟩ := g.seating.center active.lit active.slot.window
  rw [← point.screen, Atlas.screen, h.shutter_admit_iff point.stalls.2]
  have angle : (j.a.lensAt c).port q 3 = j.here c d 3 := by
    rw [← at_cell]
    exact (add_zero _).symm
  rw [angle]
  exact (ap_move (active.slot.window.2.mono (by linarith only [d_pos b]))).symm

variable {r : Ray b.page} (hit : s.program.Hit c job (j.here c d) r)
include sound hit

theorem hit_depth :
    Fuzzy (b.ann.level d.2.2) (j.a.depth (j.a.birth c r.node)) := by
  obtain ⟨q,point,_⟩ := g.seating.center active.lit active.slot.window
  have works : j.a.works c r.node.job := hit.job.symm ▸ active.slot.works
  have pos : 0 < s.program.pad :=
    (half_pos (pad_pos b)).trans_le sound.program.pad.1
  have rho : High 0 (j.a.intercept c r q) := by
    rw [← (g.seating.seated point).intercept]
    exact Price.high hit.onRay pos
  rw [← point.screen, Atlas.screen, h.shutter_level point.stalls.2]
  exact (g.layout.born r works point.stalls rho).2

theorem hit_aperture {t α : ℝ}
    (depth : Fuzzy (j.a.depth (j.a.birth c r.node)) (j.a.depth (K.real t)))
    (angle : b.dial.Ap b.ann (K.real α) (j.a.y c)) :
    d.2.2 ∈ aperture j.a t α := by
  refine ⟨?_, (hit_depth h g sound active hit).trans depth, (active_ap h g active _).mpr angle⟩
  obtain ⟨p,hp,hp'⟩ := active.lit
  rw [← hp', h.shutter_level hp]
  have pos : 0 < 2*b.dial.Hdiam :=
    mul_pos zero_lt_two b.yr.nextScale.Hdiam_pos
  exact .of_le ((neg_neg_of_pos pos).trans (shutter_mark hp).pos).le

end

/-- Stem form of aperture claim. -/
def claimed (a : Atlas b) (t α : ℝ) (k : Stem a) : Prop :=
  Fuzzy (a.depth (a.birth k.c k.r.node)) (a.depth (K.real t)) ∧
    b.dial.Ap b.ann (K.real α) (a.y k.c)

theorem claimed.aperture {j : Jar b} {t α : ℝ} {k : Stem j.a}
    (claim : claimed j.a t α k)
    (h : Shelter j.a) (g : j.Geometry) {s : Show j} (sound : s.Sound)
    {d : SeatPoint} (active : s.Active d k.c k.job)
    (hit : s.program.Hit k.c k.job (j.here k.c d) k.r) :
    d.2.2 ∈ aperture j.a t α :=
  hit_aperture h g sound active hit claim.1 claim.2

/-! ## Focus

The optical request interacts near a cell. A payment stem for such a
cell (assuming born on its day) inherits both aperture bounds.
-/

section

variable {a : Atlas b} {c : a.Cell} {p : KV 4}
    (f : Focus a c p)

include f

theorem focus_high : High (2*b.d) (a.depth (a.rho c) - p 2) :=
  (f.1.high (by unfold tileX; linarith only [pad_pos b])).sub_symm

theorem focus_ap (α : K) :
    b.dial.Ap b.ann α (a.y c) ↔ b.dial.Ap b.ann α (p 3) :=
  ap_move (f.2.mono (by unfold tileY; linarith only [pad_pos b, d_pos b]))

end

/-- Claim certificate from a request near a cell. -/
theorem focus_claimed {a : Atlas b} (h : Shelter a) {k : Stem a}
    {p : KV 4} (f : Focus a k.c p)
    (born : a.birth k.c k.r.node = a.rho k.c)
    {t α : ℝ} (ht : t < dayMax b)
    (depth : Fuzzy (p 2) (a.depth (K.real t)))
    (angle : b.dial.Ap b.ann (K.real α) (p 3)) :
    claimed a t α k := by
  refine ⟨?_, (focus_ap f _).mpr angle⟩
  rw [born]
  exact depth.perturb (h.floor_day ht).right.cost.low (focus_high f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
