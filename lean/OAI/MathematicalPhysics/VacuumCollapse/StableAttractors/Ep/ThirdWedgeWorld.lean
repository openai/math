module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin

/-!
# Eulerian wedges: geometry after tuning

Once the tuned chart is fixed, the physical wedge is just the image
of its play drum wedge under the chart. `Wedges` collects its properties.
In particular the cavity of a level (working cylinder minus wedge)
is close to the axis. Here two axes are in use: the stationary ray,
and the nominal axis `poleAxis` from the tuned chart; they are close
to power accuracy.

See `Rims` for play geometry, `WorldAPI` for the theorem itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section

noncomputable section

open Wedge Set
open Fourth (Margin)
open Cyl hiding radial

variable [Epoch]

/-- Away from axis, with margin. We can measure this using the stationary
chart only. -/
def OffAxis (x : ℋ (X 4)) : Prop := K.Lo 0 (dist x (station.orbit.ray (x 0)))

section
variable [Cur]

/-- Nominal axis (event). -/
def poleAxis (t : ℝ) := chart (X.cons t focus)

/-- Properties at a single level. -/
structure WedgeLevel (C a : ℝ) : Prop where
  closed : IsClosed (wedge a)
  subset : wedge a ⊆ work a
  echo : Periodic (fun x => x ∈ wedge a) Δ
  echo_punct : Periodic (fun x => x ∈ Wpunct a) Δ
  cones : Aug.HCones (wedge a) C⁻¹
  pole (t : ℝ) : poleAxis t ∈ wedge a
  punct (x) : x ∈ Wpunct a ↔ x ∈ wedge a ∧ x ≠ poleAxis (x 0)
  cavity (x) : x ∈ work a → x ∉ wedge a →
    dist x (station.orbit.ray (x 0)) ≤ rimDelta ^ (0.6 * cfg.α)
  full (x) : x ∈ work a ↔ chartInv x ∈ (play chart a).full
  wedge_mem (x) : x ∈ wedge a ↔ chartInv x ∈ (play chart a).wedge
  punct_mem (x) : x ∈ Wpunct a ↔ chartInv x ∈ (play chart a).wedge ∩ (play chart a).punct

/-- Geometry up to an ordinary constant. -/
structure WedgesAt (C : ℝ) : Prop extends RimAt C where
  near : Nearby (fun t => (uframe t).1)
  left : Function.LeftInverse chartInv chart
  right : Function.RightInverse chartInv chart
  pole_time (t : ℝ) : poleAxis t 0 = t
  periodic_frame : Function.Periodic uframe Δ
  chart : Periodic (Ep.chart - id) Δ
  inv : Periodic (chartInv - id) Δ
  play_echo (a : ℝ) : Periodic (Ep.play Ep.chart a).r Δ
  level : ∀ a ∈ levels, WedgeLevel C a
  mono {a b} : a ∈ levels → b ∈ levels → a ≤ b → wedge a ⊆ wedge b
  mono_punct {a b} : a ∈ levels → b ∈ levels → a ≤ b → Wpunct a ⊆ Wpunct b
  strict {a b} : a ∈ levels → b ∈ levels → a < b → Wpunct a ⊆ interior (Wpunct b)

end

/-- Good epochs for Eulerian wedge geometry. -/
structure Wedges : Prop extends Rims where
  geom : ∃ C : ℝ, Ev (WedgesAt C)
  close (x : ℋ (X 4)) : ¬ K.Lo 0 (dist (chart x) (station.orbit.phi x))
  close_inv (x : ℋ (X 4)) : ¬ K.Lo 0 (dist (chartInv x) (station.orbit.psi x))

theorem Wedges.geom_pos (h : Wedges) : ∃ C > (0 : ℝ), Ev (WedgesAt C) :=
  let ⟨C, r⟩ := h.geom
  ⟨C, Ev.const_iff.mp (r.mono fun r => r.bound_pos), r⟩

theorem Wedges.near_actual (h : Wedges) : Ev (Nearby (fun t => (uframe t).1)) :=
  let ⟨_, r⟩ := h.geom
  r.mono fun r => r.near

namespace Wedges

variable (h : Wedges) {a b : ℋ ℝ}
include h

theorem ev_subset_work (ha : Ev (a ∈ levels)) : Ev (wedge a ⊆ work a) := /-impl-/ by
  obtain ⟨_, g⟩ := h.geom
  evt [g, ha]; exact (g.level a ha).subset

theorem ev_punct_subset_work (ha : Ev (a ∈ levels)) : Ev (Wpunct a ⊆ work a) := /-impl-/
  (h.ev_subset_work ha).mono fun i => (Wpunct_subset _).trans i

theorem ev_mono (ha : Ev (a ∈ levels)) (hb : Ev (b ∈ levels)) (hab : Ev (a ≤ b)) :
    Ev (wedge a ⊆ wedge b) := /-impl-/ by
  obtain ⟨_, g⟩ := h.geom
  evt [g, ha, hb, hab]; exact g.mono ha hb hab

theorem ev_mono_punct (ha : Ev (a ∈ levels)) (hb : Ev (b ∈ levels)) (hab : Ev (a ≤ b)) :
    Ev (Wpunct a ⊆ Wpunct b) := /-impl-/ by
  obtain ⟨_, g⟩ := h.geom
  evt [g, ha, hb, hab]; exact g.mono_punct ha hb hab

end Wedges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
