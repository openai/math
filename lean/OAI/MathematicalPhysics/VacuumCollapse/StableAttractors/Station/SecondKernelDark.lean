module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeakerAdj
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkVacuum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTest

-- internal

/-!
# Dark fields: transfer, vacuum, microlocal properties ([V] I1,J6)

In particular, under forward PBH at a lobby, all adjoint fields satisfy
the linearized vacuum equation. As in J6, we show the unstable coefficient
map kills gauge forces; here a finite regularity version suffices on a whole cylinder.

Use `Good.adjoints` and `Good.rayFields`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section
noncomputable section

open Kernel Beat Weak ER MeasureTheory Veil Filter
variable {c : Source.Config}

/-- Kernel transforms and gauge orthogonality in the PBH test.
The two ray transforms here are Beat inputs; `Valid` includes transport
and, for the weak-field case, wavefront control; `Linear` refers to
local linearity in the null covector. The forward transform is used on
arcs reaching a lobby passage; the backward one, a positive-gap exit.
The adjoint vacuum and gauge orthogonality results assume forward rank. -/
structure RayFields (s : Station c) (R : ℝ) : Prop where
  inside_clear : inside s ⊆ s.clear
  unstable_smooth (b) : COn ⊤ (s.unstableField b) (inside s)
  forward_valid (b) {z} : ForwardSky s R z → (s.forward b).Valid z
  forward_smooth (b) {z} : ForwardSky s R z →
    CAt ⊤ (s.incoming (s.unstableField b)) z
  forward_linear {b z} : ForwardSky s R z → Cyl.rad z.1 < R →
    b ∈ s.inDark R → (s.forward b).Linear z
  forward_vac (b) {x} : x ∈ inside s → (s.forward b).Vac x
  backward_valid (v) {z : Z} :
    (∃ t, s.Exit (z.sky s.glass) t) → (s.backward v).Valid z
  backward_smooth (v) {z : Z} :
    (∃ t, s.Exit (z.sky s.glass) t) → hgap s z.1 < 0 →
    (s.backward v).Smooth z
  backward_zero (v) {z : Z} :
    (∃ t, s.Exit (z.sky s.glass) t) → 0 < hgap s z.1 →
    WEq (s.backward v).y 0 z
  backward_linear {v} {z : Z} :
    (∃ t, s.Exit (z.sky s.glass) t) → Cyl.rad z.1 < R →
    v ∈ s.outDark R → (s.backward v).Linear z
  backward_vac (pb : s.inDark R = ⊥) (v) {x} : x ∈ s.clear → (s.backward v).Vac x
  /-- The unstable coefficient map kills forcing by gauge sources
  (here `B` is the gauge-source operator, not the B-response). -/
  gauge (pb : s.inDark R = ⊥) {f : TenF} {a : VecF} :
    Transient c f → COn 500 a (Cyl.tube 1) →
    (∃ t, ∀ x ∈ Cyl.tube 1, x 0 ≤ t → a x = 0) →
    (∀ x ∈ Cyl.tube 1,
      f x = toAccel (s.orbit.g x) (s.orbit.law.B s.orbit.g a x)) →
    s.orbit.retU f = 0

variable [c.Ready] {s : Station c} {R : ℝ}

theorem Good.rayFields (h : s.Good) (hl : s.Lobby R) : s.RayFields R := /-impl-/
  open DarkTransform DarkTest DarkVacuum in {
    inside_clear _ hx := h.clear_inside hx
    unstable_smooth := (h.studio hl).unstable_smooth
    forward_valid b := forward_valid h hl b
    forward_smooth b := forward_smooth h hl b
    forward_linear := linear_in h hl
    forward_vac b := forward_vac h b
    backward_valid v := backward_valid h hl v
    backward_smooth v _ hx hg :=
      ⟨_, backward_read h hl v (exit_sky_iff.mp hx) hg.ne⟩
    backward_zero v := backward_zero h hl v
    backward_linear := linear_out h hl
    backward_vac pb v := backward_vac h hl pb v
    gauge pb := gauge h hl pb
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
