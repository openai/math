module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamIndex
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.AudioGeom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Medium

/-!
# Indicial expansion for the exterior operator

We use the *actual* LC evaluator in the sector; on the red ray
we insert the stem version. This convention also covers the
first variation. Expansion follows by reading this field as the
capsule's wave (using equality only on the sector).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

variable {θ : Turf} {B : Board θ} {z : Hy ℂ}
variable [Cusp.Engine] {l : Hy (P → Lilt θ)} {v : Hy (P → Duo (Lilt θ))}

lemma prominence (h : B.Medium U l) (hp : Ev (p ∈ U)) :
    B.capsule.lead ≤ θ.prominence := by
  have b : Cusp.Bright θ B.capsule.S.r :=
    ev_const.mp ((hp.and h.ready.well).mono fun ⟨hp,w⟩ => (w _ hp).bright)
  have n := (abs_lt.mp b.near).2
  unfold Turf.Splan at n
  unfold Capsule.lead Rates.m Rates.mean Turf.prominence
  push_cast
  linarith [b.valid.α_pos 0,b.valid.α_pos 1, Nat.cast_nonneg (α := ℝ) θ.B]

lemma short_power (h : B.Medium U l) :
    JointPure .base U B.S 1 B.capsule.lead (fun q => B.short (l q)) where
  band p hp := (h.short.mono_b h.ready.sector.wvalid
    (.of_forall (le_add_of_le_of_nonneg (h.prominence hp) (by norm_num)))).band p hp
  lower := h.short.lower

lemma dshort_power (h : B.Medium U l) (d : B.MediumPair z U l v) (i : Bool) :
    JointPure .base U B.S (fare B.P z) (B.capsule.lead - 1)
      (fun q => B.dshort (l q) (v q i)) where
  band p hp := ((d.dshort i).mono_b h.ready.sector.wvalid
    (.of_forall ((sub_le_self _ zero_le_one).trans (h.prominence hp)))).band p hp
  lower := (d.dshort i).lower

variable (h : B.Medium U l) (a : B.Axle)
include h a

private lemma copy :
    Ev (∀ q ∈ U, ∀ x ∈ B.S.domain, CopyAt
      (B.gInput (l q)) (B.capsule.waveInput (B.muted (l q)) (B.short (l q)))
      (chart (l q).frame x)) := by
  filter_upwards [h.wave a,h.proper] with _ e m
  intro q hq x hx
  refine ⟨rfl,rfl,?_⟩
  rw [gInput_u,Capsule.waveInput,Capsule.Packet.inputWith_u]
  exact (e q hq).symm.eventuallyEq_of_mem
    ((a.isOpen_sectorAt (m q hq).fit).mem_nhds (a.chart_sectorAt (m q hq).fit hx))

private lemma dcopy (d : B.MediumPair z U l v) (i : Bool) :
    Ev (∀ q ∈ U, ∀ x ∈ B.S.domain, CopyAt
      (B.dgInput (v q i))
      (B.capsule.dwaveInput (B.muted (l q)) (B.muteVar (v q i))
        (B.short (l q)) (B.dshort (l q) (v q i)))
      (chart (l q).frame x)) := by
  filter_upwards [h.dwave a d,h.proper] with _ e m
  intro q hq x hx
  refine ⟨rfl,rfl,?_⟩
  rw [dgInput_u,Capsule.dwaveInput,Capsule.Packet.inputWith_u]
  exact (e q hq i).symm.eventuallyEq_of_mem
    ((a.isOpen_sectorAt (m q hq).fit).mem_nhds (a.chart_sectorAt (m q hq).fit hx))

omit a in
lemma open_U : IsOpen U := ev_const.mp h.ready.region.open_

variable [Capsule.ForwardAPI]

lemma actual_zoom :
    JointZoom .base U B.S 1 (0.44 * θ.α) (B.actualLC ∘ l) := by
  have j := h.ready.forward.zoom h.short_power (h.safe a)
  refine zoom_change j h.open_U a.sector_valid ?_
  exact (h.copy a).mono fun e q hq x hx => (e q hq x hx).alc

lemma dactual_zoom (d : B.MediumPair z U l v) (i : Bool) :
    JointZoom .base U B.S (fare B.P z) (0.44 * θ.α)
      (fun q => B.dActualLC (l q) (v q i)) := by
  have j := (h.ready.forwardD (d.variation i)).zoom
    h.short_power (h.dshort_power d i) (h.safe a)
  refine zoom_change j h.open_U a.sector_valid ?_
  exact ((h.copy a).and (h.dcopy a d i)).mono fun ⟨e,k⟩ q hq x hx =>
    (e q hq x hx).dalc (k q hq x hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Medium
