module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticSheet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

open scoped Names

open_stabilization_methods

/-!
# Linear vertex charts
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Matrix

def ruler (v : Vertex) : V 4 →L[ℝ] V 4 := v.L⁻¹ • mulVecB v.E⁻¹

def panel (v : Vertex) : Sheet where
  Z z := ruler v (z-v.x)
  L := v.L

section
variable {v : Vertex} (hl : v.L ≠ 0) (he : v.E.det ≠ 0)

lemma panel_cd (v : Vertex) (k : ℕ) : ContDiff ℝ k (panel v).Z :=
  (ruler v).contDiff.comp (contDiff_id.sub contDiff_const)

lemma panel_der (v : Vertex) (z : V 4) : HasFDerivAt (panel v).Z (ruler v) z :=
  (ruler v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)

lemma panel_arg {r : ℝ} (hr : r ≠ 0) (v : Vertex) (y : V 3) :
    (panel v).arg r (v.x + r • tx 0 y) = v.plane y := by
  simp only [Sheet.arg,panel,add_sub_cancel_left,map_smul,inv_smul_smul₀ hr]; rfl

include hl

lemma panelF (z : V 4) : (panel v).F z = v.E⁻¹ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Sheet.F,smul_mulVec,jacmat_mulVec,(panel_der v z).fderiv]
  simp [ruler,mulVecB_apply,panel,smul_inv_smul₀ hl]

include he

lemma ruler_inv (z : V 4) : v.L • (v.E *ᵥ ruler v z) = z := by
  simp [ruler,mulVecB_apply,mulVec_smul,mulVec_mulVec,mat_mul_inv he,smul_inv_smul₀ hl]

lemma frame_arg {r : ℝ} (hr : r ≠ 0) (z : V 4) :
    (v.L*r) • (v.E *ᵥ (panel v).arg r z) = z-v.x := by
  rw [Sheet.arg,mulVec_smul,mul_smul,smul_inv_smul₀ hr]
  exact ruler_inv hl he _

lemma panel_variant {r : ℝ} (hr : r ≠ 0) (g : Fabric) :
    (panel v).variant r (inFrame r v g) = met g := by
  funext z
  rw [Sheet.variant,inFrame,panelF hl,frame_arg hl he hr,add_sub_cancel,
    Pulse.mat_action,pull_pull_inv _ he]
  rfl

end

/-- A macroscopically framed vertex. -/
structure Frame (g : Hy Met) (v : Hy Vertex) : Prop where
  basis : BasisOK (g v.x) v.E
  length : Plus v.L

lemma Foundation.frame_at {d : Hy Kit} (h : Foundation d)
    {i : Hy Lift} (hi : Ev (d.has i)) (hx : Solid (d.vertex i).x) :
    Frame (met d.g) (d.vertex i) := ⟨h.basis hi,h.lengthPlus hi hx⟩

lemma M_size (y : Hy (V 4)) : Ev (1 ≤ Phase.M y) ∧ Phase.M y ≐ (1 + ‖y‖) := by
  unfold Phase.M
  constructor
  · exact .of_forall (le_add_of_nonneg_right (rad_nonneg _))
  ugrow [rad_norm y]

namespace Frame
open scoped SmoothBranching.FilterAll

variable {g : Hy Met} {v : Hy Vertex} (h : Frame g v)
include h

lemma det : Ev (v.E.det ≠ 0) := h.basis.actual.mono Ortho.det

lemma F : Ev (∀ z, (panel v).F z = v.E⁻¹) :=
  h.length.ne.mono fun i => panelF i

lemma flat : Ev (∀ z, (panel v).flat z = g v.x) := by
  filter_upwards [h.F,h.basis.actual] with _ i j z
  rw [Sheet.flat,i]
  exact j.pull_back

lemma pitch (a : Hy ℝ) (n : Hy (V 3)) :
    Ev (∀ z, sp ((panel v).carrier a n z) = a • v.pitch n) :=
  h.F.mono fun i z => by rw [Sheet.carrier,i]; exact readout_pitch v a n

lemma bound : ‖ruler v‖ ≲[mac] 1 := by
  unfold ruler; vgrow [h.length.size,h.basis.inv_bound]

lemma ruler_size (z : Hy (V 4)) : ‖ruler v z‖ ≐[mac] ‖z‖ := by
  have i : Ev (v.L • mulVecB v.E (ruler v z) = z) :=
    filter_all _ => ruler_inv ¡(h.length.ne) ¡(h.det) z
  vgrow [i,h.basis.bound,h.length.size,h.bound]

lemma Z_size (z : Hy (V 4)) : ‖(panel v).Z z‖ ≐[mac] ‖z-v.x‖ :=
  h.ruler_size _

lemma plane (y : Hy (V 3)) : ‖v.plane y‖ ≐[mac] ‖y‖ := by
  change ‖ruler v (tx 0 y)‖ ≐[mac] _
  simpa [norm_tx] using h.ruler_size (tx 0 y)

lemma staff {β : Budget} {R : Hy ℝ} (hb : mac ≤ β) (hr : Ev (R ≠ 0)) (z : Hy (V 4)) :
    Sheet.Staff β R (panel v) z where
  hb := hb
  ne := hr
  length := h.length
  cd k := .of_forall (panel_cd _ k).contDiffAt
  upright := h.basis.upright.halo.congr (h.F.mono fun i => (i z).symm)
  jet :=
    BJet.congr_f (f := fun _ => v.E⁻¹) (AllJetAt.const (h.basis.inv_bound.mono hb))
      (h.F.mono fun i => .of_forall i)

variable {R : Hy ℝ} (hr : Ev (0 < R)) {z : Hy (V 4)}
include hr

lemma arg (z : Hy (V 4)) : ‖(panel v).arg R z‖ ≐[mac] ‖z-v.x‖ / R := by
  simp only [Sheet.arg,norm_smul,Real.norm_eq_abs]
  ugrow [h.Z_size z,hr]

lemma M (z : Hy (V 4)) : Phase.M ((panel v).arg R z) ≐[mac] (R + ‖z-v.x‖) / R := by
  ugrow [hr,h.arg hr z,M_size ((panel v).arg R z)]

lemma direction {f : Hy Half} (hz : Ev (0 ≤ f.sign * (z 0 - v.x 0))) :
    Ev (0 ≤ f.sign * (v.E 0 ⬝ᵥ (panel v).arg R z)) := by
  filter_upwards [hz,h.length.pos,h.det,hr] with _ s l e r
  have i : v.L * R * (v.E 0 ⬝ᵥ (panel v).arg R z) = z 0 - v.x 0 :=
    congrFun (frame_arg l.ne' e r.ne' z) 0
  rwa [← i,mul_left_comm,mul_nonneg_iff_of_pos_left (mul_pos l r)] at s

lemma side [Zoom] [Early] {f : Hy Half} (hz : Ev (0 ≤ f.sign * (z 0 - v.x 0))) :
    Phase.Side f ((panel v).arg R z) :=
  ⟨_,temporal_of_halo h.basis.time,by
    have k := h.direction hr hz
    simp only [neg_mul]
    have i := k.mono (fun i => max_eq_left (neg_nonpos.mpr i))
    ugrow [i]⟩

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
