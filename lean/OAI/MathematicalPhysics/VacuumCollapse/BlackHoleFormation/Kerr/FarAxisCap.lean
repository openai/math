module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCoord
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.CapChange
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBase
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth

/-!
# Comparing Cartesian and conormal caps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter Topology

namespace Drum
variable (d) (z : ∀ [UIdx], d.zone.Loc) (n : ℕ)

theorem baseLim_eventually : ∀ᶠ y in 𝓝 (d.baseLim z), x y < 2 :=
  continuous_x.continuousAt.eventually (gt_mem_nhds ((d.x_baseLim_le z).trans_lt (by norm_num)))

theorem vec_pcap (a : Axis) :
    Jet.PCap z n false (d.vec a) 1 := by
  refine (Jet.base_pCap z n).local_post (d.near_baseLim z)
    ((d.baseLim_eventually z).mono fun _ hy => a.cd_vec hy) ?_
  exact Ev.of_forall (Eventually.of_forall fun _ => by
    cases a <;> simp [Jet.run_base, Axis.vec, ang, x, sp_tx])

theorem jx_pcap : Jet.PCap z n false d.jx 1 :=
  (Jet.base_pCap z n).local_post (d.near_baseLim z)
    ((d.baseLim_eventually z).mono fun _ hy => contDiffAt_x hy)
    (Ev.of_forall (Eventually.of_forall fun _ => by simp [Jet.run_base, x, sp_tx]))

theorem jang_pcap : Jet.PCap z n false d.jang 1 :=
  (Jet.base_pCap z n).local_post (d.near_baseLim z)
    ((d.baseLim_eventually z).mono fun _ hy => contDiffAt_ang hy)
    (Ev.of_forall (Eventually.of_forall fun _ => by simp [Jet.run_base, ang, sp_tx]))

theorem jxi_pcap (hx : 1 ≲ x z.val) : Jet.PCap z n false d.jxi 1 :=
  (d.jx_pcap z n).local_post (d.near_x_baseLim z)
    ((lt_mem_nhds (d.x_baseLim_pos z hx)).mono fun _ h => contDiffAt_id.inv h.ne')
    (Ev.of_forall (Eventually.of_forall fun _ => rfl))

end Drum

namespace Jet.Cap
variable {z : ∀ [UIdx], d.zone.Loc} {n : ℕ} {b : Bool} {f : Jet d.zone E} {r : Hy ℝ}

/-- Conormal estimates follow from Cartesian ones. -/
theorem zcap (h : PCap z n b f r) : ZCap z n b f r :=
  PCap.toCap h (d.vec_pcap z _)

/-! For the converse, express the coordinate vectors as a combination of the
five conormal axes, with regular coefficients except for an explicit 1/x multiplying
the radial axis. -/

private def coeff (v : V 4) (a : Axis) (y : V 4) : ℝ :=
  match a with
  | .time => v 0
  | .radial => -(ang y ⬝ᵥ sp v)
  | .ang i => (2 - x y)⁻¹ * (ang y ⨯₃ sp v) i

private theorem cd_coeff (v : V 4) (a : Axis) {y : V 4}
    (hy : x y < 2) : ContDiffAt ℝ ∞ (coeff v a) y := by
  cases a with
  | time => exact contDiffAt_const (c := v 0)
  | radial =>
    have h := contDiffAt_ang (k := ∞) hy
    refine ContDiffAt.neg ?_
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp h i).mul contDiffAt_const
  | ang i =>
    have h := (LinearMap.toContinuousLinearMap
      (crossProduct.flip (sp v))).contDiff.contDiffAt.comp y (contDiffAt_ang (k := ∞) hy)
    exact ((contDiffAt_const.sub (contDiffAt_x hy)).inv (sub_pos.mpr hy).ne').mul
      ((contDiffAt_pi.mp h) i)

private def coeffJ (d : Drum) (v : V 4) (a : Axis) : Jet d.zone ℝ :=
  of d.zone (coeff v a) fun y =>
    cd_coeff v a (d.good.x_lt y.property)

private theorem cap_coeff (v : V 4) (a : Axis) :
    ZCap z n false (coeffJ d v a) 1 := by
  apply zcap
  refine (base_pCap z n).local_post (d.near_baseLim z)
    ((d.baseLim_eventually z).mono fun _ => cd_coeff v a) ?_
  exact Ev.of_forall (Eventually.of_forall fun _ => by
    cases a <;> simp [coeffJ, run_base, coeff, x, ang, sp_tx])

private theorem coeff_decompose (v : V 4) :
    Jet.const d.zone v =
      coeffJ d v .time • d.vec .time + coeffJ d v .radial • (d.jxi • d.vec .radial) +
        ∑ i, coeffJ d v (.ang i) • d.vec (.ang i) := by
  apply Jet.ext; intro j z
  simp only [coeffJ, run_const, run_add, run_smul, run_of, coeff, Drum.vec_apply, run_sum]
  symm
  simpa only [div_eq_mul_inv, Finset.smul_sum, mul_smul, Drum.jxi_apply] using
    vec_decompose (d.good.x_lt z.property) (d.good.x_pos z.property).ne' v

/-- One full derivative from conormal and normal derivatives. -/
theorem P_radial (h : ZCap z (n+1) b f r)
    (hd : ZCap z n b (d.jxi • f.Z .radial) r) (j : Fin 4) :
    ZCap z n b (P j f) r := by
  have ha (a : Axis) := (cap_coeff (Pi.single j 1) a).smul_unit (h.D a)
  have hr := (cap_coeff (Pi.single j 1) .radial).smul_unit hd
  rw [P, coeff_decompose, D_add_left, D_add_left, D_sum_left]
  simp_rw [D_smul_left]
  exact ((ha _).add hr).add (Cap.sum fun i _ => ha _)
/-- On compact subannuli, Cartesian estimates follow from conormal ones. -/
theorem pcap (h : ZCap z n b f r) (hx : 1 ≲ x z.val) : PCap z n b f r := by
  induction n generalizing f with
  | zero => exact cap_zero_iff.mpr h.val
  | succ n ih =>
    exact Cap.step h.val fun j => ih (h.P_radial ((d.jxi_pcap z _ hx).zcap.smul_unit (h.D .radial)) j)

end Jet.Cap

open Jet in
theorem Drum.jx_cap (d : Drum) (z : ∀ [UIdx], d.zone.Loc) (n : ℕ) :
    ZCap z n false d.jx (x z) := by
  have hv : ‖d.jx z‖ ≲ x z := (abs_same _).bound
  induction n with
  | zero => exact cap_zero_iff.mpr hv
  | succ n ih =>
    refine Cap.step hv fun i => ?_
    change ZCap z n false (d.jx.Z i) (x z)
    rw [d.Z_jx]
    split
    · exact ih
    · exact Cap.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
