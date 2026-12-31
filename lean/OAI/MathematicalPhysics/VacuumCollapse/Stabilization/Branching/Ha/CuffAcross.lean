module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Cuff and tunnel

Equivalent overlap formulations in the tunnel of admissible switchings.
Conversion of the chamber outflow and goodness conditions from the
base metric conditions. In particular:

* `Tunnel.cuff_iff`, `Tunnel.dcuff_iff`
* `Mantle.out_i`, `Mantle.rim_e`, `Mantle.edge_e`, `Mantle.tunnel`
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Extensions.Matrix
open SmoothBranching

open Matrix SmoothBranching.WJ Set Filter SmoothBranching.World SmoothBranching.Cyl Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => V 4
local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "M" => Mat 4 4

variable {r : ℝ} {g : Fabric} {u v du dv : U} {z : Z}

section
open SmoothBranching.Extensions

private def passL (z : Z) : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
  { toFun := fun m => Real.exp (-2 * radClockF (sp z)) •
      ((jacmat switchF z)ᵀ * m * jacmat switchF z)
    map_add' := fun m n => by rw [mul_add, add_mul, smul_add]
    map_smul' := fun r m => by rw [mul_smul_comm, smul_mul_assoc, smul_comm _ r]; rfl }

private theorem symm (z : Z) (a : G) : (switchMat z a).IsSymm := by
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (decode_sym _).eq, Matrix.mul_assoc]

private theorem passD {a : G} (ha : Sliced (switchMat z a)) (b : G) :
    fderiv ℝ decode (pass z a) (fderiv ℝ (pass z) a b) =
      passL z (fderiv ℝ decode a b) := by
  have dd (x) : ContDiffAt ℝ 1 decode x := decode_cd contDiffAt_id
  have hs : ContDiffAt ℝ 1 (switchMat z) a :=
    (passL z).contDiff.contDiffAt.comp a (dd a)
  have hp : DifferentiableAt ℝ (pass z) a :=
    (encode_cd hs ha).differentiableAt one_ne_zero
  have he : decode ∘ pass z =ᶠ[𝓝 a] passL z ∘ decode :=
    (hs.continuousAt.tendsto.eventually_sliced ha (.of_forall (symm z))).mono fun _ hx =>
      decode_encode_sliced hx
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((dd _).differentiableAt one_ne_zero) hp,
    fderiv_comp _ (passL z).differentiableAt ((dd _).differentiableAt one_ne_zero),
    (passL z).fderiv] at h
  exact DFunLike.congr_fun h b

private theorem passL_eq (z : Z) (m n : M) :
    Real.exp (seam .e z) • n =
      (jacmat switchF z)ᵀ * (Real.exp (seam .i (switchF z)) • m) * jacmat switchF z
      ↔ n = passL z m := by
  have h : seam .i (switchF z) = seam .e z + -2 * radClockF (sp z) := by
    simp only [seam, scaleLog, Ch.sgn, switchF_time]
    ring
  rw [mul_smul_comm, smul_mul_assoc, h, Real.exp_add, mul_smul,
    smul_right_inj (Real.exp_ne_zero _)]
  rfl

theorem gland_switch_iff :
    gland .e v z = pullMat (jacmat switchF z) *ᵥ gland .i u (switchF z) ↔
      met v z = switched u z := by
  rw [← mat_injective.eq_iff, mat_pullMat, mat_gland, mat_gland, passL_eq]
  rfl

theorem across_gland (hs : Sliced (switched u z)) :
    gland .e (across u) z =
      pullMat (jacmat switchF z) *ᵥ gland .i u (switchF z) := by
  rw [gland_switch_iff, met, Ground.uncurry, across, tx_sp]
  exact decode_encode_sliced hs

private theorem across_good (hs : Sliced (switched u z)) :
    Reduced.Good ((across u).uncurry z) := by
  rw [Ground.uncurry, across, tx_sp]
  exact good_encode hs

theorem gland_across_iff (hs : Sliced (switched u z)) :
    gland .e v z = pullMat (jacmat switchF z) *ᵥ gland .i u (switchF z) ↔
      v.uncurry z = (across u).uncurry z := by
  rw [← across_gland hs, gland_inj _ (across_good hs)]

theorem dAcross_dGland (hs : Sliced (switched u z)) (du) :
    dGland .e (across u) (dAcross u du) z =
      pullMat (jacmat switchF z) *ᵥ dGland .i u du (switchF z) := by
  rw [← mat_injective.eq_iff, mat_pullMat, mat_dGland, mat_dGland, passL_eq]
  simpa only [Ground.uncurry, across, dAcross, tx_sp] using passD hs (du.uncurry (switchF z))

theorem dGland_dAcross_iff (hs : Sliced (switched u z))
    (h : v.uncurry z = (across u).uncurry z) :
    dGland .e v dv z = pullMat (jacmat switchF z) *ᵥ dGland .i u du (switchF z) ↔
      dv.uncurry z = (dAcross u du).uncurry z := by
  rw [← dAcross_dGland hs, dGland_congr .e h rfl, dGland_inj _ (across_good hs)]

end

section

variable (hs : Tunnel u)
include hs

theorem Tunnel.cuff_riff :
    Cuff u v ↔ EqOn v.uncurry (across u).uncurry overlap :=
  forall_congr' fun z => forall_congr' fun hz =>
    gland_across_iff (hs.sliced z hz)

theorem Tunnel.dcuff_riff (h : Cuff u v) :
    DCuff u v du dv ↔ EqOn dv.uncurry (dAcross u du).uncurry overlap :=
  forall_congr' fun z => forall_congr' fun hz =>
    dGland_dAcross_iff (hs.sliced z hz) ((hs.cuff_riff.mp h) hz)

omit hs in
private theorem eqOn_iff :
    EqOn u.uncurry v.uncurry overlap ↔
      ∀ t x, radF x ∈ Icc 0.123 0.133 → u t x = v t x :=
  ⟨fun h t x hx => by simpa using h (x := tx t x) (by simpa [overlap]),
    fun h z hz => h _ _ hz⟩

theorem Tunnel.cuff_iff :
    Cuff u v ↔ ∀ t x, radF x ∈ Icc 0.123 0.133 → v t x = across u t x :=
  hs.cuff_riff.trans eqOn_iff

theorem Tunnel.dcuff_iff (h : Cuff u v) :
    DCuff u v du dv ↔
      ∀ t x, radF x ∈ Icc 0.123 0.133 → dv t x = dAcross u du t x :=
  (hs.dcuff_riff h).trans eqOn_iff

end

variable {east : Setup} {ξ dξ : Slots ℝ}

theorem Pairing.cuff (h : Pairing east ξ r u v) : Cuff u v :=
  h.tunnel.cuff_iff.mpr h.rim

theorem Pairing.dcuff (h : Pairing east ξ r u v)
    (hd : Variation east ξ r u v du dv dξ) : DCuff u v du dv :=
  (h.tunnel.dcuff_iff h.cuff).mpr hd.rim

/-! ## From Base -/

namespace Mantle

private theorem grad_iff (C : Cone 4) (a : Z → ℝ) :
    C.temporal (grad a z) ↔ Rising C z a := by
  simp only [Cone.temporal, grad_dot, Rising]

variable (h : Mantle r g u v) (hb : Base g)
include h

theorem met_i (hz : sp z ∈ ki) : met u z = gi g z := (h.i z hz).symm

theorem met_e (hz : sp z ∈ ke r) : met v z = geP g z := (h.e z hz).symm

theorem switched_eq (hz : z ∈ overlap) : switched u z = geP g z := by
  rw [ge_eqP _ (belt_overlap hz), h.i _ (ki_overlap (switchF_overlap hz)), ← neg_mul]
  rfl

include hb

theorem tunnel : Tunnel u where
  sliced z hz := by
    rw [h.switched_eq hz]
    exact hb.sliced_eP (le_trans (by norm_num) hz.1)
  out z hz := by
    rw [h.switched_eq hz, grad_iff]
    exact hb.rad_eP ⟨le_trans (by norm_num) hz.1, hz.2.trans (by norm_num)⟩

theorem out_i : Outflow (met u) (Icc 0.112 0.133) := by
  intro z hz
  rw [h.met_i hz.2, grad_iff]
  exact hb.rad_i ⟨hz.1, hz.2.trans (by norm_num)⟩

theorem rim_e (hr : 0.140 ≤ r) : OutflowE (met v) (Icc 0.123 0.140) := by
  intro z hz
  rw [h.met_e ⟨hz.1, hz.2.trans hr⟩, grad_iff]
  exact hb.rad_eP ⟨le_trans (by norm_num) hz.1, by convert hz.2 using 1; norm_num⟩

omit h hb in
theorem edge_e (_h : Mantle r g u v) (_hb : Base g) (_hr : r ≤ 0.203) : OutflowE (met v) (Icc 0.182 r) := by
  intro z hz
  exact False.elim ((radF_lt _).not_ge (le_trans (by norm_num) hz.1))

theorem goodI (t x) (hx : x ∈ ki) : Reduced.Good (u t x) := by
  simpa using h.good_i hb (z := tx t x) (by simpa)

theorem goodE (t x) (hx : x ∈ ke r) : Reduced.Good (v t x) := by
  simpa using h.good_e hb (z := tx t x) (by simpa)

theorem rim (hr : 0.133 ≤ r) :
    ∀ t x, radF x ∈ Icc 0.123 0.133 → v t x = across u t x :=
  (h.tunnel hb).cuff_iff.mp (h.cuff hr)

theorem drim (hr : 0.133 ≤ r) {dg : Fabric} (hd : DMantle r u v dg du dv) :
    ∀ t x, radF x ∈ Icc 0.123 0.133 → dv t x = dAcross u du t x :=
  ((h.tunnel hb).dcuff_iff (h.cuff hr)).mp (hd.dcuff hr)

end Mantle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
