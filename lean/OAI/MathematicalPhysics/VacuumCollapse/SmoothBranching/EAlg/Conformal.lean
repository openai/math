module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Conformal direction in the Einstein operator

In density notation. The pointwise smooth intertwiner in
`killing_df` lets the identity be used distributionally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Matrix WJ _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "X" => V 4
local notation "G" => Ten ℝ

/-- Convert the density equation back to Ricci. -/
@[expose] def desE (g : G) : Mat 10 10 := (2 : ℝ)⁻¹ • (dewitt g)⁻¹

/-- Further convert to Schouten (up to a factor). -/
@[expose] def schE (g : G) : Mat 10 10 :=
  samples fun v =>
    desE g *ᵥ v - (tr g (desE g *ᵥ v) / 6) • g

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → G} {x : E} {n : ℕ∞ω}

theorem desE_cd (hg : ContDiffAt ℝ n g x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => desE (g y)) x :=
  (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul ((dewitt_cd hg hd).matrix_inv (dewitt_det hd))

theorem schE_cd (hg : ContDiffAt ℝ n g x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => schE (g y)) x := by
  refine samples_cd fun v => ?_
  have hv := (desE_cd hg hd).matrix_mulVec (contDiffAt_const (c := v))
  exact hv.sub (((tr_cd hg hv hd).div_const _).smul hg)
end

theorem schE_mv (g v : G) :
    schE g *ᵥ v = desE g *ᵥ v - (tr g (desE g *ᵥ v) / 6) • g := by
  apply samples_mulVec
  · intro x y
    simp only [mulVec_add, tr_trace, map_add, mul_add, trace_add, add_div, add_smul]
    abel
  · intro r x
    rw [mulVec_smul, tr_trace, map_smul, mul_smul_comm, trace_smul,
      ← tr_trace, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

variable {g h : X → G} {x : X}

section
variable [GeometryAPI] [CurvatureAPI]

theorem ricci_eq_desE (hg : ContDiffAt ℝ 2 g x) (hd : (mat (g x)).det ≠ 0)
    (lam : ℝ) :
    Coord.ricci (fun y => mat (g y)) x - lam • mat (g x) =
      mat (desE (g x) *ᵥ ein lam (j2 g x)) := by
  rw [desE, ein_ricci hg hd, smul_mulVec, mulVec_smul, inv_smul_smul₀ two_ne_zero,
    mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (dewitt_det hd)), one_mulVec,
    map_sub, map_smul, mat_ten_of_isSymm (mat_isMetricAt hg hd).isSymm_ricci]

theorem linearized_ricci {lam : ℝ} (hg : ContDiffAt ℝ 2 g x) (hd : (mat (g x)).det ≠ 0)
    (hz : ein lam (j2 g x) = 0) (hh : ContDiffAt ℝ 2 h x) :
    HasDerivAt (fun t : ℝ => Coord.ricci
      ((fun y => mat (g y)) + t • fun y => mat (h y)) x)
      (lam • mat (h x) + mat (desE (g x) *ᵥ (fderiv ℝ (ein lam) (j2 g x) (j2 h x)))) 0 := by
  have v := Varies.line (g x) (h x)
  have e : DifferentiableAt ℝ (ein lam) (j2 g x) :=
    (ein_cd (x := j2 g x) contDiffAt_const contDiffAt_id hd).differentiableAt one_ne_zero
  have c : DifferentiableAt ℝ desE (g x) :=
    (desE_cd contDiffAt_id hd).differentiableAt one_ne_zero
  have a := (Varies.line (j2 g x) (j2 h x)).map e
  have b := (v.map c).mv a
  rw [hz, mulVec_zero, mulVec_zero, zero_add] at b
  refine (((v.clm mat).const_smul lam).add (b.clm mat)).deriv.congr_of_eventuallyEq ?_
  filter_upwards [v.tendsto.eventually
    (mat.continuous.matrix_det.continuousAt.eventually_ne hd)] with t ht
  have k : ContDiffAt ℝ 2 (g + t • h) x := hg.add (hh.const_smul t)
  rw [show (fun y => mat (g y)) + t • (fun y => mat (h y)) =
          (fun y => mat ((g + t • h) y)) from funext (fun _ => by
            rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]),
    ← j2_line hg hh]
  exact sub_eq_iff_eq_add'.mp (ricci_eq_desE k ht lam)

theorem killing_df [Coord.CK_API] {f : X → ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hd : (mat (g x)).det ≠ 0) (hz : ein 0 (j2 g x) = 0)
    (hf : ContDiffAt ℝ 2 f x) :
    killing (j1 g x) (j1 (fun y i => pd i f y) x) = schE (g x) *ᵥ
      (fderiv ℝ (ein 0) (j2 g x) (j2 (fun y => f y • g y) x)) := by
  have eq : Coord.symgrad (fun y => mat (g y)) (fun y i => pd i f y) x =
      (2 : ℝ) • Coord.hessian (fun y => mat (g y)) f x := by
    have d : ContDiffAt ℝ 1 (fun y i => pd i f y) x :=
      contDiffAt_pi.mpr fun i => hf.pd i le_rfl
    ext i j
    simp only [Coord.symgrad, Coord.hessian, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      ← pd_apply (d.differentiableAt one_ne_zero), pd_comm hf]
    ring
  have h := linearized_ricci hg hd hz (hf.fun_smul hg)
  simp only [zero_smul, zero_add, map_smul] at h
  have a := Coord.CK_API.conformal_ricci (mat_isMetricAt hg hd) hf h
  apply mat_injective
  rw [killing_j1 (hg.differentiableAt (by decide)), eq, ← mul_smul,
    show (-1 / 2 : ℝ) * 2 = -1 by norm_num, neg_one_smul, a, schE_mv, map_sub, map_smul, tr_eq]
  rfl

end

theorem fderiv_ein_self {z : Jet2 G} (hd : (mat z.1.1).det ≠ 0) :
    fderiv ℝ (ein 0) z z = 0 := by
  have h := (Varies.line z z).map
    ((ein_cd (lam := fun _ => 0) contDiffAt_const contDiffAt_id hd).differentiableAt one_ne_zero)
  refine h.unique ((Varies.const (ein 0 z)).congr ?_)
  have ne : ∀ᶠ t : ℝ in 𝓝 0, 1 + t ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by simp)
  filter_upwards [ne] with t ht
  simpa only [add_smul, one_smul, mul_zero] using! (ein_smul ht hd 0).symm

theorem fderiv_ein_const (hd : (mat (g x)).det ≠ 0) (r : ℝ) :
    fderiv ℝ (ein 0) (j2 g x) (j2 (r • g) x) = 0 := by
  rw [j2_smul, map_smul, fderiv_ein_self, smul_zero]
  exact hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg
