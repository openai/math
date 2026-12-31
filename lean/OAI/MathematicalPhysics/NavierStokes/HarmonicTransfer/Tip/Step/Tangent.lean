module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.LowFrequencyField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.ConormalRegularityViaMotion
import OAI.Analysis.AsymptoticField.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull

/-! # Normal and vacuum gains; finishing the velocity estimates

The strong bounds rely on simple 3D linear algebra together with
conormal estimates.

* Normal component of a curl depends only on tangential derivatives.
  Apply to the potential of local velocity, pulled back as a one-form.
  This gives an extra gain on the normal component of the relative velocity.
* Where the divergence and curl are small, control on tangential derivatives
  gives control on all first derivatives. Apply to the full physical velocity, on
  the whole of the low-vorticity region.

These are pointwise gains; already having (rougher) conormal estimates
one can then interpolate conormal derivatives in downstream applications.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Tip.Step.VelocityAux

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology FastCol

variable [Scale]

/-! ## Linear algebra -/

/-- If the restriction to a hyperplane is small, the matrix
is small up to rank one with prescribed second factor. -/
theorem to_rank_one (A : Mat) (n : AsymptoticVector3) {b : ℝ}
    (h : ∀ w, ‖w‖ ≤ 1 → n ⬝ᵥ w = 0 → ‖A *ᵥ w‖ ≤ b) :
    ∃ v, ‖A - Matrix.vecMulVec v n‖ ≤ b := by
  let p := (n ⬝ᵥ n)⁻¹ • n
  refine ⟨A *ᵥ p, ?_⟩
  have hb : 0 ≤ b := (norm_nonneg _).trans (h 0 (by simp) (by simp))
  refine (Matrix.norm_le_iff hb).mpr (fun i j => ?_)
  have hv : ‖asymptoticUnitVec j - n j • p‖ ≤ 1 := by
    unfold p
    by_cases hn : n = 0
    · simp [hn, norm_asymptoticUnitVec]
    trop [norm_pos_iff.mpr hn, norm_dotProduct_self n, norm_le_pi_norm n j, norm_asymptoticUnitVec j]
  have he : n ⬝ᵥ (asymptoticUnitVec j - n j • p) = 0 := by
    by_cases hn : n = 0
    · simp [hn]
    have hne : n ⬝ᵥ n ≠ 0 := (asymptoticVector_dot_self_pos hn).ne'
    simp [p, asymptoticUnitVec, dotProduct_sub, dotProduct_smul, hne]
  have hh := (norm_le_pi_norm _ i).trans (h _ hv he)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, asymptoticUnitVec, Matrix.mulVec_single_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hh
  exact hh

theorem normal_axial (A : Mat) (n : AsymptoticVector3) {b : ℝ} (hn : ‖n‖ ≤ 1)
    (h : ∀ w, ‖w‖ ≤ 1 → n ⬝ᵥ w = 0 → ‖A *ᵥ w‖ ≤ b) :
    ‖n ⬝ᵥ axial A‖ ≤ b := by
  obtain ⟨v, hv⟩ := to_rank_one A n h
  have he : ‖n ⬝ᵥ axial (A - Matrix.vecMulVec v n)‖ ≤ b :=
    (norm_dotProduct_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans
      ((norm_axial_le _).trans hv))
  rwa [axial_sub, axial_vecMulVec, dotProduct_sub, dot_self_cross, sub_zero] at he

open VacuumStrain in
theorem norm_via_tangent (A : Mat) (n : AsymptoticVector3) {b : ℝ}
    (ht : ‖A.trace‖ ≤ b) (ha : ‖axial A‖ ≤ b)
    (h : ∀ w, ‖w‖ ≤ 1 → n ⬝ᵥ w = 0 → ‖A *ᵥ w‖ ≤ b) :
    ‖A‖ ≤ b := by
  obtain ⟨v, hv⟩ := to_rank_one A n h
  have he : ‖recover A n‖ ≤ b := by
    rw [← recover_sub_rank A v]
    exact (norm_recover ..).trans hv
  have hr : ‖Matrix.vecMulVec (column A n) n‖ ≤ b := by
    refine (norm_vecMulVec_le ..).trans ?_
    rw [norm_axial_eq] at ha
    unfold column
    trop [ht, ha, norm_mulVec_le (Aᵀ - A) n, norm_dotProduct_self n]
  unfold recover at he
  trop [he, hr]

variable [Params]

namespace World

variable (M : World) {x : AsymptoticVector3}

theorem inv_eq (x) : (M.J x)⁻¹ = (M.J x).det⁻¹ • (M.J x).adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-! ## Tangential control and the normal gain -/

/-- Normal covector in label coordinates. -/
def ν (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => M.s.normal x 0 (asymptoticUnitVec i)

theorem normal_eq (x v) : M.s.normal x 0 v = M.ν x ⬝ᵥ v := by
  rw [dotProduct_comm]
  conv_lhs => rw [← sum_smul_asymptoticUnitVec v]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, ν]

theorem ν_le (hx : M.s.mark x) (hc : ¬ M.s.cap x) : ‖M.ν x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
  have h := M.good.normal_bound hx hc (v := 0) (by simp) (asymptoticUnitVec i)
  rwa [norm_asymptoticUnitVec] at h

theorem tangent (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    {f : AsymptoticVector3 → AsymptoticVector3} {A} (hf : M.s.Co x f A)
    {v} (hv : M.ν x ⬝ᵥ v = 0) :
    ‖jacobianWithin univ f x *ᵥ v‖ ≤ A / shortLen x * (te 1 * ‖v‖) := by
  have h := hf.dirDerivWithin_est M.good hx hc (v := 0) (by simp) v
  rw [pos_zero, normal_eq, hv, norm_zero, zero_div, max_eq_left (by trop)] at h
  rw [jacobianWithin_mulVec]; exact h

variable [FarApart]

theorem co_det (hx : M.s.mark x) : M.s.Co x (fun y => (M.J y).det) 1 :=
  (M.co_J hx).det.interp M.good hx (fun _ _ => (M.chart.det_unit _).le)

theorem co_inv (hx : M.s.mark x) : M.s.Co x (fun y => (M.J y)⁻¹) (M.r ^ 2) := by
  have hi := (M.co_det hx).inv one_pos (fun _ _ => (M.chart.det_unit _).ge)
  have h := hi.smul (Shape.Co.adjugate (n := 2) (M.co_J hx))
  rw [inv_one, one_mul] at h
  exact h.congr (fun _ _ => M.inv_eq _)

variable [NearlyInternal.ColKernelTheory]

/-- Local velocity from annuli inside a very short radius. -/
theorem normal_micro (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    {h} (hh : 0 < h) (hs : ‖h‖ < shortLen x) :
    ‖M.ν x ⬝ᵥ ((M.J x)⁻¹ *ᵥ M.nearVel h (M.Φ x))‖ ≤ shortLen x * de (-1.7) := by
  have hp := (M.co_J hx).transpose.mulVec (M.co_potential hx hc hh hs)
  rw [M.inv_eq, Matrix.smul_mulVec, dotProduct_smul, norm_smul, norm_inv,
    M.chart.det_unit x, inv_one, one_mul, ← M.curl_hi hh,
    ← ccurl_pull M.chart.reg.atPoint
      (NearlyInternal.regular_vHi hh M.source.reg M.source.compact).atPoint,
    ccurl_eq_axial]
  refine normal_axial _ _ (M.ν_le hx hc) (fun v hv he => (M.tangent hx hc hp he).trans ?_)
  trop [hv, (M.good.box hx).horiz_le, (M.good.box hx).short_pos, M.rates.one_le, M.rates.pose]

/-- Normal gain by splitting potential into micro (with frozen cutoff
h, below short) and medium annuli. For medium annuli the full weak
bound suffices even for the whole velocity. -/
theorem normal (hx : M.s.mark x) (hc : ¬ M.s.cap x) :
    ‖M.s.normal x 0 ((M.J x)⁻¹ *ᵥ M.G x)‖ ≤ shortLen x * de (-1.45) := by
  obtain ⟨h, hh, hs, hf, hk⟩ := M.micro hx
  let g := M.nearVel h (M.Φ x)
  let d := M.G x - g
  have hb : ‖d‖ ≤ ‖L x‖ * shortLen x * de (-1.8) := by
    unfold d
    rw [M.G_eq]
    exact M.medium hx hc hh hf hk
  have hi : ‖(M.J x)⁻¹‖ ≤ M.r ^ 2 := (M.co_inv hx).le
  have h₀ : ‖M.ν x ⬝ᵥ ((M.J x)⁻¹ *ᵥ g)‖ ≤ _ := M.normal_micro hx hc hh hs
  rw [normal_eq, show M.G x = d + g from (sub_add_cancel _ _).symm,
    Matrix.mulVec_add, dotProduct_add]
  trop [h₀, hi, hb, M.ν_le hx hc, norm_mulVec_le (M.J x)⁻¹ d,
    norm_dotProduct_le (M.ν x) ((M.J x)⁻¹ *ᵥ d), M.rates.pose, M.rates.one_le,
    (M.good.box hx).short_pos, (M.good.box hx).horiz_le]

/-! ## Vacuum gain -/

omit [FarApart] in
theorem jac_velocity (x) :
    jacobianWithin univ (NearlyInternal.cBs M.w) (M.Φ x) * M.J x =
      jacobianWithin univ M.G x + jacobianWithin univ M.tail x := by
  rw [← jacobianWithin_comp M.regular_BS.atPoint.diff M.chart.reg.atPoint.diff,
    ← jacobianWithin_add M.regular_G.atPoint.diff M.tail_regular.atPoint.diff]
  rw [show NearlyInternal.cBs M.w ∘ M.Φ = M.G + M.tail from funext fun y => (sub_add_cancel _ _).symm]

theorem vacuum_tangent (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    (v) (hv : ‖v‖ ≤ 1) (he : (M.ν x ᵥ* (M.J x)⁻¹) ⬝ᵥ v = 0) :
    ‖jacobianWithin univ (NearlyInternal.cBs M.w) (M.Φ x) *ᵥ v‖ ≤ de (-0.9) := by
  let d := (M.J x)⁻¹ *ᵥ v
  have hd : ‖d‖ ≤ M.r ^ 2 :=
    (norm_mulVec_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (M.co_inv hx).le)
  have ht : M.ν x ⬝ᵥ d = 0 := by rwa [← Matrix.dotProduct_mulVec] at he
  have eq : M.J x *ᵥ d = v := mulVec_inv _ (M.chart.isUnit x) _
  rw [← eq, Matrix.mulVec_mulVec, M.jac_velocity, Matrix.add_mulVec]

  have near := M.co_near hx
  rw [cost, ite_eq_right hc] at near
  trop [M.tangent hx hc near ht, hd, M.rates.one_le, M.rates.pose,
    (M.tail_jac (M.good.norm_le hx)).norm, norm_mulVec_le (jacobianWithin univ M.tail x) d,
    (M.good.box hx).short_pos, (M.good.box hx).horiz_le]

section
omit [FarApart]

theorem curl_velocity : ccurl univ (NearlyInternal.cBs M.w) = M.w :=
  (NearlyInternal.ccurl_cBs M.source.reg M.source.compact).trans
    (NearlyInternal.cLeray_of_cdiv_zero M.source.reg M.source.compact (funext M.push.div))

theorem div_velocity (x) : cdiv univ (NearlyInternal.cBs M.w) x = 0 :=
  congrFun (NearlyInternal.cdiv_cBs M.source.reg M.source.compact) x

end

theorem vacuum (X) (hw : ‖M.w X‖ ≤ de (-2)) :
    ‖jacobianWithin univ (NearlyInternal.cBs M.w) X‖ ≤ de (-0.9) := by
  obtain ⟨x, rfl⟩ := M.chart.bijective.2 X
  by_cases hx : M.s.mark x
  · by_cases hc : M.s.cap x
    · trop [M.jac_mark hx, (M.good.cap_len hx hc).2]
    · apply norm_via_tangent _ _ _ _ (M.vacuum_tangent hx hc)
      · show ‖cdiv univ _ _‖ ≤ _
        rw [M.div_velocity]; trop
      · rw [← ccurl_eq_axial, M.curl_velocity]
        trop [hw]
  · trop [(M.exterior hx).2]

theorem physical : PhysicalVelocity M.w where
  vel := M.vel
  grad := M.grad
  vac := M.vacuum
  ext := by
    intro y hy
    obtain ⟨x, rfl⟩ := M.chart.bijective.2 y
    have hx : ¬ M.s.mark x := fun h => hy.not_ge ((M.chart.unit x).mpr (M.good.norm_le h))
    trop [(M.exterior hx).1]

/-! ## Relative drift on labels -/

/-! Piola: take care to cancel the derivatives hitting the chart
Jacobian itself, which may be quite large in absolute terms. Here
we assume interior relation he: on marks, u reproduces the near
velocity after applying the spatial differential. -/

section Piola

omit [FarApart]

theorem jac_G (x) :
    jacobianWithin univ M.G x = jacobianWithin univ (NearlyInternal.cBs M.w)
      (M.Φ x) * M.J x - jacobianWithin univ M.tail x := by
  rw [M.jac_velocity, add_sub_cancel_right]

variable {u : AsymptoticVector3 → AsymptoticVector3}
variable (he : ∀ y, M.s.mark y → u y = (M.J y)⁻¹ *ᵥ M.G y)
include he

theorem curl_kin (hx : M.s.mark x) :
    ccurl univ (kin M.Φ u) x =
      M.ω x - axial ((M.J x)ᵀ * jacobianWithin univ M.tail x) := by
  have hf : kin M.Φ u =ᶠ[𝓝 x] (fun y => (M.J y)ᵀ *ᵥ M.G y) := by
    filter_upwards [(isOpen_cell x).mem_nhds (mem_cell_self x)] with y hy
    rw [kin, he y (M.good.mark_cell hx hy), mulVec_inv _ (M.chart.isUnit y)]
  rw [ccurl_congr hf,
    ccurl_jacobianWithin_transpose M.chart.reg.atPoint M.regular_G.atPoint,
    M.jac_G, mul_sub, axial_sub, ← mul_assoc, axial_pull, ← ccurl_eq_axial,
    M.curl_velocity, M.push.pull]

theorem div_kin (hu : Regular u) (hx : M.s.mark x) :
    dirDerivWithin univ (u x) (fun y => (M.J y).det) x + (M.J x).det * cdiv univ u x =
      -((M.J x).adjugate * jacobianWithin univ M.tail x).trace := by
  have hf : (fun y => (M.J y).det • u y) =ᶠ[𝓝 x]
      fun y => (M.J y).adjugate *ᵥ M.G y := by
    filter_upwards [(isOpen_cell x).mem_nhds (mem_cell_self x)] with y hy
    rw [he y (M.good.mark_cell hx hy), adj_of_det_ne (M.chart.isUnit y).ne_zero,
      Matrix.smul_mulVec]
  have hp := M.chart.reg.atPoint (x := x)
  have hv := M.regular_BS.atPoint (x := M.Φ x)
  rw [← RegularAt.cdiv_smul hp.cjac.det hu.atPoint, cdiv_congr hf,
    cdiv_piola hp M.regular_G.atPoint, M.jac_G, mul_sub, Matrix.trace_sub,
    ← jacobianWithin_comp hv.diff hp.diff, trace_adjugate_mul_jacobianWithin_comp hp hv,
    M.div_velocity, mul_zero, zero_sub]

end Piola

variable {u : AsymptoticVector3 → AsymptoticVector3}
variable (he : ∀ y, M.s.mark y → u y = (M.J y)⁻¹ *ᵥ M.G y)
include he

theorem co_drift (hx : M.s.mark x) :
    M.s.Co x u (M.r ^ 2 * (‖L x‖ * shortLen x * M.cost x)) :=
  ((M.co_inv hx).mulVec (M.co_near hx)).congr fun _ hv => he _ (M.good.full hx hv)

theorem drift (hu : Regular u) : Drift M.s u where
  reg := hu
  cap x hx hc := (M.co_drift he hx).mono (by
    rw [cost, ite_eq_left hc]
    trop [M.rates.one_le, M.rates.pose, (M.good.box hx).short_pos])
  safe x hx hc := (M.co_drift he hx).mono (by
    rw [cost, ite_eq_right hc]
    trop [M.rates.one_le, M.rates.pose, (M.good.box hx).short_pos])
  normal x hx hc v hv := by
    have hp := M.peer_pos hx hv
    have hm := M.good.full hx hv
    rw [← M.good.normal_rebase hx hc hv, ← hp.short, he _ hm]
    exact M.normal hm (mt hp.cap.mp hc)

theorem curl_err (hx : M.s.mark x) :
    ‖ccurl univ (kin M.Φ u) x - M.ω x‖ ≤ de (-0.94) := by
  rw [M.curl_kin he hx, sub_right_comm, sub_self, zero_sub, norm_neg]
  refine (norm_axial_le _).trans ((norm_matMul_le _ _).trans ?_)
  have hj : ‖(M.J x)ᵀ‖ ≤ M.r := (M.co_J hx).transpose.le
  trop [hj, (M.tail_jac (M.good.norm_le hx)).norm, M.rates.one_le, M.rates.pose]

theorem induced (hu : Regular u) : Induced M.s M.Φ M.ω u where
  toDrift := M.drift he hu
  curl _ hx _ := M.curl_err he hx
  div x hx hc := by
    have hx' := M.good.norm_le hx
    -- Smallness of u pays for differentiating det along u.
    have hv : ds 0.945 • u x ∈ box (M.s.clip x / M.R) := by
      rw [M.clip hx]
      show ‖_‖ ≤ _
      trop [((M.drift he hu).safe hx hc).le, (M.good.box hx).horiz_le, (M.good.box hx).short_pos,
        shortLen_le x, M.rates.one_le, M.rates.fromPose, M.rates.frame]
    have hd := ((M.chart.detJet x hx').cd hv).norm
    rw [dirDerivWithin_smul_dir, norm_smul] at hd
    have heq := M.div_kin he hu hx
    have hb : ‖((M.J x).adjugate * jacobianWithin univ M.tail x).trace‖ ≤ de (-1) := by
      refine (norm_trace_ultra _).trans ((norm_matMul_le _ _).trans ?_)
      have hj : ‖(M.J x).adjugate‖ ≤ M.r ^ 2 :=
        (Shape.Co.adjugate (n := 2) (M.co_J hx)).le
      trop [hj, (M.tail_jac hx').norm, M.rates.one_le, M.rates.pose]
    rw [← one_mul ‖cdiv univ u x‖, ← M.chart.det_unit x, ← norm_mul,
      eq_sub_of_add_eq' heq]
    trop [hb, hd]

end World
end HarmonicTransfer.Tip.Step.VelocityAux

end

/-! ## Assembly -/

namespace HarmonicTransfer.Tip.Step
open Analysis.AsymptoticField VelocityAux
open scoped Matrix Matrix.Norms.Elementwise FastCol

/-- Joint conclusions of the velocity estimates. -/
public theorem velocity [NearlyInternal.ColKernelTheory] [Scale] [Params] [FarApart]
    {s : Shape} {r R} {p y ω}
    (h : Scene s r R p y) (hw : s.Splits ω) :
    Velocity s R p y ω := by
  refine ⟨(instant h hw).physical, tame h hw, (instant h hw).induced ?_
    (regular_U h h.chart_ok (instant h hw).source)⟩
  intro x hx
  have hb : ‖y x‖ < 1 := by trop [h.tame.bound x]
  rw [U_formula h, frameCut_one h.good hx hb, one_smul]
  rfl

end HarmonicTransfer.Tip.Step

end OAI.MathematicalPhysics.NavierStokes
