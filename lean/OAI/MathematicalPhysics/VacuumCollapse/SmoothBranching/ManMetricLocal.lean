module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Locality, scaling, translations

Basic lemmas which don't require any regularity hypotheses for curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
public section

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {m n : ℕ} {r : ℕ∞ω}

namespace Coord

variable {g g' h h' : V n → Mat n n} {x : V n}

lemma IsMetricAt.congr (hg : IsMetricAt r g x) (e : g' =ᶠ[𝓝 x] g) : IsMetricAt r g' x where
  contDiffAt := hg.contDiffAt.congr_of_eventuallyEq e
  eventually_isSymm := by
    filter_upwards [e, hg.eventually_isSymm] with y he hy
    exact he.symm ▸ hy
  det_ne := by rw [e.eq_of_nhds]; exact hg.det_ne

lemma IsMetricAt.eventually_det_ne (hg : IsMetricAt r g x) :
    ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
  (continuous_id.matrix_det.continuousAt.comp hg.contDiffAt.continuousAt).eventually_ne hg.det_ne

lemma IsMetricAt.eventually (hg : IsMetricAt r g x) (hr : r ≠ ∞) :
    ∀ᶠ y in 𝓝 x, IsMetricAt r g y := by
  filter_upwards [hg.contDiffAt.eventually hr, eventually_eventually_nhds.mpr hg.eventually_isSymm,
    hg.eventually_det_ne] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma christ_congr (hg : g =ᶠ[𝓝 x] g') :
    christ g x = christ g' x := by
  unfold christ pd
  rw [hg.eq_of_nhds, hg.fderiv_eq]

lemma nabla_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    nabla g h x = nabla g' h' x := by
  unfold nabla pd
  rw [christ_congr hg, hh.fderiv_eq, hh.eq_of_nhds]

lemma riemannUp_congr (hg : g =ᶠ[𝓝 x] g') :
    riemannUp g x = riemannUp g' x := by
  have e : christ g =ᶠ[𝓝 x] christ g' :=
    hg.eventuallyEq_nhds.mono fun _ => christ_congr
  unfold riemannUp pd
  rw [e.fderiv_eq, e.eq_of_nhds]

lemma christApply_congr (hg : g =ᶠ[𝓝 x] g') :
    christApply g x = christApply g' x := by
  unfold christApply
  rw [christ_congr hg]

lemma div_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    div g h x = div g' h' x := by
  unfold div
  rw [hg.eq_of_nhds, nabla_congr hg hh]

lemma riemann_congr (hg : g =ᶠ[𝓝 x] g') :
    riemann g x = riemann g' x := by
  unfold riemann
  rw [hg.eq_of_nhds, riemannUp_congr hg]

lemma riemannApply_congr (hg : g =ᶠ[𝓝 x] g') :
    riemannApply g x = riemannApply g' x := by
  unfold riemannApply
  rw [riemann_congr hg]

lemma riemannOp_congr (hg : g =ᶠ[𝓝 x] g') :
    riemannOp g x = riemannOp g' x := by
  unfold riemannOp
  rw [riemannUp_congr hg]

lemma ricci_congr (hg : g =ᶠ[𝓝 x] g') :
    ricci g x = ricci g' x := by
  unfold ricci
  rw [riemannUp_congr hg]

lemma scalar_congr (hg : g =ᶠ[𝓝 x] g') :
    scalar g x = scalar g' x := by
  unfold scalar
  rw [hg.eq_of_nhds, ricci_congr hg]

lemma einstein_congr (hg : g =ᶠ[𝓝 x] g') :
    einstein g x = einstein g' x := by
  unfold einstein
  rw [ricci_congr hg, scalar_congr hg, hg.eq_of_nhds]

/-! ### Translations -/

lemma IsMetricAt.comp_add_right {a : V n} (hg : IsMetricAt r g (x + a)) :
    IsMetricAt r (fun y => g (y + a)) x := by
  have h : ContDiffAt ℝ r (fun y => y + a) x := contDiffAt_id.add contDiffAt_const
  exact ⟨hg.contDiffAt.comp x h, h.continuousAt.eventually hg.eventually_isSymm, hg.det_ne⟩

section
variable (g h)

lemma christ_comp_add_right (a x : V n) :
    christ (fun y => g (y + a)) x = christ g (x + a) := by
  unfold christ pd
  rw [fderiv_comp_add_right]

lemma christApply_comp_add_right (a x : V n) :
    christApply (fun y => g (y + a)) x = christApply g (x + a) := by
  unfold christApply
  rw [christ_comp_add_right]

lemma nabla_comp_add_right (a x : V n) :
    nabla (fun y => g (y + a)) (fun y => h (y + a)) x = nabla g h (x + a) := by
  unfold nabla pd
  rw [christ_comp_add_right, fderiv_comp_add_right]

lemma div_comp_add_right (a x : V n) :
    div (fun y => g (y + a)) (fun y => h (y + a)) x = div g h (x + a) := by
  unfold div
  rw [nabla_comp_add_right]

lemma riemannUp_comp_add_right (a x : V n) :
    riemannUp (fun y => g (y + a)) x = riemannUp g (x + a) := by
  unfold riemannUp pd
  rw [show christ (fun y => g (y + a)) = (fun y => christ g (y + a)) from
    funext (christ_comp_add_right g a), fderiv_comp_add_right]

lemma riemann_comp_add_right (a x : V n) :
    riemann (fun y => g (y + a)) x = riemann g (x + a) := by
  unfold riemann
  rw [riemannUp_comp_add_right]

lemma riemannApply_comp_add_right (a x : V n) :
    riemannApply (fun y => g (y + a)) x = riemannApply g (x + a) := by
  unfold riemannApply
  rw [riemann_comp_add_right]

lemma riemannOp_comp_add_right (a x : V n) :
    riemannOp (fun y => g (y + a)) x = riemannOp g (x + a) := by
  unfold riemannOp
  rw [riemannUp_comp_add_right]

lemma ricci_comp_add_right (a x : V n) :
    ricci (fun y => g (y + a)) x = ricci g (x + a) := by
  unfold ricci
  rw [riemannUp_comp_add_right]

lemma scalar_comp_add_right (a x : V n) :
    scalar (fun y => g (y + a)) x = scalar g (x + a) := by
  unfold scalar
  rw [ricci_comp_add_right]

lemma einstein_comp_add_right (a x : V n) :
    einstein (fun y => g (y + a)) x = einstein g (x + a) := by
  unfold einstein
  rw [ricci_comp_add_right, scalar_comp_add_right]

end

/-! ### Constant rescalings -/

lemma inv_smul (c : ℝ) (A : Mat n n) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  by_cases h : IsUnit A.det
  · let := invertibleOfNonzero hc
    rw [Matrix.inv_smul _ _ h, invOf_eq_inv]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h, smul_zero]
    apply Matrix.nonsing_inv_apply_not_isUnit
    rw [Matrix.det_smul]
    exact fun h' => h (isUnit_of_mul_isUnit_right h')

variable {c : ℝ}

lemma IsMetricAt.smul (hg : IsMetricAt r g x) (hc : c ≠ 0) :
    IsMetricAt r (c • g) x where
  contDiffAt := hg.contDiffAt.const_smul c
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul c
  det_ne := by
    rw [Pi.smul_apply, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hg.det_ne

lemma christ_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    christ (c • g) = christ g := by
  funext x i j k
  simp only [christ, Pi.smul_apply, inv_smul, Matrix.smul_apply, smul_eq_mul,
    pd, fderiv_const_smul_field, smul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [← mul_add, ← mul_sub, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

lemma christApply_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    christApply (c • g) = christApply g := by
  unfold christApply
  rw [christ_smul hc]

lemma riemannUp_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    riemannUp (c • g) = riemannUp g := by
  unfold riemannUp
  rw [christ_smul hc]

lemma riemann_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    riemann (c • g) = c • riemann g := by
  funext x i j k l
  simp only [riemann, riemannUp_smul hc, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma riemannOp_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    riemannOp (c • g) = riemannOp g := by
  unfold riemannOp
  rw [riemannUp_smul hc]

lemma riemannApply_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    riemannApply (c • g) = c • riemannApply g := by
  funext x a b d e
  simp only [riemannApply, riemann_smul hc, eval4, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma ricci_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    ricci (c • g) = ricci g := by
  unfold ricci
  rw [riemannUp_smul hc]

lemma scalar_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    scalar (c • g) = c⁻¹ • scalar g := by
  funext x
  simp only [scalar, ricci_smul hc, Pi.smul_apply, inv_smul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma einstein_smul (hc : c ≠ 0) (g : V n → Mat n n) :
    einstein (c • g) = einstein g := by
  funext x
  rw [einstein, ricci_smul hc, scalar_smul hc, Pi.smul_apply, smul_eq_mul,
    mul_left_comm, Pi.smul_apply, mul_smul, smul_comm, inv_smul_smul₀ hc]
  rfl

/-! ### Constant metrics -/

lemma christ_const (A : Mat n n) : christ (fun _ => A) = 0 := by
  funext x i j k
  simp [christ, pd]

lemma christApply_const (A : Mat n n) : christApply (fun _ => A) = 0 := by
  funext x a b i
  simp [christApply, christ_const]

lemma riemannUp_const (A : Mat n n) : riemannUp (fun _ => A) = 0 := by
  funext x i j k l
  simp [riemannUp, christ_const, pd]

lemma riemann_const (A : Mat n n) : riemann (fun _ => A) = 0 := by
  funext x i j k l
  simp [riemann, riemannUp_const]

lemma ricci_const (A : Mat n n) : ricci (fun _ => A) = 0 := by
  funext x
  ext
  simp [ricci, riemannUp_const]

lemma scalar_const (A : Mat n n) : scalar (fun _ => A) = 0 := by
  funext x
  simp [scalar, ricci_const]

end Coord

namespace Mfd

variable (M : Mfd n) {x : M} {g g' h h' : M → Mat n n}

lemma inChart_congr (hg : g =ᶠ[𝓝 x] g') {e : OpenPartialHomeomorph M (V n)}
    (hx : x ∈ e.source) :
    M.inChart g e =ᶠ[𝓝 (e x)] M.inChart g' e := by
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv hx] using e.symm.continuousAt (e.map_source hx)
  filter_upwards [he.eventually hg] with y hy
  unfold inChart pullback
  rw [hy]

variable {M}

lemma TensorAt.congr (hg : M.TensorAt r g x) (e : g' =ᶠ[𝓝 x] g) :
    M.TensorAt r g' x :=
  fun p hp => (hg p hp).congr_of_eventuallyEq (M.inChart_congr e hp)

lemma IsMetricAt.congr (hg : M.IsMetricAt r g x) (e : g' =ᶠ[𝓝 x] g) :
    M.IsMetricAt r g' x where
  tensorAt := hg.tensorAt.congr e
  eventually_isSymm := by
    filter_upwards [e, hg.eventually_isSymm] with y he hy
    exact he.symm ▸ hy
  det_ne := by rw [e.eq_of_nhds]; exact hg.det_ne

variable (M)

lemma nabla_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    M.nabla g h x = M.nabla g' h' x :=
  Coord.nabla_congr (M.inChart_congr hg (M.mem x)) (M.inChart_congr hh (M.mem x))

lemma div_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    M.div g h x = M.div g' h' x :=
  Coord.div_congr (M.inChart_congr hg (M.mem x)) (M.inChart_congr hh (M.mem x))

lemma riemann_congr (hg : g =ᶠ[𝓝 x] g') :
    M.riemann g x = M.riemann g' x :=
  Coord.riemann_congr (M.inChart_congr hg (M.mem x))

lemma riemannApply_congr (hg : g =ᶠ[𝓝 x] g') :
    M.riemannApply g x = M.riemannApply g' x :=
  Coord.riemannApply_congr (M.inChart_congr hg (M.mem x))

lemma riemannOp_congr (hg : g =ᶠ[𝓝 x] g') :
    M.riemannOp g x = M.riemannOp g' x :=
  Coord.riemannOp_congr (M.inChart_congr hg (M.mem x))

lemma ricci_congr (hg : g =ᶠ[𝓝 x] g') :
    M.ricci g x = M.ricci g' x :=
  Coord.ricci_congr (M.inChart_congr hg (M.mem x))

lemma scalar_congr (hg : g =ᶠ[𝓝 x] g') :
    M.scalar g x = M.scalar g' x :=
  Coord.scalar_congr (M.inChart_congr hg (M.mem x))

lemma einstein_congr (hg : g =ᶠ[𝓝 x] g') :
    M.einstein g x = M.einstein g' x :=
  Coord.einstein_congr (M.inChart_congr hg (M.mem x))

lemma inChart_smul (c : ℝ) (g : M → Mat n n) (e : OpenPartialHomeomorph M (V n)) :
    M.inChart (c • g) e = c • M.inChart g e := by
  funext y
  simp only [inChart, pullback, Pi.smul_apply, pull, Matrix.mul_smul, Matrix.smul_mul]

variable {c : ℝ}

lemma riemann_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.riemann (c • g) = c • M.riemann g := by
  funext x
  rw [riemann, inChart_smul, Coord.riemann_smul hc]
  rfl

lemma riemannApply_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.riemannApply (c • g) = c • M.riemannApply g := by
  funext x
  change Coord.riemannApply (M.inChart (c • g) (M.chart x)) (M.chart x x) = _
  rw [inChart_smul, Coord.riemannApply_smul hc]
  rfl

lemma riemannOp_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.riemannOp (c • g) = M.riemannOp g := by
  funext x
  unfold riemannOp
  rw [inChart_smul, Coord.riemannOp_smul hc]

lemma ricci_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.ricci (c • g) = M.ricci g := by
  funext x
  rw [ricci, inChart_smul, Coord.ricci_smul hc]
  rfl

lemma scalar_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.scalar (c • g) = c⁻¹ • M.scalar g := by
  funext x
  rw [scalar, inChart_smul, Coord.scalar_smul hc]
  rfl

lemma einstein_smul (hc : c ≠ 0) (g : M → Mat n n) :
    M.einstein (c • g) = M.einstein g := by
  funext x
  rw [einstein, inChart_smul, Coord.einstein_smul hc]
  rfl

variable {M}

lemma TensorAt.const_smul (hg : M.TensorAt r g x) (c : ℝ) :
    M.TensorAt r (c • g) x := by
  intro p hp
  rw [inChart_smul]
  exact (hg p hp).const_smul c

lemma IsMetricAt.smul (hg : M.IsMetricAt r g x) (hc : c ≠ 0) :
    M.IsMetricAt r (c • g) x where
  tensorAt := hg.tensorAt.const_smul c
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul c
  det_ne := by
    rw [Pi.smul_apply, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hg.det_ne

end Mfd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
