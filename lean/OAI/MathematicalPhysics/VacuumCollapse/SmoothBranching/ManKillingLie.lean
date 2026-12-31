module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VariesAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Infinitesimal geometry

Differentiate naturality and conformal change of curvature.

* Ricci linearized along a Lie derivative gives a Lie derivative.
* The connection is preserved by an infinitesimal homothety.
* For applications on Ricci-flat regions, use the stronger Killing witnesses
  to exclude conformal Killing fields.

This also completes `KillingAPI` and `CK_API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
section
open SmoothBranching.Extensions
open Coord _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section
variable {n : ℕ} {G : ℝ → V n → Mat n n} {g h : V n → Mat n n} {x : V n}

public lemma VariesAt.coord_jet2 (hV : VariesAt 3 G x g h) :
    VariesAt 1 (fun t => jet2 (G t)) x (jet2 g) (jet2 h) := by
  unfold jet2
  apply prodMk
  · apply prodMk (hV.of_le (by decide))
    apply pi
    exact fun i => hV.pd i (by decide) (by decide)
  · apply pi
    intro i
    apply pi
    exact fun j => (hV.pd (m := 2) j le_rfl (by decide)).pd i le_rfl le_rfl

public lemma hasDerivAt_ricci_of_metric
    (hd : HasDerivAt (fun t => jet2 (G t) x) (jet2 h x) 0)
    (hs : ∀ᶠ t in 𝓝 0, IsMetricAt 2 (G t) x) :
    HasDerivAt (fun t => ricci (G t) x) (dRicExpr (jet2 (G 0) x) (jet2 h x)) 0 :=
  (hasDerivAt_ricciExpr hd hs.self_of_nhds.det_ne).congr_of_eventuallyEq
    (hs.mono fun _ ht => ht.ricci_eq_expr)

lemma hasDerivAt_christExpr {v : ℝ → G2 n} {w : G2 n}
    (hv : HasDerivAt v w 0) (hn : (v 0).1.1.det ≠ 0) :
    HasDerivAt (fun t => christExpr (v t)) (dChristExpr (v 0) w) 0 := by
  have hi : HasDerivAt (fun t => (v t).1.1⁻¹) (dInv (v 0) w) 0 := by
    rw [dInv, ← fderiv_matrix_inv hn]
    exact (differentiableAt_matrix_inv hn).hasFDerivAt.comp_hasDerivAt 0 hv.fst.fst
  exact (christL.hasFDerivAt.comp_hasDerivAt 0 hi).clm_apply hv.fst.snd

end

namespace Coord.Killing

variable {x : V 4} {g : V 4 → Mat 4 4} {X : V 4 → V 4}

/-- Infinitesimal change of coordinates, realized by the literal shifts. -/
def shift (X : V 4 → V 4) (t : ℝ) : V 4 → V 4 :=
  id + t • X

lemma deriv_shift (X : V 4 → V 4) (x : V 4) :
    HasDerivAt (fun t => shift X t x) (X x) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (X x)).const_add x

@[simp] lemma shift_zero (X : V 4 → V 4) : shift X 0 = id := by simp [shift]

lemma jac_shift (h : DifferentiableAt ℝ X x) (t : ℝ) :
    jacmat (shift X t) x = 1 + t • jacmat X x := by
  rw [← jacmat_id (z := x)]
  ext i j
  change pd j (shift X t) x i = pd j id x i + _
  rw [shift, pd_add differentiableAt_id (h.const_smul _), pd_const_smul]
  rfl

lemma deriv_jac_shift (h : DifferentiableAt ℝ X x) :
    HasDerivAt (fun t => jacmat (shift X t) x) (jacmat X x) 0 := by
  simp only [jac_shift h]
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (jacmat X x)).const_add 1

lemma deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (X : V 4 → V 4) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (shift X t x)) (fderiv ℝ f x (X x)) 0 :=
  (show HasFDerivAt f (fderiv ℝ f x) (shift X 0 x) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 (deriv_shift X x)

lemma deriv_pullback (hg : DifferentiableAt ℝ g x) (hX : DifferentiableAt ℝ X x) :
    HasDerivAt (fun t => pullback (shift X t) g x) (lieDeriv X g x) 0 := by
  have u := deriv_jac_shift hX
  have v := deriv_comp X hg
  have d := u.differentiableAt
  have hd : DifferentiableAt ℝ (fun t => pull (g (shift X t x)) (jacmat (shift X t) x)) 0 :=
    (d.matrix_transpose.matrix_mul v.differentiableAt).matrix_mul d
  have e := hd.hasFDerivAt.hasDerivAt
  rw [fderiv_pull v.differentiableAt d, fderiv_apply_one_eq_deriv,
    fderiv_apply_one_eq_deriv, u.deriv, v.deriv,
    shift_zero, id_eq, jacmat_id, Matrix.transpose_one, one_mul, mul_one, one_mul,
    add_assoc, add_left_comm] at e
  exact e

lemma pull_varies (hg : ContDiffAt ℝ 3 g x) (hX : ContDiffAt ℝ 4 X x) :
    VariesAt 3 (fun t => pullback (shift X t) g) x g (lieDeriv X g) where
  smooth := by
    have hs : ContDiffAt ℝ 3 (fun z : ℝ × V 4 => shift X z.1 z.2) (0,x) :=
      contDiffAt_snd.add (contDiffAt_fst.smul ((hX.of_le (by decide)).comp _ contDiffAt_snd))
    have gv : ContDiffAt ℝ 3 g (shift X 0 x) := by simpa using hg
    have hj : ContDiffAt ℝ 3 (fun z : ℝ × V 4 => jacmat (shift X z.1) z.2) (0,x) := by
      have hu : ContDiffAt ℝ 3 (fun z : ℝ × V 4 => 1 + z.1 • jacmat X z.2) (0,x) :=
        contDiffAt_const.add (contDiffAt_fst.smul (by
          exact (hX.jacmat (r := 3) le_rfl).comp (f := Prod.snd) ((0:ℝ),x) contDiffAt_snd))
      apply hu.congr_of_eventuallyEq
      filter_upwards [(continuous_snd.tendsto (0,x)).eventually
        (hX.eventually (by decide))] with z hz
      exact jac_shift (hz.differentiableAt (by decide)) _
    exact (hj.matrix_transpose.matrix_mul (gv.comp
      (f := fun z : ℝ × V 4 => shift X z.1 z.2) (0,x) hs)).matrix_mul hj
  base := by rw [shift_zero, pullback_id]
  variation := by
    filter_upwards [hg.eventually (by decide), hX.eventually (by decide)] with y u v
    exact deriv_pullback (u.differentiableAt (by decide)) (v.differentiableAt (by decide))

lemma cd_shift (hX : ContDiffAt ℝ 4 X x) (t : ℝ) : ContDiffAt ℝ 3 (shift X t) x :=
  contDiffAt_id.add ((hX.of_le (by decide)).const_smul t)

lemma shift_ev (hg : IsMetricAt 3 g x) (hX : DifferentiableAt ℝ X x) :
    ∀ᶠ t in 𝓝 0, IsMetricAt 2 g (shift X t x) ∧ (jacmat (shift X t) x).det ≠ 0 := by
  have hv : Tendsto (fun t => shift X t x) (𝓝 0) (𝓝 x) := by
    simpa using (deriv_shift X x).continuousAt.tendsto
  apply Eventually.and
  · exact hv.eventually ((hg.of_le (s := 2) (by decide)).eventually (by decide))
  · have hd : ContinuousAt (fun t => (jacmat (shift X t) x).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp (deriv_jac_shift hX).continuousAt
    exact hd.eventually_ne (by simp [jacmat_id])

public lemma symm_lie [CurvatureAPI] (hg : IsMetricAt 1 g x) (hX : DifferentiableAt ℝ X x) :
    (lieDeriv X g x).IsSymm := by
  rw [lieDeriv_eq_symgrad hg hX]
  ext i j
  simp only [Matrix.transpose_apply, symgrad, Matrix.of_apply, add_comm, hg.christ_symm]

/-- Lie curvature by naturality. -/
public theorem infinitesimalRicci [CurvatureAPI]
    (hg : IsMetricAt 3 g x) (hX : ContDiffAt ℝ 4 X x) :
    HasDerivAt (fun t : ℝ => ricci (g + t • lieDeriv X g) x) (lieDeriv X (ricci g) x) 0 := by
  have hs : ∀ᶠ y in 𝓝 x, (lieDeriv X g y).IsSymm := by
    filter_upwards [hg.eventually (by decide), hX.eventually (by decide)] with y hy hyX
    exact symm_lie (hy.of_le (by decide)) (hyX.differentiableAt (by decide))
  have dx := hX.differentiableAt (by decide)
  have hv := pull_varies hg.contDiffAt hX
  have dr := (hg.ricci_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero
  have ev := shift_ev hg dx
  have h1 := hasDerivAt_ricci_of_metric hv.coord_jet2.deriv
    (ev.mono fun t ht => ht.1.pullback (cd_shift hX t) ht.2)
  rw [shift_zero, pullback_id] at h1
  have e := h1.unique ((deriv_pullback dr dx).congr_of_eventuallyEq
    (ev.mono fun t ht => ht.1.ricci_pullback (cd_shift hX t) ht.2))
  rw [← e]
  exact (hg.of_le (by decide)).hasDerivAt_add_ricci (hv.velocity (m := 2) le_rfl) hs

/-! Connection invariance. -/

lemma d_christ_smul (v : G2 4) (h : v.1.1.det ≠ 0) (k : ℝ) : dChristExpr v (k • v) = 0 := by
  have e : dInv v (k • v) = -(k • v.1.1⁻¹) := by
    simp only [dInv, Prod.smul_fst, mul_smul_comm, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr h), smul_mul_assoc, one_mul]
  simp [dChristExpr, e]

lemma christ_deriv (hg : IsMetricAt 3 g x) (hX : ContDiffAt ℝ 4 X x) {k : ℝ}
    (hk : lieDeriv X g =ᶠ[𝓝 x] k • g) :
    HasDerivAt (fun t => christ (pullback (shift X t) g) x) 0 0 := by
  have hv := pull_varies hg.contDiffAt hX
  have hv' : VariesAt 3 (fun t => pullback (shift X t) g) x g (k • g) :=
    { hv with
      variation := (hv.variation.and hk).mono fun y hy => hy.2 ▸ hy.1 }
  have hd := hasDerivAt_christExpr hv'.coord_jet2.deriv (by
    rw [shift_zero, pullback_id]; exact hg.det_ne)
  rw [shift_zero, pullback_id, jet2_smul, d_christ_smul (jet2 g x) hg.det_ne] at hd
  simpa only [christ_eq_expr] using hd

lemma pd_jac_shift (hX : ContDiffAt ℝ 4 X x) (t : ℝ) (j : Fin 4) :
    pd j (jacmat (shift X t)) x = t • pd j (jacmat X) x := by
  have e : jacmat (shift X t) =ᶠ[𝓝 x] fun y => 1 + (t • jacmat X) y :=
    (hX.eventually (by decide)).mono fun y hy => jac_shift (hy.differentiableAt (by decide)) _
  rw [e.pd_eq, pd_const_add, pd_const_smul]

lemma t3_proj {f : ℝ → T3 4} {d : T3 4} (h : HasDerivAt f d 0) (a j k : Fin 4) :
    HasDerivAt (fun t => f t a j k) (d a j k) 0 := by
  let L : T3 4 →ₗ[ℝ] ℝ := ⟨⟨fun v => v a j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

/-- An infinitesimal homothety preserves the connection. -/
public theorem infinitesimal_christ (hg : IsMetricAt 3 g x) (hX : ContDiffAt ℝ 4 X x)
    {c : ℝ} (hk : lieDeriv X g =ᶠ[𝓝 x] c • g) (a j k : Fin 4) :
    ∑ i, jacmat X x a i * christ g x i j k =
      (fderiv ℝ (christ g) x (X x) a j k +
        ∑ i, christ g x a i k * jacmat X x i j) +
        (∑ i, christ g x a j i * jacmat X x i k) +
        pd j (jacmat X) x a k := by
  have dx := hX.differentiableAt (by decide)
  have d := (hg.christ_contDiffAt (s := 1) (by decide)).differentiableAt one_ne_zero
  have J (i l : Fin 4) :
      HasDerivAt (fun t => jacmat (shift X t) x i l) (jacmat X x i l) 0 := by
    simp only [jac_shift dx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (jacmat X x i l)).const_add
      ((1 : Mat 4 4) i l)
  have D : HasDerivAt (fun t => pd j (jacmat (shift X t)) x a k) (pd j (jacmat X) x a k) 0 := by
    simp only [pd_jac_shift hX, Matrix.smul_apply, smul_eq_mul]
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (pd j (jacmat X) x a k)
  have L := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (J a i).mul (t3_proj (christ_deriv hg hX hk) i j k)
  have R := (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      ((t3_proj (deriv_comp X d) a b i).mul (J b j)).mul (J i k)).add D
  have e := L.unique (R.congr_of_eventuallyEq
    ((shift_ev hg dx).mono fun t ht => (ht.1.of_le (by decide)).christ_pullback
      ((cd_shift hX t).of_le (by decide)) ht.2 j k a))
  simpa [pullback_id, jacmat_id, Matrix.one_apply, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul] using e

public theorem makeKillingAPI [CurvatureAPI] : KillingAPI where
  lieDeriv_eq_symgrad := lieDeriv_eq_symgrad
  symgrad_eq_lieDeriv := symgrad_eq_lieDeriv
  propagate := propagate
  boot := boot
  transfer := transfer
  inset_ball := inset_ball
  vector_iff := vector_iff
  infinitesimalRicci hg := infinitesimalRicci (hg.of_le (by decide))

end Coord.Killing

namespace Coord.CK

variable {x : V 4} {g h : V 4 → Mat 4 4} {u : V 4 → ℝ}

/-! Conformal variation. Take the polynomial path $(1+t u/2)^2 g$.
By conformal change of Schouten, differentiating gives a Hessian.
On the curvature side we may throughout use the unperturbed metric in
taking the pure-trace term. -/

def project (g : Mat 4 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun P := P - ((∑ i, ∑ j, g⁻¹ i j * P i j) / 6) • g
    map_add' := by
      intro P Q
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div, add_smul]
      abel
    map_smul' := by
      intro c P
      simp only [Matrix.smul_apply, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply,
        smul_sub]
      simp only [smul_eq_mul, mul_div_assoc, smul_smul]
  }

lemma project_smul {c : ℝ} (hc : c ≠ 0) (g P : Mat 4 4) :
    project (c • g) P = project g P := by
  change P - ((∑ i, ∑ j, (c • g)⁻¹ i j * P i j) / 6) • (c • g) = _
  rw [Coord.inv_smul, smul_smul, mul_comm _ c]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc,
    mul_inv_cancel_left₀ hc]
  rfl

def v (u : V 4 → ℝ) (t : ℝ) (x : V 4) : ℝ := 1 + (t / 2) * u x

def path (u : V 4 → ℝ) (g : V 4 → Mat 4 4) (t : ℝ) (x : V 4) : Mat 4 4 :=
  (v u t x ^ 2) • g x

lemma v_deriv (u : V 4 → ℝ) (x : V 4) :
    HasDerivAt (fun t => v u t x) (1/2 * u x) 0 :=
  (((hasDerivAt_id' (0:ℝ)).div_const 2).mul_const (u x)).const_add _

lemma v_cd (hu : ContDiffAt ℝ 2 u x) (t : ℝ) : ContDiffAt ℝ 2 (v u t) x :=
  contDiffAt_const.add (contDiffAt_const.mul hu)

@[simp] lemma v_zero : v u 0 x = 1 := by simp [v]

@[simp] lemma path_zero : path u g 0 = g := by funext; simp [path]

lemma path_good (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x) :
    ∀ᶠ t in 𝓝 0, v u t x ≠ 0 ∧ IsMetricAt 2 (path u g t) x := by
  filter_upwards [(v_deriv u x).continuousAt.eventually_ne (y := 0) (by simp)] with t ht
  exact ⟨ht, ((v_cd hu t).pow 2).smul hg.contDiffAt,
    hg.eventually_isSymm.mono (fun y hy => hy.smul _),
    (hg.smul (pow_ne_zero 2 ht)).det_ne⟩

lemma jet_path (hg : ContDiffAt ℝ 2 g x) (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (fun t => jet2 (path u g t) x) (jet2 (fun y => u y • g y) x) 0 := by
  let h := fun y => u y • g y
  let k := fun y => (u y / 2)^2 • g y
  have e (t : ℝ) : path u g t = (g + t • h) + t^2 • k := by
    ext y i j
    simp [path, v, h, k]
    ring
  have a (t : ℝ) : ContDiffAt ℝ 2 (t • h) x := (hu.smul hg).const_smul t
  have b (t : ℝ) : ContDiffAt ℝ 2 (t • k) x := (((hu.div_const _).pow 2).smul hg).const_smul t
  have f (t : ℝ) : jet2 (path u g t) x = (jet2 g x + t • jet2 h x) + t^2 • jet2 k x := by
    have cd : ContDiffAt ℝ 2 (g + t • h) x := hg.add (a t)
    rw [e, jet2_add cd (b _), jet2_add hg (a t), jet2_smul, jet2_smul]
  simp only [f]
  have d := hasDerivAt_id' (0:ℝ)
  simpa using! ((d.smul_const (jet2 h x)).const_add (jet2 g x)).add
    ((d.pow 2).smul_const (jet2 k x))

lemma pd_v (i : Fin 4) (t : ℝ) : pd i (v u t) = (t / 2) • pd i u :=
  funext fun _ => (pd_const_add (f := (t/2) • u) 1).trans (pd_const_smul _)

lemma Hess_v (t : ℝ) : hessian g (v u t) x = (t/2) • hessian g u x := by
  ext i j
  simp only [hessian, Matrix.of_apply, pd_v, pd_const_smul, Pi.smul_apply,
    mul_smul_comm, ← Finset.smul_sum, Matrix.smul_apply, smul_sub]

lemma grad_v (t : ℝ) : gradUp g (v u t) x = (t/2) • gradUp g u x := by
  simp only [gradUp, pd_v, ← Matrix.mulVec_smul]
  rfl

def rhs (u : V 4 → ℝ) (g : V 4 → Mat 4 4) (t : ℝ) (x : V 4) : Mat 4 4 :=
  v u t x • hessian (path u g t) u x -
    (t/4 * ∑ i, pd i u x * gradUp (path u g t) u x i) • path u g t x

lemma equation [ConformalAPI] (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x) :
    (fun t => (v u t x)^2 • project (g x) (ricci g x - ricci (path u g t) x))
      =ᶠ[𝓝 0] fun t => t • rhs u g t x := by
  filter_upwards [path_good hg hu] with t ht
  have s := ht.2.conformal_schouten hg (v_cd hu t) ht.1 (Eventually.of_forall (fun _ => rfl))
  have sc (h : V 4 → Mat 4 4) :
      schouten h x = (1/2:ℝ) • project (h x) (ricci h x) := rfl
  have p : project (path u g t x) (ricci (path u g t) x) =
      project (g x) (ricci (path u g t) x) := project_smul (pow_ne_zero 2 ht.1) _ _
  rw [sc, sc, p, ← smul_sub, ← map_sub, smul_smul,
    show 2 * (v u t x)^2 * (1/2) = (v u t x)^2 by ring, Hess_v, grad_v] at s
  rw [s, rhs, smul_sub]
  simp only [pd_v, Pi.smul_apply, smul_smul, smul_mul_assoc, mul_smul_comm,
    ← Finset.smul_sum]
  simp only [smul_eq_mul]
  congr 2 <;> ring

lemma rhs_diff (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fun t => rhs u g t x) 0 := by
  have hd : (path u g 0 x).det ≠ 0 := by simpa using hg.det_ne
  have j := jet_path hg.contDiffAt hu
  have p : DifferentiableAt ℝ (fun t => path u g t x) 0 := j.differentiableAt.fst.fst
  have v : DifferentiableAt ℝ (fun t => gradUp (path u g t) u x) 0 :=
    (p.matrix_inv hd).matrix_mulVec (differentiableAt_const _)
  have c : DifferentiableAt ℝ (fun t => christ (path u g t) x) 0 := by
    simp only [christ_eq_expr]
    exact (hasDerivAt_christExpr j hd).differentiableAt
  simp only [differentiableAt_pi] at v c
  have H : DifferentiableAt ℝ (fun t => hessian (path u g t) u x) 0 := by
    refine differentiableAt_matrix.mpr fun i k => (differentiableAt_const _).sub ?_
    exact DifferentiableAt.fun_sum fun a _ => (c a i k).mul (differentiableAt_const _)
  exact ((v_deriv u x).differentiableAt.smul H).sub
    (((differentiableAt_id.div_const 4).mul
      (DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (v i))).smul p)

public theorem conformal_ricci [ConformalAPI] {P : Mat 4 4}
    (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x)
    (h : HasDerivAt (fun t : ℝ => ricci (g + t • (fun z => u z • g z)) x) P 0) :
    -hessian g u x = P - ((∑ i, ∑ j, (g x)⁻¹ i j * P i j) / 6) • g x := by
  have cd : ContDiffAt ℝ 2 (fun z => u z • g z) x := hu.smul hg.contDiffAt
  have hp := h.unique (hg.hasDerivAt_add_ricci cd
    (hg.eventually_isSymm.mono fun _ hy => hy.smul _))
  have d := hasDerivAt_ricci_of_metric (jet_path hg.contDiffAt hu)
    ((path_good hg hu).mono fun _ ht => ht.2)
  rw [path_zero, ← hp] at d
  have L := ((v_deriv u x).pow 2).smul ((project (g x)).hasFDerivAt.comp_hasDerivAt 0
    (d.const_sub (ricci g x)))
  have R := (hasDerivAt_id' (0:ℝ)).smul (rhs_diff hg hu).hasDerivAt
  have e : -project (g x) P = hessian g u x := by
    simpa [Function.comp_def, rhs] using L.unique (R.congr_of_eventuallyEq (equation hg hu))
  rw [← e, neg_neg]
  rfl

variable {X : V 4 → V 4} {U : Set (V 4)}

/-- On a Ricci-flat region, every infinitesimal conformal factor has zero Hessian. -/
public theorem hess_zero [CurvatureAPI] [ConformalAPI]
    (hg : IsMetricAt 3 g x) (hv : ricci g =ᶠ[𝓝 x] 0)
    (hu : ContDiffAt ℝ 2 u x) (hX : ContDiffAt ℝ 4 X x)
    (he : lieDeriv X g =ᶠ[𝓝 x] fun z => u z • g z) :
    hessian g u x = 0 := by
  have h := Killing.infinitesimalRicci hg hX
  have z : lieDeriv X (ricci g) x = 0 := by
    rw [Killing.lieDeriv_congr EventuallyEq.rfl hv]
    simp [lieDeriv]
  rw [z] at h
  have e (t : ℝ) : ricci (g + t • fun z => u z • g z) x = ricci (g + t • lieDeriv X g) x := by
    apply ricci_congr
    filter_upwards [he] with y hy
    simp only [Pi.add_apply, Pi.smul_apply, hy]
  simpa using conformal_ricci (hg.of_le (by decide)) hu
    (h.congr_of_eventuallyEq (Eventually.of_forall e))

public theorem symgrad_hessian (g : V 4 → Mat 4 4) (hu : ContDiffAt ℝ 2 u x) :
    symgrad g (fun z i => pd i u z) x = (2:ℝ) • hessian g u x := by
  have d : ContDiffAt ℝ 1 (fun z i => pd i u z) x :=
    contDiffAt_pi.mpr fun i => hu.pd i le_rfl
  ext i j
  simp only [symgrad, hessian, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← pd_apply (d.differentiableAt one_ne_zero), pd_comm hu]
  ring

lemma constant
    (w : NoKilling g U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : ∀ x ∈ U, ContDiffAt ℝ 3 u x)
    (h : Set.EqOn (hessian g u) 0 U) : ∃ c, Set.EqOn u (fun _ => c) U := by
  have z : Set.EqOn (fun x i => pd i u x) 0 U := by
    apply noKilling_iff.mp w _ (fun x hx => contDiffAt_pi.mpr fun i => (hu x hx).pd i le_rfl)
    intro x hx
    rw [symgrad_hessian _ ((hu x hx).of_le (by decide)), h hx, Pi.zero_apply, smul_zero]
  have d : Set.EqOn (fderiv ℝ u) 0 U := by
    intro x hx
    have e (i) : pd i u x = 0 := congrFun (z hx) i
    exact ContinuousLinearMap.ext fun v => by simp [fderiv_apply_eq_sum_pd, e]
  rcases U.eq_empty_or_nonempty with rfl|⟨x, hx⟩
  · exact ⟨0, by simp⟩
  exact ⟨u x, fun y hy => ho.is_const_of_fderiv_eq_zero hc
    (fun z hz => ((hu z hz).differentiableAt (by decide)).differentiableWithinAt) d hy hx⟩

public lemma cd_lie {n : ℕ∞ω}
    (hg : ContDiffAt ℝ (n + 1) g x) (hX : ContDiffAt ℝ (n + 1) X x) :
    ContDiffAt ℝ n (lieDeriv X g) x :=
  have j := hX.jacmat le_rfl
  have d : ContDiffAt ℝ n g x := hg.of_le le_self_add
  ((hg.fderiv_right le_rfl).clm_apply (hX.of_le le_self_add)).add
    ((j.matrix_transpose.matrix_mul d).add (d.matrix_mul j))

theorem vanish [CurvatureAPI] [ConformalAPI]
    (w : NoHomothety g U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : ∀ x ∈ U, IsMetricAt 4 g x) (hv : Set.EqOn (ricci g) 0 U)
    (hX : ∀ x ∈ U, ContDiffAt ℝ 4 X x)
    (h : ∀ x ∈ U, ∃ c : ℝ, lieDeriv X g x = c • g x) :
    Set.EqOn X 0 U := by
  let f := fun x => ((g x)⁻¹ * lieDeriv X g x) 0 0
  have hf : ∀ x ∈ U, ContDiffAt ℝ 3 f x := by
    intro x hx
    have d := (hg x hx).contDiffAt
    exact contDiffAt_matrix.mp
      (((d.of_le (by decide)).matrix_inv (hg x hx).det_ne).matrix_mul
        (cd_lie (n := 3) d (hX x hx))) 0 0
  have he : Set.EqOn (lieDeriv X g) (fun z => f z • g z) U := by
    intro x hx
    obtain ⟨c, e⟩ := h x hx
    simp [f, e, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg x hx).det_ne)]
  obtain ⟨c, hc⟩ := constant w.noKilling ho hc hf (fun x hx =>
    hess_zero ((hg x hx).of_le (by decide)) (hv.eventuallyEq_of_mem (ho.mem_nhds hx))
      ((hf x hx).of_le (by decide)) (hX x hx) (he.eventuallyEq_of_mem (ho.mem_nhds hx)))
  apply (Killing.vector_iff fun x hx => (hg x hx).of_le (by decide)).mp w X c (by simp)
    (fun x hx => (hX x hx).of_le (by decide))
  intro x hx
  simp only [he hx, hc hx, Pi.smul_apply]

public theorem makeAPI [CurvatureAPI] [ConformalAPI] : CK_API where
  conformal_ricci := conformal_ricci
  constant w ho hc _ := constant w ho hc
  vanish := vanish

end Coord.CK

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Coord.Killing.makeKillingAPI SmoothBranching.Coord.CK.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
