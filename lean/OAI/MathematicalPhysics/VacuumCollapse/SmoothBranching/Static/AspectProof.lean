module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Aspect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Coulomb aspect at static ends

We use the explicit Bondi form of Schwarzschild (`Static.API`), in particular
the splitting into a radial block and a unit angular block after conformal
rescaling by the inverse areal radius z. The radial block is written H; it's
parallel, and the Hessian of z is a multiple of H. This gives precisely the
curvature needed without expanded curvature calculations (curl the Hessian
for Riemann with one radial slot, and use the Einstein equation for Schouten).
Then we pass to scri by continuity.

Provider: `Static.aspect`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
open SmoothBranching.Extensions
open scoped TangentTactic TensorLinear
open Coord _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Geometry of Bondi form -/

structure Model where
  m : ℝ
  u : V 4 → ℝ
  z : V 4 → ℝ
  n : V 4 → V 3
  G : V 4 → Mat 4 4

namespace Model

variable (b : Model) (x : V 4)

def F : ℝ := b.z x ^ 2 * (2 * b.m * b.z x - 1)
def A : ℝ := b.z x * (3 * b.m * b.z x - 1)

/-- Radial block. -/
def H : Mat 4 4 :=
  Matrix.of fun i j => pd i b.u x * pd j b.z x + pd i b.z x * pd j b.u x +
    b.F x * pd i b.u x * pd j b.u x

lemma symm (i j : Fin 4) : b.H x i j = b.H x j i := by tensor_linear unfolding [H]

def v : V 4 := gradUp b.G b.z x

structure CD : Prop where
  cu : ContDiffAt ℝ 2 b.u x
  cz : ContDiffAt ℝ 3 b.z x
  cn : ContDiffAt ℝ 2 b.n x
  unit : ∀ᶠ y in 𝓝 x, b.n y ⬝ᵥ b.n y = 1
  metric : IsMetricAt 2 b.G x

structure Form : Prop extends b.CD x where
  form (i j : Fin 4) : b.G x i j = b.H x i j + pd i b.n x ⬝ᵥ pd j b.n x

variable {b x}

lemma CD.cz2 (h : b.CD x) : ContDiffAt ℝ 2 b.z x := h.cz.of_le (by decide)

lemma CD.cF (h : b.CD x) : ContDiffAt ℝ 2 b.F x :=
  (h.cz2.pow 2).mul ((contDiffAt_const.mul h.cz2).sub contDiffAt_const)

lemma CD.cH (h : b.CD x) : ContDiffAt ℝ 1 b.H x :=
  let u (i) := h.cu.pd (m := 1) i le_rfl
  let z (i) := h.cz2.pd (m := 1) i le_rfl
  have f : ContDiffAt ℝ 1 b.F x := h.cF.of_le (by decide)
  contDiffAt_matrix.mpr fun i j =>
    (((u i).mul (z j)).add ((z i).mul (u j))).add ((f.mul (u i)).mul (u j))

lemma CD.tan (h : b.CD x) (i : Fin 4) : pd i b.n x ⬝ᵥ b.n x = 0 := by
  have e : (fun y => b.n y ⬝ᵥ b.n y) =ᶠ[𝓝 x] fun _ => 1 := h.unit
  have r := e.pd_eq (i := i)
  tangent_deriv at r
  · tensor_linear [r]
  · exact h.cn.differentiableAt (by decide)

/-! Raise radial covectors via a square system with additional normal slot -/

def lin (b : Model) (x : V 4) (t : ℝ × V 4) : ℝ × ℝ × V 3 :=
  (∑ i, pd i b.u x * t.2 i,
   ∑ i, pd i b.z x * t.2 i,
   t.1 • b.n x + ∑ i, t.2 i • pd i b.n x)

structure Radial (b : Model) (x y : V 4) (α β : ℝ) : Prop where
  u : ∑ i, pd i b.u x * y i = α
  z : ∑ i, pd i b.z x * y i = β
  n : ∑ i, y i • pd i b.n x = 0

lemma Form.inj (h : b.Form x) : Function.Injective (b.G x).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr h.metric.isUnit_det)

lemma Form.radial (h : b.Form x) (α β : ℝ) :
    ∃ y, b.Radial x y α β := by
  have r {t y a d} (he : b.lin x (t, y) = (a, d, 0)) : t = 0 ∧ b.Radial x y a d := by
    simp only [lin, Prod.mk.injEq] at he
    obtain ⟨hu, hz, hn⟩ := he
    have e : t = 0 := calc
      t = b.n x ⬝ᵥ (t • b.n x + ∑ i, y i • pd i b.n x) := by
        tensor_linear [h.unit.self_of_nhds, h.tan]
      _ = 0 := by rw [hn, dotProduct_zero]
    rw [e, zero_smul, zero_add] at hn
    exact ⟨e, hu, hz, hn⟩
  let f : ℝ × V 4 →ₗ[ℝ] ℝ × ℝ × V 3 := {
    toFun := b.lin x
    map_add' := by
      intro _ _
      simp only [lin, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
      exact ⟨by tensor_linear, by tensor_linear, by tensor_linear⟩
    map_smul' := by
      intro _ _
      simp only [lin, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Prod.mk.injEq, RingHom.id_apply]
      exact ⟨by tensor_linear, by tensor_linear, by tensor_linear⟩ }
  have hf : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      ((injective_iff_map_eq_zero f).mpr ?_)
    · simp [Module.finrank_prod, V]
    · rintro ⟨t, y⟩ he
      change b.lin x _ = (0, 0, 0) at he
      obtain ⟨e, hy⟩ := r he
      refine Prod.ext e (show y = 0 from h.inj ?_)
      tensor_linear unfolding [H] [h.form, hy.u, hy.z, hy.n]
  obtain ⟨⟨t, y⟩, e⟩ := hf (α, β, 0)
  exact ⟨y, (r e).2⟩

lemma CD.lower (h : b.CD x) (i : Fin 4) : ∑ j, b.G x i j * b.v x j = pd i b.z x :=
  h.metric.lower_gradUp b.z i

lemma Form.vn (h : b.Form x) : b.Radial x (b.v x) 1 (-b.F x) := by
  obtain ⟨y, hy⟩ := h.radial 1 (-b.F x)
  have e : b.G x *ᵥ y = fun i => pd i b.z x := by
    tensor_linear unfolding [H] [h.form, hy.u, hy.z, hy.n]
  rwa [h.inj ((funext h.lower).trans e.symm)]

lemma Form.Hv (h : b.Form x) (i : Fin 4) : ∑ j, b.H x i j * b.v x j = pd i b.z x := by
  tensor_linear unfolding [H] [h.vn.u, h.vn.z]

/-! The Hessian equations

Subtract the desired radial Hessian formulas, leaving `U`, `Z`.
`M` contracts these radial errors with the metric in the radial plane;
`N` adds the angular contribution. Then `∇H = M+Mᵀ`; similarly
`∇G = N+Nᵀ`. So N vanishes by the usual Levi-Civita permutation trick.
-/

variable (b x)

def U (i j : Fin 4) := hessian b.G b.u x i j - b.A x * pd i b.u x * pd j b.u x
def Z (i j : Fin 4) := hessian b.G b.z x i j + b.A x * b.H x i j
def M (i j k : Fin 4) :=
  b.U x i j * (pd k b.z x + b.F x * pd k b.u x) + b.Z x i j * pd k b.u x

def N (i j k : Fin 4) :=
  b.M x i j k + (pd i (pd j b.n) x - ∑ a, christ b.G x a i j • pd a b.n x) ⬝ᵥ pd k b.n x

variable {b x}

lemma CD.nabla_H (h : b.CD x) (i j k : Fin 4) :
    nabla b.G b.H x i j k = b.M x i j k + b.M x i k j := by
  have eq (a) : pd a b.F x = (2 * b.A x) * pd a b.z x := by
    unfold F
    tangent_deriv
    · simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
      tensor_linear unfolding [A]
    · exact h.cz.differentiableAt (by decide)
  unfold nabla H
  tangent_deriv
  · tensor_linear unfolding [M, U, Z, hessian, H] [eq]
  · exact fun a => (h.cu.pd (m := 1) a le_rfl).differentiableAt one_ne_zero
  · exact fun a => (h.cz2.pd (m := 1) a le_rfl).differentiableAt one_ne_zero
  · exact h.cF.differentiableAt (by decide)

lemma CD.g1 (h : b.CD x) : IsMetricAt 1 b.G x := h.metric.of_le (by decide)

variable [CurvatureAPI]

lemma vanish (h : ∀ᶠ y in 𝓝 x, b.Form y) :
    b.U x = 0 ∧ b.Z x = 0 := by
  have hx := h.self_of_nhds
  have s (i j k : Fin 4) : b.N x i j k = b.N x j i k := by
    tensor_linear unfolding [N, M, U, Z]
      [(hx.g1.isSymm_hessian hx.cu).apply, (hx.g1.isSymm_hessian hx.cz2).apply,
       b.symm x, hx.g1.christ_symm, pd_comm hx.cn]
  have r : b.G =ᶠ[𝓝 x] fun y =>
      b.H y + Matrix.of fun i j => pd i b.n y ⬝ᵥ pd j b.n y :=
    h.mono fun _ a => Matrix.ext a.form
  have k (i j k : Fin 4) : b.N x i j k + b.N x i k j = 0 := by
    have e := r.pd_eq (i := i)
    tangent_deriv at e
    · tensor_linear unfolding [N, nabla]
        [(hx.nabla_H i j k).symm, e => [1], hx.g1.pd_metric, hx.form]
    · exact hx.cH.differentiableAt one_ne_zero
    · exact fun a => (hx.cn.pd (m := 1) a le_rfl).differentiableAt one_ne_zero
  have n : b.N x = 0 := by tensor_linear [s, k]
  obtain ⟨w, hw⟩ := hx.radial 0 1
  constructor
  · funext i j
    calc
      b.U x i j = ∑ a, b.N x i j a * w a := by
        tensor_linear unfolding [N, M] [hw.u, hw.z, hw.n]
      _ = 0 := by tensor_linear [n]
  · funext i j
    calc
      b.Z x i j = ∑ a, b.N x i j a * b.v x a := by
        tensor_linear unfolding [N, M] [hx.vn.u, hx.vn.z, hx.vn.n]
      _ = 0 := by tensor_linear [n]

lemma parallel (h : ∀ᶠ y in 𝓝 x, b.Form y) : nabla b.G b.H x = 0 := by
  obtain ⟨u, z⟩ := vanish h
  tensor_linear unfolding [M] [h.self_of_nhds.nabla_H, u, z]

lemma hess (h : ∀ᶠ y in 𝓝 x, b.Form y) :
    hessian b.G b.z x = -b.A x • b.H x := by
  tensor_linear unfolding [Z] [(vanish h).2]

/-! Curvature -/

lemma radial_riemann (h : ∀ᶠ y in 𝓝 x, b.Form y) (j k l : Fin 4) :
    ∑ i, riemann b.G x i j k l * b.v x i =
      (6 * b.m * b.z x - 1) * (pd k b.z x * b.H x l j - pd l b.z x * b.H x k j) := by
  have hx := h.self_of_nhds
  have d (k l j : Fin 4) : nabla b.G (hessian b.G b.z) x k l j =
      -(6 * b.m * b.z x - 1) * pd k b.z x * b.H x l j := by
    have a : hessian b.G b.z =ᶠ[𝓝 x] fun y => -b.A y • b.H y :=
      h.eventually_nhds.mono fun _ => hess
    rw [nabla, a.pd_eq, hess h]
    unfold A
    tangent_deriv
    · tensor_linear unfolding [nabla] [parallel h]
    · exact hx.cz.differentiableAt (by decide)
    · exact hx.cH.differentiableAt one_ne_zero
  tensor_linear unfolding [v] [(hx.metric.curl_hessian hx.cz k l j).symm, d]

structure Vacuum (b : Model) (x : V 4) : Prop where
  geometry : ∀ᶠ y in 𝓝 x, b.Form y
  nonzero : b.z x ≠ 0
  vacuum : ∃ P, IsMetricAt 2 P x ∧ ricci P x = 0 ∧ ∀ᶠ y in 𝓝 x, b.G y = b.z y ^ 2 • P y

variable [ConformalAPI]

lemma Vacuum.sch (h : b.Vacuum x) :
    schouten b.G x = (3 * b.m * b.z x - 1) • b.H x + (1/2 - b.m * b.z x) • b.G x := by
  have hx := h.geometry.self_of_nhds
  obtain ⟨P, hp, hr, e⟩ := h.vacuum
  have s : schouten P x = 0 := by simp [schouten, scalar, hr]
  have t := hx.metric.conformal_schouten hp hx.cz2 h.nonzero e
  rw [s, hess h.geometry] at t
  refine Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero 2 h.nonzero) ?_
  tensor_linear unfolding [v, F, A] [t, hx.vn.z]

def coulomb (b : Model) (x : V 4) (j k l : Fin 4) :=
  b.m * (pd k b.z x * (3 * b.H x l j - b.G x l j) -
    pd l b.z x * (3 * b.H x k j - b.G x k j))

lemma Vacuum.radial_weyl (h : b.Vacuum x) (j k l : Fin 4) :
    ∑ i, weyl b.G x i j k l * b.v x i = b.z x * b.coulomb x j k l := by
  have hx := h.geometry.self_of_nhds
  tensor_linear unfolding [weyl, kulkarni, coulomb]
    [radial_riemann h.geometry, h.sch, hx.Hv, hx.lower, b.symm x, hx.metric.isSymm.apply]

end Model

/-! ## To the boundary

Two regular gauges, related by Ω=Rz on the inside.
-/

structure Inside (b : Model) (R Ω : V 4 → ℝ) (g : V 4 → Mat 4 4) (d : V 4 → T4 4)
    (x : V 4) : Prop where
  scale : Ω =ᶠ[𝓝 x] fun y => R y * b.z y
  weyl_eq : weyl g x = Ω x • d x
  vac : b.Vacuum x

structure Rim (b : Model) (R Ω : V 4 → ℝ) (g : V 4 → Mat 4 4) (d : V 4 → T4 4)
    (x : V 4) : Prop where
  cd : b.CD x
  metric : IsMetricAt 2 g x
  cR : ContDiffAt ℝ 2 R x
  cΩ : ContDiffAt ℝ 1 Ω x
  cont : ContinuousAt d x
  ne : R x ≠ 0
  zero : Ω x = 0
  conformal : ∀ᶠ y in 𝓝 x, g y = R y ^ 2 • b.G y
  inside : ∃ᶠ y in 𝓝 x, Inside b R Ω g d y

namespace Rim
open Model
variable {b : Model} {R Ω : V 4 → ℝ} {g : V 4 → Mat 4 4} {d : V 4 → T4 4}
  {x : V 4} (h : Rim b R Ω g d x)
include h

lemma zx : b.z x = 0 := by
  apply (mul_eq_zero.mp _).resolve_left h.ne
  rw [← h.zero]
  exact tendsto_nhds_unique_of_frequently_eq (h.cR.continuousAt.mul h.cd.cz.continuousAt)
    h.cΩ.continuousAt (h.inside.mono fun _ i => i.scale.self_of_nhds.symm)

lemma pd_Ω (i : Fin 4) : pd i Ω x = R x * pd i b.z x := by
  have e : fderiv ℝ Ω x = fderiv ℝ (fun y => R y * b.z y) x :=
    tendsto_nhds_unique_of_frequently_eq (h.cΩ.continuousAt_fderiv one_ne_zero)
      ((h.cR.mul h.cd.cz2).continuousAt_fderiv (by decide))
      (h.inside.mono fun _ s => s.scale.fderiv_eq)
  calc
    _ = pd i (fun y => R y * b.z y) x := congrArg (· (Pi.single i 1)) e
    _ = _ := by
      rw [pd_fun_mul (h.cR.differentiableAt (by decide))
        (h.cd.cz.differentiableAt (by decide)), h.zx, mul_zero, zero_add]

lemma cH (i j : Fin 4) : ContinuousAt (fun y => b.H y i j) x :=
  (contDiffAt_matrix.mp h.cd.cH i j).continuousAt

lemma cG (i j : Fin 4) : ContinuousAt (fun y => b.G y i j) x :=
  (contDiffAt_matrix.mp h.cd.metric.contDiffAt i j).continuousAt

lemma form : b.Form x :=
  let n (i) := h.cd.cn.pd (m := 1) i le_rfl
  ⟨h.cd, fun i j =>
    tendsto_nhds_unique_of_frequently_eq
      (h.cG i j) ((h.cH i j).add ((n i).dotProduct (n j)).continuousAt)
      (h.inside.mono fun _ s => s.vac.geometry.self_of_nhds.form i j)⟩

lemma grad : R x • gradUp g Ω x = b.v x := by
  refine Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr h.metric.isUnit_det) ?_
  tensor_linear [h.metric.lower_gradUp Ω, h.pd_Ω, h.conformal.self_of_nhds, h.cd.lower]

variable [CurvatureAPI] [ConformalAPI]

lemma radial (j k l : Fin 4) :
    ∑ i, d x i j k l * b.v x i = R x * b.coulomb x j k l := by
  have cv : ContinuousAt b.v x :=
    (h.cd.metric.gradUp_contDiffAt h.cd.cz).continuousAt
  have cl : ContinuousAt (fun y => ∑ i, d y i j k l * b.v y i) x := by
    have c := h.cont
    simp only [continuousAt_pi] at c
    exact tendsto_finsetSum _ fun i _ => (c i j k l).mul (continuousAt_pi.mp cv i)
  have z (i) := (h.cd.cz2.pd (m := 1) i le_rfl).continuousAt
  have r (i) := ((continuousAt_const (y := (3 : ℝ))).mul (h.cH i j)).sub (h.cG i j)
  have c : ContinuousAt (fun y => b.coulomb y j k l) x :=
    continuousAt_const.mul (((z k).mul (r l)).sub ((z l).mul (r k)))
  refine tendsto_nhds_unique_of_frequently_eq cl (h.cR.continuousAt.mul c)
    ((h.inside.and_eventually
      ((h.metric.eventually (by decide)).and ((h.cR.eventually (by decide)).and
        ((h.cR.continuousAt.eventually_ne h.ne).and h.conformal.eventually_nhds)))).mono ?_)
  rintro y ⟨s, g', R', ne, e⟩
  have a := g'.conformal_weyl s.vac.geometry.self_of_nhds.metric R' ne e
  rw [s.weyl_eq, s.scale.self_of_nhds] at a
  apply mul_left_cancel₀ (mul_ne_zero ne s.vac.nonzero)
  simp only [Pi.mul_apply]
  tensor_linear [a, s.vac.radial_weyl]

lemma electric (N : V 4) :
    eval4 (d x) (gradUp g Ω x) N (gradUp g Ω x) N =
      -2 * b.m / R x ^ 3 * (fderiv ℝ Ω x N)^2 := by
  have n := h.form.vn.z
  have : b.F x = 0 := by simp [Model.F, h.zx]
  rw [this, neg_zero] at n
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 h.ne), fderiv_apply_eq_sum_pd]
  tensor_linear unfolding [eval4, coulomb]
    [h.grad, h.radial, h.pd_Ω, n, h.form.Hv, h.cd.lower, b.symm x, h.cd.metric.isSymm.apply]

lemma magnetic (N : V 4) {e f : V 4} (he : fderiv ℝ Ω x e = 0) (hf : fderiv ℝ Ω x f = 0) :
    eval4 (d x) (gradUp g Ω x) N e f = 0 := by
  rw [fderiv_apply_eq_sum_pd] at he hf
  simp only [h.pd_Ω] at he hf
  apply mul_left_cancel₀ h.ne
  tensor_linear unfolding [eval4, coulomb] [h.grad, h.radial, he, hf]

end Rim

/-! ## Static ends as Bondi models -/

open Raw

structure Chart where
  m : ℝ
  p : V 4 → V 4
  q : V 4 → ℝ
  g : V 4 → Mat 4 4

namespace Chart

variable (c : Chart)

def R (x : V 4) := c.q x * L c.m (c.p x)

def b : Model where
  m := c.m
  u := (ret c.m ∘ sp) ∘ c.p
  z x := Far.y (c.p x) / L c.m (c.p x)
  n := ang ∘ c.p
  G x := (c.R x)⁻¹ ^ 2 • c.g x

structure Good (x : V 4) : Prop where
  zone : Zone c.m (c.p x)
  pos : 0 < c.q x
  cp : ContDiffAt ℝ 3 c.p x
  cq : ContDiffAt ℝ 2 c.q x
  metric : IsMetricAt 2 c.g x

structure Bulk (x : V 4) : Prop extends c.Good x where
  y_pos : 0 < Far.y (c.p x)
  pull : c.g x = c.q x ^ 2 • pullback c.p (h c.m) x

variable {c} {x : V 4}

namespace Good

variable (g : c.Good x)
include g

lemma eventually : ∀ᶠ y in 𝓝 x, c.Good y := by
  filter_upwards [g.cp.continuousAt.eventually g.zone.eventually,
    g.cq.continuousAt.eventually (lt_mem_nhds g.pos),
    g.cp.eventually (by decide), g.cq.eventually (by decide), g.metric.eventually (by decide)]
    with y a b p q m using ⟨a, b, p, q, m⟩

lemma c_ang : ContDiffAt ℝ 3 ang (c.p x) :=
  (contDiffAt_dir g.zone.sp_ne).comp _ contDiffAt_id.sp

lemma cy : ContDiffAt ℝ 3 (Far.y ∘ c.p) x :=
  have a : ContDiffAt ℝ 3 (rad ∘ (sp ∘ c.p)) x :=
    ContDiffAt.comp _ (contDiffAt_rad g.zone.sp_ne) g.cp.sp
  (a.log g.zone.outer.rad_pos.ne').neg.exp.mul
    (contDiffAt_pi.mp g.cp 0)

variable [API]

lemma c_ret : ContDiffAt ℝ 3 (ret c.m ∘ sp) (c.p x) :=
  (g.zone.outer.outerFacts.ret_smooth.cd.of_le (by decide)).comp _ contDiffAt_id.sp

lemma cL : ContDiffAt ℝ 3 (L c.m ∘ c.p) x :=
  (g.zone.zoneFacts.L_smooth.cd.of_le (by decide)).comp _ g.cp

lemma cR : ContDiffAt ℝ 2 c.R x := g.cq.mul (g.cL.of_le (by decide))

lemma ne_L : L c.m (c.p x) ≠ 0 :=
  ((show (0:ℝ) < 4/5 by norm_num).trans g.zone.zoneFacts.L_lower).ne'

lemma ne : c.R x ≠ 0 := mul_ne_zero g.pos.ne' g.ne_L

lemma cd : c.b.CD x where
  cu := (g.c_ret.comp _ g.cp).of_le (by decide)
  cz := g.cy.div g.cL g.ne_L
  cn := (g.c_ang.comp _ g.cp).of_le (by decide)
  unit := by
    filter_upwards [g.eventually] with y hy
    change dir _ ⬝ᵥ dir _ = 1
    rw [← rad_sq, rad_dir hy.zone.sp_ne, one_pow]
  metric :=
    ⟨((g.cR.inv g.ne).pow 2).smul g.metric.contDiffAt,
      g.metric.eventually_isSymm.mono fun _ h => h.smul _,
      (g.metric.smul (pow_ne_zero 2 (inv_ne_zero g.ne))).det_ne⟩

lemma conformal : c.g x = c.R x ^ 2 • c.b.G x := by
  simp only [b, smul_smul, ← mul_pow, mul_inv_cancel₀ g.ne, one_pow, one_smul]

lemma scale : c.R x * c.b.z x = c.q x * Far.y (c.p x) := by
  simp only [R, b]
  field_simp [g.ne_L]

end Good

namespace Bulk
variable (g : c.Bulk x)
include g

lemma inside : 0 < c.p x 0 :=
  pos_of_mul_pos_right g.y_pos (Real.exp_pos _).le

lemma jac : (jacmat c.p x).det ≠ 0 := by
  have d := g.metric.det_ne
  rw [g.pull, pullback, SmoothBranching.pull, Matrix.det_smul, Matrix.det_mul] at d
  exact right_ne_zero_of_mul (right_ne_zero_of_mul d)

variable [API]

lemma z_ne : c.b.z x ≠ 0 := div_ne_zero g.y_pos.ne' g.ne_L

omit [API] in
lemma phys :
    c.b.G x = c.b.z x ^ 2 • pullback c.p (Far.phys (h c.m)) x := by
  simp only [b, R, g.pull, pullback, SmoothBranching.pull, Far.phys, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp [g.pos.ne', g.y_pos.ne']

lemma dz (i : Fin 4) : pd i c.b.z x =
    -(c.b.z x ^ 2 * fderiv ℝ (r c.m) (c.p x) (pd i c.p x)) := by
  have e : c.b.z = fun y => (r c.m (c.p y))⁻¹ := by ext; simp [b, r]
  rw [e]
  tangent_deriv
  · simp only [inv_pow, neg_mul]
  · exact g.cp.differentiableAt (by decide)
  · exact (g.zone.interiorFacts g.inside).r_smooth.cd.differentiableAt (by decide)
  · exact div_ne_zero g.ne_L g.y_pos.ne'

lemma form : c.b.Form x where
  toCD := g.cd
  form i j := by
    have dp := g.cp.differentiableAt (by decide)
    have u (k) : pd k c.b.u x = fderiv ℝ (ret c.m ∘ sp) (c.p x) (pd k c.p x) :=
      pd_comp (g.c_ret.differentiableAt (by decide)) dp
    have n (k) : pd k c.b.n x = fderiv ℝ ang (c.p x) (pd k c.p x) :=
      pd_comp (g.c_ang.differentiableAt (by decide)) dp
    have jv (k) : jacmat c.p x *ᵥ Pi.single k 1 = pd k c.p x := jacmat_mulVec ..
    have r_eq : r c.m (c.p x) = (c.b.z x)⁻¹ := by simp [r, b]
    rw [g.phys, Matrix.smul_apply, smul_eq_mul,
      ← bil_single (pullback c.p _ x), bil_pullback,
      jv, jv, (g.zone.interiorFacts g.inside).bondi]
    dsimp only [Model.H, Model.F, Matrix.of_apply]
    simp only [n, u, g.dz, show c.b.m = c.m from rfl, r_eq, div_inv_eq_mul]
    tensor_linear [mul_inv_cancel₀ g.z_ne]

end Bulk

variable [API] [CurvatureAPI]

lemma vacuum (e : ∀ᶠ y in 𝓝 x, c.Bulk y) : c.b.Vacuum x where
  geometry := e.mono fun _ g => g.form
  nonzero := e.self_of_nhds.z_ne
  vacuum := by
    have g := e.self_of_nhds
    have hp : IsMetricAt 2 (Far.phys (h c.m)) (c.p x) :=
      (g.zone.metric_phys g.inside.ne').of_le (by decide)
    refine ⟨_, hp.pullback g.cp g.jac, ?_, e.mono fun _ a => a.phys⟩
    rw [hp.ricci_pullback g.cp g.jac, pullback, g.zone.ricci_phys g.inside.ne']
    simp [pull]

lemma rim {Ω d} (he : EndAt c.m c.p c.q c.g Ω d x) :
    Rim c.b c.R Ω c.g d x ∧ c.R x = c.q x := by
  have g : c.Good x := ⟨he.zone, he.pos, he.cd_p, he.cd_q, he.metric⟩
  have pos : ∃ᶠ y in 𝓝 x, 0 < Ω y := by
    intro a
    have : IsLocalMax Ω x := a.mono fun _ hy => (not_lt.mp hy).trans_eq he.zero.symm
    exact he.regular this.fderiv_eq_zero
  have core : ∀ᶠ y in 𝓝 x, 0 < Ω y →
      c.Bulk y ∧ Ω y = c.R y * c.b.z y ∧ weyl c.g y = Ω y • d y := by
    filter_upwards [g.eventually, he.static] with y a s w
    obtain ⟨r, p, l⟩ := s w
    exact ⟨⟨a, pos_of_mul_pos_right (w.trans_eq r) a.pos.le, p⟩, r.trans a.scale.symm, l⟩
  have inside : ∃ᶠ y in 𝓝 x, Inside c.b c.R Ω c.g d y := by
    refine (pos.and_eventually (core.eventually_nhds.and
      (he.cd_Ω.eventually (by decide)))).mono ?_
    rintro y ⟨p, a, b⟩
    have e := (b.continuousAt.eventually (lt_mem_nhds p)).mp a
    exact ⟨e.mono fun _ r => r.2.1, e.self_of_nhds.2.2, vacuum (e.mono fun _ r => r.1)⟩
  have r : Rim c.b c.R Ω c.g d x :=
    ⟨g.cd, g.metric, g.cR, he.cd_Ω, he.cont_d, g.ne, he.zero,
      g.eventually.mono (fun _ a => a.conformal), inside⟩
  have e := g.scale
  rw [r.zx, mul_zero] at e
  have y := (mul_eq_zero.mp e.symm).resolve_left g.pos.ne'
  have z : c.p x 0 = 0 := (mul_eq_zero.mp y).resolve_left (Real.exp_pos _).ne'
  exact ⟨r, by rw [R, g.zone.zoneFacts.L_scri z, mul_one]⟩

end Chart

public theorem aspect [API] [CurvatureAPI] [ConformalAPI] : AspectTheory where
  electric {m p q g _ _ _} he N := by
    obtain ⟨r, e⟩ := Chart.rim (c := ⟨m, p, q, g⟩) he
    have a := r.electric N
    rw [e] at a
    exact a
  magnetic {m p q g _ _ _} he N _ _ ue uf :=
    (Chart.rim (c := ⟨m, p, q, g⟩) he).1.magnetic N ue uf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Static.aspect

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
