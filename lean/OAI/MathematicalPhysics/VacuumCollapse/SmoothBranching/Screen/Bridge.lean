module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenContact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The contact plane and screen propagation (Ih2–3)

We linearize the time-coordinate geodesic equations in the position/slope
variables. The resulting equation is a Jacobi equation up to reparametrization
and longitudinal forcing. We use this both on arbitrary metrics (to identify
the induced action on normals to the contact plane) and on Lorentzian metrics
(to compare with intrinsic scaled screen propagation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Screen.Bridge

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

open SmoothBranching.Extensions

open Slope Coord

variable {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z}

/-! ## The equations defining the contact plane

We differentiate the speed constraint in position/slope variables. By metric
compatibility, this is (up to a factor) pairing the covariant variation
of the velocity (`B`) with the velocity. Contact means velocity-orthogonality
of both the variation `X` in position and the covariant variation `B`.
At a null point all pairs modulo velocity have slice-normalized representatives
(`project_pair`); this gives surjectivity of the normal. And the contact plane
varies continuously in metric-window limits: correct into the prelimit kernels
using a right inverse (`tendsto_ker`).
-/

def X : Z →L[ℝ] V 4 := horizontal.comp (.fst ℝ _ _)
def Y : Z →L[ℝ] V 4 := horizontal.comp (.snd ℝ _ _)

def B (g : V 4 → Mat 4 4) (t : ℝ) (z u : Z) :=
  Y u + christApply g (pos t z) (X u) (vec z)

lemma line (z u : Z) :
    ∃ p : ℝ → Z, p 0 = z ∧ HasDerivAt p u 0 :=
  ⟨fun x => z + x • u, by simp, by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z⟩

lemma post {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {v} (h : HasDerivAt f v t) (L : E →L[ℝ] F) :
    HasDerivAt (fun x => L (f x)) (L v) t :=
  L.hasFDerivAt.comp_hasDerivAt t h

lemma dpos {p : ℝ → Z} {u} (h : HasDerivAt p u 0) :
    HasDerivAt (fun x => pos t (p x)) (X u) 0 :=
  (hasDerivAt_const _ _).tx (post h (.fst ℝ _ _))

lemma dvec {p : ℝ → Z} {u} (h : HasDerivAt p u 0) :
    HasDerivAt (fun x => vec (p x)) (Y u) 0 :=
  (hasDerivAt_const _ _).tx (post h (.snd ℝ _ _))

section
variable [Slope.API] [ConnectAPI]

lemma normal_eq (hg : IsMetricAt 1 g (pos t z)) (u : Z) :
    normal g t z u =
      (bil (g (pos t z)) (vec z) (X u), -2 * bil (g (pos t z)) (vec z) (B g t z u)) := by
  rw [normal_apply]
  refine Prod.ext rfl ?_
  obtain ⟨p, rfl, hp⟩ := line z u
  have hb : DifferentiableAt ℝ (b g t) (p 0) :=
    ((contDiffAt_b hg).differentiableAt (by decide)).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)
  apply (hb.hasFDerivAt.comp_hasDerivAt 0 hp).unique
  have hv : (flat 4).HasCovWithinAt g (fun x => pos t (p x)) (fun x => vec (p x))
      (X u) (B g t (p 0) u) univ 0 := by
    rw [Mfd.hasCov_flat_iff, B, add_sub_cancel_right]
    exact ⟨(dpos hp).hasDerivWithinAt, (dvec hp).hasDerivWithinAt⟩
  have h := hv.hasDeriv_bil hv (Mfd.isMetricAt_flat_iff.mpr hg)
  rw [bil_comm hg.isSymm, ← two_mul] at h
  rw [neg_mul]
  exact (h.hasDerivAt univ_mem).neg

end

lemma vec_zero (z : Z) : vec z 0 = 1 := rfl

lemma project (z : Z) (v : V 4) : ∃ u : V 3, ∃ a : ℝ, v = horizontal u + a • vec z := by
  let w := v - v 0 • vec z
  have hw : w 0 = 0 := by simp [w, vec_zero]
  refine ⟨sp w, v 0, sub_eq_iff_eq_add.mp ?_⟩
  change w = tx 0 (sp w)
  simpa only [hw] using (tx_sp w).symm

lemma project_pair (g : V 4 → Mat 4 4) (t : ℝ) (z : Z) (x y : V 4) :
    ∃ u : Z, ∃ a b : ℝ, x = X u + a • vec z ∧ y = B g t z u + b • vec z := by
  obtain ⟨u, a, hx⟩ := project z x
  obtain ⟨v, b, hy⟩ := project z (y - christApply g (pos t z) (horizontal u) (vec z))
  refine ⟨(u, v), a, b, hx, ?_⟩
  rw [B, add_right_comm]
  exact sub_eq_iff_eq_add.mp hy

lemma null (h : b g t z = 0) : bil (g (pos t z)) (vec z) (vec z) = 0 :=
  neg_eq_zero.mp h

lemma surj [Slope.API] [ConnectAPI] (hg : IsMetricAt 1 g (pos t z)) (h : b g t z = 0) :
    Function.Surjective (normal g t z) := by
  have range (r : ℝ) : ∃ v, bil (g (pos t z)) (vec z) v = r := by
    have e := bil_raise_right hg.det_ne (vec z) (Pi.single 0 r)
    exact ⟨_, e.trans (by simp [vec_zero])⟩
  rintro ⟨r, s⟩
  obtain ⟨x, hx⟩ := range r
  obtain ⟨y, hy⟩ := range (-s / 2)
  obtain ⟨u, a, b, rfl, rfl⟩ := project_pair g t z x y
  simp only [bil_add_right, bil_smul_right, null h, mul_zero, add_zero] at hx hy
  exact ⟨u, by rw [normal_eq hg, hx, hy, show -2 * (-s / 2) = s by ring]⟩

lemma bil_window (g : V 4 → Mat 4 4) (a L t : ℝ) (z : Z) (x y) :
    bil (window g a L (pos t z)) x y = (L ^ 2)⁻¹ * bil (g (pos (a + t) z)) x y := by
  rw [window, pos, ← tx_add, zero_add, bil, Matrix.smul_mulVec, dotProduct_smul]
  rfl

lemma B_window {a L} (hl : L ≠ 0) (u) :
    B (window g a L) t z u = B g (a + t) z u := by
  unfold B christApply pos
  rw [christ_window g a hl, ← tx_add, zero_add]

lemma normal_window [Slope.API] {a L} :
    normal (window g a L) t z = (L ^ 2)⁻¹ • normal g (a + t) z := by
  have e : b (window g a L) t = (L ^ 2)⁻¹ • b g (a + t) := funext (b_window g a L t)
  refine ContinuousLinearMap.ext fun u => ?_
  rw [normal_apply, smul_apply, normal_apply, e, bil_window, fderiv_const_smul_field]
  rfl

section
variable {ι : Type} {l : Filter ι}

-- As in continuousWithinAt_clm_apply.

open Module in
lemma tendsto_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E →L[ℝ] F} {a : E →L[ℝ] F}
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (a x))) : Tendsto f l (𝓝 a) := by
  let e : (E →L[ℝ] F) ≃L[ℝ] Fin (finrank ℝ E) → F :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun _ => h _

variable [Slope.API]
    {f : ι → V 4 → Mat 4 4} {ti : ι → ℝ} {zi : ι → Z}

lemma tendsto_pos (ht : Tendsto ti l (𝓝 t)) (hz : Tendsto zi l (𝓝 z)) :
    Tendsto (fun i => pos (ti i) (zi i)) l (𝓝 (pos t z)) :=
  ((contDiff_pos (k := 0)).continuous.tendsto _).comp (ht.prodMk_nhds hz)

lemma tendsto_vec (hz : Tendsto zi l (𝓝 z)) :
    Tendsto (fun i => vec (zi i)) l (𝓝 (vec z)) :=
  ((contDiff_vec (k := 0)).continuous.tendsto _).comp hz

-- Curried to avoid defeq cost around christApply.

omit [Slope.API] in
lemma tendsto_app (F : ι → V 4 → V 4 → V 4 → V 4) (G : V 4 → V 4 → V 4 → V 4)
    {p a b : V 4} {x y z : ι → V 4}
    (h : TendsCAt 0 l (fun i s => F i s.1 s.2.1 s.2.2) (fun s => G s.1 s.2.1 s.2.2) (p, a, b))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 a)) (hz : Tendsto z l (𝓝 b)) :
    Tendsto (fun i => F i (x i) (y i) (z i)) l (𝓝 (G p a b)) :=
  h.tendsto_apply (hx.prodMk_nhds (hy.prodMk_nhds hz))

variable (hg : TendsMetricAt 1 l f g (pos t z))
    (ht : Tendsto ti l (𝓝 t)) (hz : Tendsto zi l (𝓝 z))
include hg ht hz

lemma tendsto_B {ui : ι → Z} {u : Z} (hu : Tendsto ui l (𝓝 u)) :
    Tendsto (fun i => B (f i) (ti i) (zi i) (ui i)) l (𝓝 (B g t z u)) := by
  have hy : Tendsto (fun i => Y (ui i)) l (𝓝 (Y u)) := (Y.continuous.tendsto u).comp hu
  have hx : Tendsto (fun i => X (ui i)) l (𝓝 (X u)) := (X.continuous.tendsto u).comp hu
  exact hy.add (tendsto_app (fun i => christApply (f i)) (christApply g)
    (hg.christApply (by simp) _ _) (tendsto_pos ht hz) hx (tendsto_vec hz))

lemma tendsto_normal [ConnectAPI] :
    Tendsto (fun i => normal (f i) (ti i) (zi i)) l (𝓝 (normal g t z)) := by
  have hp := tendsto_pos ht hz
  have ev := (tendsto_id.prodMk hp).eventually (hg.eventually_isMetricAt le_rfl (by decide))
  have hm := hg.tends.tendsto_apply hp
  have hv := tendsto_vec hz
  refine tendsto_clm fun u => ?_
  rw [normal_eq hg.metric]
  refine ((hm.bil hv tendsto_const_nhds).prodMk_nhds (tendsto_const_nhds.mul
    (hm.bil hv (tendsto_B hg ht hz tendsto_const_nhds)))).congr' ?_
  exact ev.mono fun _ h => (normal_eq h u).symm
end

lemma tendsto_ker {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type} {l : Filter ι} {n : ι → E →L[ℝ] F} {N : E →L[ℝ] F}
    (h : Tendsto n l (𝓝 N)) (sur : Function.Surjective N) {u} (hu : N u = 0) :
    ∃ v, (∀ i, n i (v i) = 0) ∧ Tendsto v l (𝓝 u) := by
  classical
  obtain ⟨s, hs⟩ := N.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let S := s.toContinuousLinearMap
  let A (m : E →L[ℝ] F) := m.comp S
  have e : A N = 1 := ContinuousLinearMap.ext fun x => DFunLike.congr_fun hs x
  have hA : ContinuousAt A N := continuousAt_id.clm_comp continuousAt_const
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hi : ContinuousAt Ring.inverse (A N) := e ▸ NormedRing.inverse_continuousAt 1
  let v (m : E →L[ℝ] F) := u - S (Ring.inverse (A m) (m u))
  have hv : ContinuousAt v N := continuousAt_const.sub
    (S.continuous.continuousAt.comp
      ((hi.comp hA).clm_apply (continuousAt_id.clm_apply continuousAt_const)))

  refine ⟨fun i => if IsUnit (A (n i)) then v (n i) else 0, fun i => ?_, ?_⟩
  · beta_reduce
    split
    · rename_i hi
      unfold v
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hi) (n i u)).symm
    · exact map_zero _
  · rw [← show v N = u by simp only [v, hu, map_zero, sub_zero]]
    refine (hv.tendsto.comp h).congr' ?_
    have hu' : IsUnit (A N) := e ▸ isUnit_one
    have he : ∀ᶠ i in l, IsUnit (A (n i)) := (hA.tendsto.comp h) (Units.isOpen.mem_nhds hu')
    exact he.mono fun i hi => (ite_eq_left hi).symm

/-! ## The slope variation equation

`Ray` holds initial data and a variation. Along the orbit and its `Dflow` variation,
`J` and `K` stand for `X` and `B`. So `K` is the covariant derivative
of `J` (`covJ`). We compute the covariant derivative of `K` (`covK`):
the usual Jacobi RHS plus `q K + (δq) v`, with `q` the longitudinal acceleration
coefficient. Here we work directly in coordinates, with no open family of
geodesics required; see `curvature`, `w_rule` (linearization of slope vector
field) and `B_rhs` for the key calculation. This gives us propagation of
the two velocity-pairings `m`, `n` (`live.flow_normal`).
-/

section
open scoped TensorRing.Gen
variable {n : ℕ} {g : V n → Mat n n}

def dc (g : V n → Mat n n) (p u x v : V n) : V n :=
  fun i => ∑ j, ∑ k, fderiv ℝ (christ g) p u i j k * x j * v k

lemma curvature (p u x v : V n) :
    riemannOp g p v u x = dc g p u x v - dc g p x u v +
      christApply g p u (christApply g p x v) -
      christApply g p x (christApply g p u v) := by
  funext i
  simp only [riemannOp, riemannUp, christApply, dc, fderiv_apply_eq_sum_pd,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

lemma dchrist {p x v : ℝ → V n} {u x' v' : V n} (hg : IsMetricAt 2 g (p t))
    (hp : HasDerivAt p u t) (hx : HasDerivAt x x' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => christApply g (p r) (x r) (v r))
      (dc g (p t) u (x t) (v t) + christApply g (p t) x' (v t) +
        christApply g (p t) (x t) v') t := by
  have h := ((hg.christ_contDiffAt (s := 1) le_rfl).differentiableAt (by decide))
    |>.hasFDerivAt |>.comp_hasDerivAt t hp
  refine hasDerivAt_pi.mpr fun i => ?_
  have a j k := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j) k
  simp only [christApply, dc, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
  rw [← add_mul]
  exact ((a j k).mul (hasDerivAt_pi.mp hx j)).mul (hasDerivAt_pi.mp hv k)

end

lemma yrhs :
    Y (rhs g (t, z)) = -gamma g t z + q g t z • vec z := by
  let p := -gamma g t z + q g t z • vec z
  have h : p 0 = 0 := by simp [p, vec_zero, q]
  have he := tx_sp p
  rw [h] at he
  unfold p vec at he
  rw [sp_add, sp_neg, sp_smul, sp_tx] at he
  exact he

def W (g : V 4 → Mat 4 4) (t : ℝ) (z u : Z) : Z :=
  fderiv ℝ (fun y => rhs g (t, y)) z u

-- Full derivative is easier for continuity.

def r (g : V 4 → Mat 4 4) (t : ℝ) (z u : Z) : ℝ :=
  fderiv ℝ (Function.uncurry (q g)) (t, z) (0, u)

section
variable [Slope.API]

lemma w_rule (hg : IsMetricAt 2 g (pos t z)) (u : Z) :
    X (W g t z u) = Y u ∧
    Y (W g t z u) =
      -(dc g (pos t z) (X u) (vec z) (vec z) +
        christApply g (pos t z) (Y u) (vec z) +
        christApply g (pos t z) (vec z) (Y u)) +
      (q g t z • Y u + r g t z u • vec z) := by
  obtain ⟨p, rfl, hp⟩ := line z u
  have hr : DifferentiableAt ℝ (fun y => rhs g (t, y)) (p 0) :=
    ((contDiffAt_rhs (k := 1) hg).differentiableAt (by decide)).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have h := hr.hasFDerivAt.comp_hasDerivAt 0 hp
  constructor
  · exact (post h X).unique (post hp Y)
  apply (post h Y).unique
  simp only [Function.comp_apply, yrhs]
  have hv := dvec hp
  have hc := ((contDiffAt_q (k := 1) hg).differentiableAt (by decide)).hasFDerivAt
  have hq : HasDerivAt (fun s => q g t (p s)) (r g t (p 0) u) 0 := by
    have e := HasFDerivAt.comp_hasDerivAt 0 (f := fun s => (t, p s)) hc
      ((hasDerivAt_const _ t).prodMk hp)
    exact e
  exact (dchrist hg (dpos hp) hv hv).neg.add (hq.smul hv)

lemma B_rhs (hg : IsMetricAt 2 g (pos t z)) (u : Z) :
    riemannOp g (pos t z) (vec z) (vec z) (X u) +
      (q g t z • B g t z u + r g t z u • vec z) -
      christApply g (pos t z) (vec z) (B g t z u) =
    Y (W g t z u) +
      (dc g (pos t z) (vec z) (X u) (vec z) +
        christApply g (pos t z) (Y u) (vec z) +
        christApply g (pos t z) (X u) (-gamma g t z + q g t z • vec z)) := by
  rw [curvature, B, christApply_add_right, smul_add, (w_rule hg u).2, christApply_add_right,
    christApply_neg_right, christApply_smul_right]
  unfold gamma
  abel

structure Ray (g : V 4 → Mat 4 4) where
  s : ℝ
  z : Z
  u : Z

namespace Ray

variable (d : Ray g)

def live (t) := Lives g d.s d.z t
def f := flow g d.s d.z
def U (t) := Dflow g d.s d.z t d.u
def x (t) := pos t (d.f t)
def v (t) := vec (d.f t)
def J (t) := X (d.U t)
def K (t) := B g t (d.f t) (d.U t)
def Q (t) := q g t (d.f t)
def R (t) := r g t (d.f t) (d.U t)
def T := theta g d.s d.z

variable {d} (h : d.live t)
include h

lemma live.metric : IsMetricAt 2 g (d.x t) := Lives.finish h
lemma live.metric₁ : IsMetricAt 1 g (d.x t) := h.metric.of_le (by decide)
lemma live.dx : HasDerivAt d.x (d.v t) t := Lives.deriv_pos h
lemma live.dU : HasDerivAt d.U (W g t (d.f t) (d.U t)) t := by
  have p := (Lives.deriv_Dflow h).clm_apply (hasDerivAt_const _ d.u)
  rw [map_zero, add_zero] at p
  exact p

lemma live.dJ : HasDerivAt d.J (Y (d.U t)) t := by
  rw [← (w_rule h.metric _).1]
  exact post h.dU X

lemma live.contR : ContinuousAt d.R t := by
  have cf : ContinuousAt d.f t := (Lives.deriv h).continuousAt
  exact (((contDiffAt_q (k := 1) h.metric).continuousAt_fderiv (by decide)).comp
    (f := fun s => (s, d.f s)) (continuousAt_id.prodMk cf)).clm_apply
        (continuousAt_const.prodMk h.dU.continuousAt)

variable [ConnectAPI]

lemma live.covV :
    (flat 4).HasCovWithinAt g d.x d.v (d.v t) (d.Q t • d.v t) univ t := by
  rw [Mfd.hasCov_flat_iff, sub_eq_add_neg, add_comm]
  exact ⟨h.dx.hasDerivWithinAt, (Lives.deriv_vec h).hasDerivWithinAt⟩

lemma live.covJ [CurvatureAPI] :
    (flat 4).HasCovWithinAt g d.x d.J (d.v t) (d.K t) univ t := by
  rw [Mfd.hasCov_flat_iff, h.metric₁.christApply_symm, K, B, x, v, J, add_sub_cancel_right]
  exact ⟨h.dx.hasDerivWithinAt, h.dJ.hasDerivWithinAt⟩

lemma live.covK :
    (flat 4).HasCovWithinAt g d.x d.K (d.v t)
      (riemannOp g (d.x t) (d.v t) (d.v t) (d.J t) +
        (d.Q t • d.K t + d.R t • d.v t)) univ t := by
  refine Mfd.hasCov_flat_iff.mpr ⟨h.dx.hasDerivWithinAt, HasDerivAt.hasDerivWithinAt ?_⟩
  unfold x v J Q K R
  rw [B_rhs h.metric]
  exact (post h.dU Y).add (dchrist h.metric h.dx h.dJ (Lives.deriv_vec h))

omit h in
def m (d : Ray g) (t) := bil (g (d.x t)) (d.v t) (d.J t)
omit h in
def n (d : Ray g) (t) := bil (g (d.x t)) (d.v t) (d.K t)

variable [CurvatureAPI]

lemma live.dm : HasDerivAt d.m (d.Q t * d.m t + d.n t) t := by
  have p := h.covV.hasDeriv_bil h.covJ (Mfd.isMetricAt_flat_iff.mpr h.metric₁)
  rw [bil_smul_left] at p
  exact p.hasDerivAt univ_mem

variable [AffAPI] (h0 : b g d.s d.z = 0)
include h0

lemma live.dn : HasDerivAt d.n (2 * d.Q t * d.n t) t := by
  have hv : bil (g (d.x t)) (d.v t) (d.v t) = 0 :=
    null (by rw [f, b_flow h, h0, zero_mul])
  have p := h.covV.hasDeriv_bil h.covK (Mfd.isMetricAt_flat_iff.mpr h.metric₁)
  rw [bil_smul_left, bil_add_right, bil_riemannOp, eq_zero_of_neg_eq
    (h.metric.riemannApply_skew_left ..).symm, zero_add, bil_add_right,
    bil_smul_right, bil_smul_right, hv, mul_zero, add_zero, ← two_mul, ← mul_assoc] at p
  exact p.hasDerivAt univ_mem

lemma live.n_eq : d.n t = d.T t ^ 2 * d.n d.s := by
  have c : d.n t / d.T t ^ 2 = d.n d.s / d.T d.s ^ 2 := by
    refine constancy (f := fun r => d.n r / d.T r ^ 2) ordConnected_uIcc
      (fun r hr => HasDerivAt.hasDerivWithinAt ?_) left_mem_uIcc right_mem_uIcc
    have g : d.live r := Lives.sub h hr
    have ht : HasDerivAt d.T (d.T r * d.Q r) r := theta_deriv g
    exact ((g.dn h0).div (ht.fun_pow 2)
      (pow_ne_zero _ (theta_pos ..).ne')).congr_deriv (by ring)
  rw [show d.T d.s = 1 from theta_refl .., one_pow, div_one] at c
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (theta_pos ..).ne')).mp c

lemma live.m_eq : d.m t = d.T t * (d.m d.s + aff g d.s d.z t * d.n d.s) := by
  let a := aff g d.s d.z
  let f r := d.m r / d.T r - a r * d.n d.s
  have c : f t = f d.s := by
    refine constancy ordConnected_uIcc
      (fun r hr => HasDerivAt.hasDerivWithinAt ?_) left_mem_uIcc right_mem_uIcc
    have g : d.live r := Lives.sub h hr
    have ht : HasDerivAt d.T (d.T r * d.Q r) r := theta_deriv g
    have ha : HasDerivAt a (d.T r) r := aff_deriv g
    have hn : d.T r ≠ 0 := (theta_pos ..).ne'
    exact ((g.dm.div ht hn).sub (ha.mul_const _)).congr_deriv (by
      rw [g.n_eq h0, sub_eq_zero, div_eq_iff (pow_ne_zero _ hn)]
      ring)

  unfold f at c
  rw [show d.T d.s = 1 from theta_refl .., show a d.s = 0 from aff_refl .., div_one,
    zero_mul, sub_zero, sub_eq_iff_eq_add] at c
  rw [mul_comm]
  exact (div_eq_iff (theta_pos ..).ne').mp c

omit [CurvatureAPI] [AffAPI] h0 in
lemma live.normal :
    Slope.normal g t (d.f t) (d.U t) = (d.m t, -2 * d.n t) :=
  normal_eq h.metric₁ _

lemma live.flow_normal :
    Slope.normal g t (d.f t) (d.U t) =
      (d.T t * ((Slope.normal g d.s d.z d.u).1 -
        aff g d.s d.z t * (Slope.normal g d.s d.z d.u).2 / 2),
      d.T t ^ 2 * (Slope.normal g d.s d.z d.u).2) := by
  have g : d.live d.s := Lives.sub h left_mem_uIcc
  have e := g.normal
  rw [show d.f d.s = d.z from flow_self .., U, Dflow_self,
    ContinuousLinearMap.id_apply] at e
  rw [h.normal, h.m_eq h0, h.n_eq h0, e]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

end Ray

public theorem makeContact [ConnectAPI] [CurvatureAPI] [AffAPI] : ContactAPI where
  normal_surj := surj
  normal_window := normal_window
  tendsto_normal hg ht hz := tendsto_normal hg ht hz
  normal_Dflow {_ s z _} h h0 u := Ray.live.flow_normal (d := ⟨s, z, u⟩) h h0
  exists_contact_tendsto hg h0 ht hz hu :=
    tendsto_ker (tendsto_normal hg ht hz) (surj hg.metric h0) hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Screen.Bridge.makeContact
end

/-! ## Endpoint size in windows

We measure contact variations by screen size (`sizeAt`). On contact, size is
nondegenerate (`sizeAt_pos`), uniformly equivalent to the ordinary norm in
normalized windows (`equivalent`) by continuity and compactness. And
`sizeAt_window` records the scalar scale change.
-/

def sizeAt (g : V 4 → Mat 4 4) (t : ℝ) (z : Z) (s : ℝ) (u : Z) :=
  size (g (pos t z)) s (X u, B g t z u)

lemma sizeAt_smul (u : Z) (r : ℝ) :
    sizeAt g t z s (r • u) = |r| * sizeAt g t z s u := by
  unfold sizeAt B
  rw [← size_smul, map_smul, map_smul, christApply_smul_left, ← smul_add]
  rfl

lemma sizeAt_window {a L} (hl : 0 < L) (u : Z) :
    sizeAt g (a + t) z s u = L * sizeAt (window g a L) t z s u := by
  unfold sizeAt size
  rw [B_window hl.ne', bil_window, bil_window, mul_left_comm (s ^ 2), ← mul_add,
    Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv,
    Real.sqrt_sq hl.le, mul_inv_cancel_left₀ hl.ne']

lemma horizontal_zero {x : V 3} (h : ∃ r : ℝ, horizontal x = r • vec z) : x = 0 := by
  obtain ⟨r, hr⟩ := h
  have hz : 0 = r := (congrFun hr 0).trans (by simp [vec_zero])
  rw [← hz, zero_smul] at hr
  exact (sp_tx 0 x).symm.trans ((congrArg sp hr).trans sp_zero)

section
variable [Slope.API] [ConnectAPI]

lemma contact_iff (hg : IsMetricAt 1 g (pos t z)) (u : Z) :
    u ∈ contact g t z ↔ Normal (g (pos t z)) (vec z) (X u, B g t z u) := by
  rw [mem_contact_iff_normal, normal_eq hg, Prod.mk_eq_zero, mul_eq_zero,
    or_iff_right (by norm_num : (-2 : ℝ) ≠ 0)]
  rfl

lemma sizeAt_pos (hg : IsMetricAt 1 g (pos t z)) (h0 : b g t z = 0)
    (hl : Lorentz (g (pos t z))) (hs : 0 < s) {u : Z}
    (hu : u ∈ contact g t z) (hn : u ≠ 0) :
    0 < sizeAt g t z s u := by
  have hv := (null h0).le
  have vn : vec z ≠ 0 := fun h => one_ne_zero ((vec_zero z).symm.trans (congrFun h 0))
  obtain ⟨hx, hy⟩ := (contact_iff hg _).mp hu
  have ax := hl.perp_nonneg' hv vn hx
  have ay := mul_nonneg (sq_nonneg s) (hl.perp_nonneg' hv vn hy)
  apply Real.sqrt_pos.mpr
  refine lt_of_le_of_ne (add_nonneg ax ay) fun e => ?_
  obtain ⟨x0, y0⟩ := (add_eq_zero_iff_of_nonneg ax ay).mp e.symm
  have hu : u.1 = 0 := horizontal_zero (hl.collinear hv vn x0.le hx)
  have ex : X u = 0 := (congrArg horizontal hu).trans (map_zero _)
  have ey := hl.collinear hv vn ((mul_eq_zero.mp y0).resolve_left (pow_ne_zero _ hs.ne')).le hy
  have hv : u.2 = 0 := by
    simp only [B, ex, christApply_zero_left, add_zero] at ey
    exact horizontal_zero ey
  exact hn (Prod.ext hu hv)

open scoped Topology

omit [Slope.API] [ConnectAPI] in
lemma tube {ι A : Type} [TopologicalSpace A] {l : Filter ι}
    {S : Set A} (c : IsCompact S) {P : ι → A → Prop}
    (h : ∀ a ∈ S, ∀ᶠ p in l ×ˢ 𝓝 a, P p.1 p.2) :
    ∀ᶠ i in l, ∀ a ∈ S, P i a := by
  obtain ⟨s, hs, t, ht, e⟩ := mem_prod_iff.mp (c.mem_prod_nhdsSet_of_forall h)
  filter_upwards [hs] with i hi a ha
  exact e (show (i, a) ∈ s ×ˢ t from ⟨hi, subset_of_mem_nhdsSet ht ha⟩)

section
variable {ι : Type} {l : Filter ι} {ti : ι → ℝ} {zi : ι → Z}
    {f : ι → V 4 → Mat 4 4}
    (hg : TendsMetricAt 1 l f g (pos t z)) (h0 : b g t z = 0)
    (hl : Lorentz (g (pos t z)))
    (ht : Tendsto ti l (𝓝 t)) (hz : Tendsto zi l (𝓝 z))
include hg h0 hl ht hz

lemma ev_size {si : ι → ℝ} {ui : ι → Z} {u : Z} {c : ι → ℝ}
    (hs : Tendsto si l (𝓝 s)) (hs0 : 0 < s)
    (hu : Tendsto ui l (𝓝 u)) (hn : u ≠ 0) (hc : Tendsto c l atTop) :
    ∀ᶠ i in l, ui i ∈ contact (f i) (ti i) (zi i) →
      sizeAt (f i) (ti i) (zi i) (si i) (ui i) ≤ c i ∧
      1 ≤ c i * sizeAt (f i) (ti i) (zi i) (si i) (ui i) := by
  by_cases h : u ∈ contact g t z
  · have hm := hg.tends.tendsto_apply (tendsto_pos ht hz)
    have hv : Tendsto (fun i => sizeAt (f i) (ti i) (zi i) (si i) (ui i)) l
        (𝓝 (sizeAt g t z s u)) := by
      have hx := (X.continuous.tendsto u).comp hu
      have hy := tendsto_B hg ht hz hu
      exact ((hm.bil hx hx).add ((hs.pow 2).mul (hm.bil hy hy))).sqrt

    have k := hc.atTop_mul_pos (sizeAt_pos hg.metric h0 hl hs0 h hn) hv
    obtain ⟨d, hd⟩ := exists_gt (sizeAt g t z s u)
    filter_upwards [hv.eventually (gt_mem_nhds hd), hc.eventually (eventually_ge_atTop d),
      k.eventually (eventually_ge_atTop 1)] with i hx hy hk _
    exact ⟨le_trans (le_of_lt hx) hy, hk⟩
  · have c : Continuous (fun p : (Z →L[ℝ] ℝ × ℝ) × Z => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hh := (c.tendsto _).comp ((tendsto_normal hg ht hz).prodMk_nhds hu)
    filter_upwards [hh.eventually_ne (show normal g t z u ≠ 0 from h)] with i hi h
    exact (hi h).elim

lemma equivalent {lo hi : ℝ} (hp : 0 < lo) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ s ∈ Icc lo hi, ∀ u ∈ contact (f i) (ti i) (zi i),
      sizeAt (f i) (ti i) (zi i) s u ≤ c * ‖u‖ ∧
      ‖u‖ ≤ c * sizeAt (f i) (ti i) (zi i) s u := by
  have k : ∀ᶠ p : ℝ × ι in atTop ×ˢ l,
      ∀ x ∈ Icc lo hi ×ˢ Metric.sphere (0 : Z) 1,
        x.2 ∈ contact (f p.2) (ti p.2) (zi p.2) →
          sizeAt (f p.2) (ti p.2) (zi p.2) x.1 x.2 ≤ p.1 ∧
          1 ≤ p.1 * sizeAt (f p.2) (ti p.2) (zi p.2) x.1 x.2 := by
    refine tube (isCompact_Icc.prod (isCompact_sphere ..)) (fun x hx => ?_)
    have proj : Tendsto (fun a => a.1.2) (((atTop (α := ℝ)) ×ˢ l) ×ˢ 𝓝 x) l :=
      tendsto_snd.comp tendsto_fst
    have pq : Tendsto (fun a => a.2) (((atTop (α := ℝ)) ×ˢ l) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    nth_rw 2 [nhds_prod_eq] at pq
    exact ev_size (hg.reindex proj) h0 hl (ht.comp proj) (hz.comp proj) pq.fst
      (hp.trans_le hx.1.1) pq.snd (Metric.ne_of_mem_sphere hx.2 (by simp))
      (tendsto_fst.comp tendsto_fst)
  obtain ⟨c, hc, k⟩ := ((eventually_gt_atTop 0).and k.curry).exists
  refine ⟨c, hc, k.mono fun i h s hs u hu => ?_⟩
  by_cases hn : u = 0
  · have e := sizeAt_smul (g := f i) (t := ti i) (z := zi i) (s := s) u 0
    rw [zero_smul, abs_zero, zero_mul] at e
    rw [hn, e, norm_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hp := norm_pos_iff.mpr hn
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ Metric.sphere (0 : Z) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨h₁, h₂⟩ := h (s, v) ⟨hs, hv⟩ ((contact ..).smul_mem _ hu)
  have e := sizeAt_smul (g := f i) (t := ti i) (z := zi i) (s := s) v ‖u‖
  rw [smul_inv_smul₀ hp.ne', abs_of_pos hp] at e
  rw [e]
  constructor
  · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left h₁ hp.le
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right hp.le h₂

end

end

/-! ## Comparison with affine-parametrized Jacobi fields

`Trail` is a screen path with a start marked, of positive coordinate velocity.
For any variation of slope data at the start we now reparametrize `Ray` objects
by affine time. In particular `K` is rescaled by coordinate speed. Now `covK`
is exactly the Jacobi RHS plus longitudinal forcing. So we can correct to
a true Jacobi field by a longitudinal addition, just by integrating (`jac`).
This identifies contact transfer with screen transfer. In particular we
identify `jacNorm` with the operator norm using endpoint sizes (`N_le`,
`exists_N`: every screen solution has a contact representative by uniqueness,
cf. `IsJacPair.same`). Now apply size equivalence at both ends.
-/

structure Trail (g : V 4 → Mat 4 4) where
  γ : ℝ → Tangent (flat 4)
  I : Set ℝ
  a : ℝ
  path : (Lor.ofSlice g).ScreenPath γ I
  pos : ∀ t ∈ I, 0 < (γ t).vec 0
  ha : a ∈ I

namespace Trail

variable (p : Trail g)
def x (t : ℝ) : V 4 := (p.γ t).base
def v (t) := (p.γ t).vec
def k (t) := p.v t 0
def T (t) := p.x t 0
def Zt (t) := state (p.x t) (p.v t)
def ray (u : Z) : Ray g := ⟨p.T p.a, p.Zt p.a, u⟩
def D (t) := Dflow g (p.T p.a) (p.Zt p.a) (p.T t)

lemma met (ht : t ∈ p.I) : IsMetricAt 1 g (p.x t) :=
  (Mfd.isMetricAt_flat_iff.mp (p.path.metric ht)).of_le (by decide)

lemma null (ht : t ∈ p.I) : bil (g (p.x t)) (p.v t) (p.v t) = 0 := p.path.null t ht

lemma kp (ht : t ∈ p.I) : 0 < p.k t := p.pos t ht

lemma geo [ConnectAPI] : Geo g p.x p.v p.I := by
  intro t ht
  have h := Mfd.hasCov_flat_iff.mp (p.path.geo _ ht)
  rw [zero_sub] at h
  exact ⟨Mfd.isMetricAt_flat_iff.mp (p.path.metric ht), h⟩

variable [Slope.GeoAPI]

lemma xz (t) : Slope.pos (p.T t) (p.Zt t) = p.x t := pos_state ..

lemma vz (ht : t ∈ p.I) : p.k t • vec (p.Zt t) = p.v t := by
  have h : p.v t 0 ≠ 0 := (p.kp ht).ne'
  rw [Zt, k, vec_state _ h, smul_inv_smul₀ h]

lemma b0 (ht : t ∈ p.I) : b g (p.T t) (p.Zt t) = 0 := by
  have h := p.null ht
  rw [← p.vz ht, bil_smul_left, bil_smul_right, ← mul_assoc] at h
  rw [b, p.xz, neg_eq_zero]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (p.kp ht).ne' (p.kp ht).ne')

variable [ConnectAPI]

lemma slope (ht : t ∈ p.I) :
    Lives g (p.T p.a) (p.Zt p.a) (p.T t) ∧
    flow g (p.T p.a) (p.Zt p.a) (p.T t) = p.Zt t := by
  have hsub := p.path.ord.uIcc_subset p.ha ht
  have h := p.geo.toSlope hsub fun _ hr => p.kp (hsub hr)
  exact ⟨h.1, h.2.1⟩

variable (u : Z)

lemma live (ht : t ∈ p.I) : (p.ray u).live (p.T t) := (p.slope ht).1
lemma flow (ht : t ∈ p.I) : (p.ray u).f (p.T t) = p.Zt t := (p.slope ht).2
lemma xx (ht : t ∈ p.I) : (p.ray u).x (p.T t) = p.x t := by rw [Ray.x, p.flow u ht, p.xz]
lemma vv (ht : t ∈ p.I) : p.k t • (p.ray u).v (p.T t) = p.v t := by
  rw [Ray.v, p.flow u ht, p.vz ht]

omit [Slope.GeoAPI] in
lemma dT (ht : t ∈ p.I) : HasDerivWithinAt p.T (p.k t) p.I t :=
  hasDerivWithinAt_pi.mp (p.geo t ht).2.1 0

lemma dk (ht : t ∈ p.I) :
    HasDerivWithinAt p.k (-(p.k t * (p.k t * (p.ray u).Q (p.T t)))) p.I t := by
  have h := hasDerivWithinAt_pi.mp (p.geo t ht).2.2 0
  rw [← p.xx u ht, ← p.vv u ht, christApply_smul_left, christApply_smul_right] at h
  exact h

lemma cov (ht : t ∈ p.I) {v' : ℝ → V 4} {w}
    (h : (flat 4).HasCovWithinAt g (p.ray u).x v' ((p.ray u).v (p.T t)) w univ (p.T t)) :
    (flat 4).HasCovWithinAt g p.x (v' ∘ p.T) (p.v t) (p.k t • w) p.I t := by
  rw [← p.vv u ht]
  exact (h.comp (p.dT ht) (mapsTo_univ ..)).congr (fun _ ht => (p.xx u ht).symm)
    (fun _ _ => rfl) ht

def J (t) := (p.ray u).J (p.T t)
def K (t) := p.k t • (p.ray u).K (p.T t)
def F (t) := p.k t * (p.ray u).R (p.T t)

variable [Slope.API]

lemma covJ [CurvatureAPI] (ht : t ∈ p.I) :
    (flat 4).HasCovWithinAt g p.x (p.J u) (p.v t) (p.K u t) p.I t :=
  p.cov u ht (p.live u ht).covJ

lemma covK (ht : t ∈ p.I) :
    (flat 4).HasCovWithinAt g p.x (p.K u) (p.v t)
      (riemannOp g (p.x t) (p.v t) (p.v t) (p.J u t) + p.F u t • p.v t) p.I t := by
  have h := (p.cov u ht (p.live u ht).covK).smul (p.dk u ht)
  rw [smul_add, smul_add, smul_add, smul_add, neg_smul, mul_smul, mul_smul,
    Function.comp_apply, add_left_comm, neg_add_cancel_left] at h
  -- rewrite selectively v
  have eq : riemannOp g (p.x t) (p.v t) (p.v t) (p.J u t) + p.F u t • p.v t =
      p.k t • p.k t • riemannOp g ((p.ray u).x (p.T t)) ((p.ray u).v (p.T t))
        ((p.ray u).v (p.T t)) (p.J u t) +
      p.k t • p.k t • (p.ray u).R (p.T t) • (p.ray u).v (p.T t) := by
    rw [← p.vv u ht, ← p.xx u ht, riemannOp_linear1.map_smul, riemannOp_linear2.map_smul,
      F, mul_smul, smul_comm ((p.ray u).R _)]
  rw [eq]
  exact h

omit [Slope.GeoAPI] [Slope.API] in
lemma cov_v (ht : t ∈ p.I) {c : ℝ → ℝ} {d}
    (hc : HasDerivWithinAt c d p.I t) :
    (flat 4).HasCovWithinAt g p.x (fun t => c t • p.v t) (p.v t) (d • p.v t) p.I t := by
  have h := (p.path.geo _ ht).smul hc
  rw [smul_zero, add_zero] at h
  exact h

omit [Slope.GeoAPI] [ConnectAPI] [Slope.API] in
lemma prim {f} (hf : ContinuousOn f p.I) :
    ∃ c : ℝ → ℝ, ∀ t ∈ p.I, HasDerivWithinAt c (f t) p.I t := by
  obtain ⟨c, -, h⟩ := exists_linear_ode p.path.ord.isPreconnected
    (A := fun _ => 0) continuousOn_const hf p.ha 0
  refine ⟨c, fun t ht => ?_⟩
  have e := h t ht
  rw [zero_apply, zero_add] at e
  exact e

lemma jac [CurvatureAPI] :
    ∃ w, (Lor.ofSlice g).IsJacPair p.γ p.I w ∧
      ∀ t ∈ p.I, Same (p.v t) (w t) (p.J u t, p.K u t) := by
  have cf : ContinuousOn (p.F u) p.I := fun t ht =>
    (p.dk u ht).continuousWithinAt.mul
      ((p.live u ht).contR.comp_continuousWithinAt (p.dT ht).continuousWithinAt)
  obtain ⟨d, hd⟩ := p.prim cf.neg
  obtain ⟨c, hc⟩ := p.prim (fun t ht => (hd t ht).continuousWithinAt)
  refine ⟨fun t => (p.J u t + c t • p.v t, p.K u t + d t • p.v t),
    fun t ht => ⟨(p.covJ u ht).add (p.cov_v ht (hc t ht)), ?_⟩,
    fun t _ => ⟨c t, d t, rfl⟩⟩
  have h := (p.covK u ht).add (p.cov_v ht (hd t ht))
  rw [Pi.neg_apply, neg_smul, add_neg_cancel_right] at h
  rw [Mfd.riemannOp_flat]
  change (flat 4).HasCovWithinAt g p.x _ (p.v t)
    (riemannOp g (p.x t) (p.v t) (p.v t) (p.J u t + c t • p.v t)) p.I t
  have hz : riemannOp g (p.x t) (p.v t) (p.v t) (p.v t) = 0 := by
    rw [curvature, sub_self, zero_add, sub_self]
  rw [riemannOp_linear3.map_add, riemannOp_linear3.map_smul, hz, smul_zero, add_zero]
  exact h

def pair (t) (u : Z) :=
  (X u, p.k t • B g (p.T t) (p.Zt t) u)

def N (t s) := sizeAt g (p.T t) (p.Zt t) (s * p.k t)
def E (t) := contact g (p.T t) (p.Zt t)

lemma normal_pair (ht : t ∈ p.I) :
    Normal (g (p.x t)) (p.v t) (p.pair t u) ↔ u ∈ p.E t := by
  have hk := (p.kp ht).ne'
  rw [E, contact_iff (by rw [p.xz]; exact p.met ht), Normal, pair, ← p.vz ht, p.xz]
  simp only [bil_smul_left, bil_smul_right, mul_eq_zero, hk, false_or]
  rfl

omit [ConnectAPI] [Slope.API] in
lemma size_pair (t s) : size (g (p.x t)) s (p.pair t u) = p.N t s u := by
  simp only [pair, size, N, sizeAt, p.xz, mul_pow, bil_smul_left, bil_smul_right]
  rw [mul_assoc, pow_two (p.k t), mul_assoc]

omit [Slope.API] in
lemma pair_eq (ht : t ∈ p.I) : (p.J u t, p.K u t) = p.pair t (p.D t u) := by
  rw [K, Ray.K, p.flow u ht]
  rfl

omit [ConnectAPI] [Slope.API] in
lemma project_pair (ht : t ∈ p.I) (w : V 4 × V 4) :
    ∃ u, Same (p.v t) w (p.pair t u) := by
  obtain ⟨u, a, b, hx, hy⟩ := Bridge.project_pair g (p.T t) (p.Zt t) w.1 ((p.k t)⁻¹ • w.2)
  have hk := (p.kp ht).ne'
  refine ⟨u, a * (p.k t)⁻¹, b, ?_⟩
  rw [← p.vz ht, mul_smul, inv_smul_smul₀ hk]
  refine Prod.ext hx ?_
  have h := congrArg (p.k t • ·) hy
  rw [smul_inv_smul₀ hk, smul_add, smul_comm _ b] at h
  exact h

omit [Slope.GeoAPI] [ConnectAPI] [Slope.API] in
lemma D_self : p.D p.a u = u := by rw [D, Dflow_self]; rfl

variable [ContactAPI]

omit [Slope.API] in
lemma mapE (ht : t ∈ p.I) {u : Z} (hu : u ∈ p.E p.a) :
    p.D t u ∈ p.E t := by
  rw [E, ← (p.slope ht).2]
  exact (p.slope ht).1.Dflow_contact (p.b0 p.ha) hu

lemma size_same (ht : t ∈ p.I) {u : Z} (hu : u ∈ p.E p.a) {w}
    (h : Same (p.v t) w (p.pair t (p.D t u))) (s : ℝ) :
    size ((Lor.ofSlice g).mat (p.γ t).base) s w = p.N t s (p.D t u) :=
  (h.size_eq (p.met ht).isSymm (p.null ht)
    ((p.normal_pair _ ht).mpr (p.mapE ht hu)) s).trans (p.size_pair _ t s)

def normJ (t s) := (Lor.ofSlice g).jacNorm p.γ p.a t s
def normC (t) := contactNorm g (p.T p.a) (p.Zt p.a) (p.T t)

variable [CurvatureAPI]

omit [ContactAPI] in
lemma lift :
    ∃ w, (Lor.ofSlice g).IsJacPair p.γ p.I w ∧
      ∀ t ∈ p.I, Same (p.v t) (w t) (p.pair t (p.D t u)) := by
  obtain ⟨w, hw, e⟩ := p.jac u
  exact ⟨w, hw, fun t ht => p.pair_eq u ht ▸ e t ht⟩

lemma N_le (ht : t ∈ p.I) {u : Z} (hu : u ∈ p.E p.a) (s : ℝ) :
    p.N t s (p.D t u) ≤ p.normJ t s * p.N p.a 1 u := by
  obtain ⟨w, hw, e⟩ := p.lift u
  have h := p.path.size_le p.ha ht s hw ((e _ p.ha).normal (p.null p.ha)
    ((p.normal_pair _ p.ha).mpr (p.mapE p.ha hu)))
  rw [p.size_same ht hu (e _ ht), p.size_same p.ha hu (e _ p.ha), p.D_self] at h
  exact h

lemma exists_N (ht : t ∈ p.I) (s : ℝ) :
    ∃ u ∈ p.E p.a, p.N p.a 1 u ≤ 1 ∧ p.N t s (p.D t u) = p.normJ t s := by
  obtain ⟨w, hw, hn, ha, hb⟩ := (p.path.isGreatest p.ha ht s).1
  obtain ⟨u, h⟩ := p.project_pair p.ha (w p.a)
  have hu := (p.normal_pair _ p.ha).mp (h.symm.normal (p.null p.ha) hn)
  obtain ⟨w', hw', e⟩ := p.lift u
  rw [← p.D_self u] at h
  have he := hw.same hw' p.path p.ha (h.trans (e _ p.ha).symm) ht
  rw [p.size_same p.ha hu h, p.D_self] at ha
  rw [p.size_same ht hu (he.trans (e _ ht))] at hb
  exact ⟨u, hu, ha, hb⟩

def Bound (t s L c : ℝ) : Prop :=
  ∀ u ∈ p.E t, p.N t s u ≤ L * (c * ‖u‖) ∧ L * ‖u‖ ≤ c * p.N t s u

lemma compare (ht : t ∈ p.I) {L c d : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hd : 0 < d) (ha : p.Bound p.a 1 1 c) (hb : p.Bound t s L d) :
    |Real.log (p.normJ t s) - (Real.log L + Real.log (p.normC t))| ≤ Real.log (c * d) := by
  have hj : 0 < p.normJ t s := p.path.jacNorm_pos' p.ha ht s
  have hk : 0 < p.normC t := (p.slope ht).1.contactNorm_pos (p.b0 p.ha)
  have hk' := mul_pos hL hk
  have h := mul_pos hc hd
  rw [← Real.log_mul hL.ne' hk.ne', abs_sub_le_iff, sub_le_iff_le_add,
    sub_le_iff_le_add, ← Real.log_mul h.ne' hk'.ne', ← Real.log_mul h.ne' hj.ne']
  simp only [Bound, one_mul] at ha
  refine ⟨Real.log_le_log hj ?_, Real.log_le_log hk' ?_⟩
  · obtain ⟨u, hu, h₁, h₂⟩ := p.exists_N ht s
    have hn : ‖u‖ ≤ c := (ha _ hu).2.trans (mul_le_of_le_one_right hc.le h₁)
    rw [← h₂]
    refine (hb _ (p.mapE ht hu)).1.trans ?_
    have e : ‖p.D t u‖ ≤ p.normC t * c :=
      (norm_Dflow_le hu).trans (mul_le_mul_of_nonneg_left hn hk.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hd.le) hL.le).trans_eq (by ac_rfl)
  · rw [mul_comm L, ← le_div_iff₀ hL]
    refine contactNorm_le (div_nonneg (mul_pos h hj).le hL.le) (fun u hu => ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm _ L]
    refine (hb _ (p.mapE ht hu)).2.trans ?_
    have e := (p.N_le ht hu s).trans (mul_le_mul_of_nonneg_left (ha _ hu).1 hj.le)
    exact (mul_le_mul_of_nonneg_left e hd.le).trans_eq (by ac_rfl)

omit [ContactAPI] [CurvatureAPI] in
lemma bound (ht : t ∈ p.I) : ∃ c, 0 < c ∧ p.Bound t 1 1 c := by
  have hg : IsMetricAt 1 g (Slope.pos (p.T t) (p.Zt t)) := p.xz t ▸ p.met ht
  obtain ⟨c, hc, h⟩ := equivalent (l := pure ()) hg.tendsMetricAt (p.b0 ht)
    (by rw [p.xz]; exact (p.path.good ht).toLorentz) tendsto_const_nhds tendsto_const_nhds
    (hi := p.k t) (p.kp ht)
  refine ⟨c, hc, ?_⟩
  simp only [Bound, N, one_mul]
  exact (eventually_pure.mp h) (p.k t) ⟨le_rfl, le_rfl⟩

omit [Slope.GeoAPI] [Slope.API] [ConnectAPI] [CurvatureAPI] in
lemma bound_window {a f L d : ℝ} (hp : 0 < L) (he : p.T t = a + f)
    (h : ∀ u ∈ contact (window g a L) f (p.Zt t),
      sizeAt (window g a L) f (p.Zt t) (s * p.k t) u ≤ d * ‖u‖ ∧
      ‖u‖ ≤ d * sizeAt (window g a L) f (p.Zt t) (s * p.k t) u) :
    p.Bound t s L d := by
  unfold Bound E N
  rw [he, ← contact_window hp.ne']
  intro u hu
  rw [sizeAt_window hp, mul_left_comm d L]
  exact ⟨mul_le_mul_of_nonneg_left (h u hu).1 hp.le,
    mul_le_mul_of_nonneg_left (h u hu).2 hp.le⟩

end Trail

public theorem makeComparison [Slope.API] [Slope.GeoAPI] [ConnectAPI]
    [CurvatureAPI] [ContactAPI] : Comparison where
  log_jacNorm {g γ I a} h hv ha {ι l b s L shift frac f u z} hb hp he ht hz hf hl hs := by
    rcases l.eq_or_neBot with rfl | hn
    · exact ⟨0, eventually_bot⟩
    let p : Trail g := ⟨γ, I, a, h, hv, ha⟩
    change Tendsto (fun i => p.Zt (b i)) l (𝓝 z) at hz
    have h0 : Slope.b f u z = 0 := by
      have hv := tendsto_vec hz
      have hm := hf.tends.tendsto_apply (tendsto_pos ht hz)
      refine tendsto_nhds_unique_of_eventuallyEq (hm.bil hv hv).neg tendsto_const_nhds ?_
      filter_upwards [hb, he] with i hi he
      change p.T (b i) = _ at he
      change Slope.b _ _ _ = 0
      rw [b_window, ← he, p.b0 hi, mul_zero]
    obtain ⟨k, hk, hs⟩ := hs
    obtain ⟨d, hd, h⟩ := equivalent hf h0 hl ht hz (hi := k) (inv_pos.mpr hk)
    obtain ⟨c, hc, ha⟩ := p.bound p.ha
    refine ⟨Real.log (c * d), ?_⟩
    filter_upwards [hb, hp, he, hs, h] with i hb hp he hs h
    exact p.compare hb hp hc hd ha (p.bound_window hp he (h _ hs))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Screen.Bridge.makeComparison

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Screen.Bridge
