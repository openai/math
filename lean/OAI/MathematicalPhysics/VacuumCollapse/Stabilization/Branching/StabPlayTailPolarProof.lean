module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.StabPlayTailPolarity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# From half transport to polarization with phase

The pointwise half-transport calculus (`RateAPI`) uses the physical
polarization projection `proj2`, and a flux rate. We apply it to the
phase rate. This gives propagation laws for TT and the Lorenz constraint.
Also works to first order: here the eikonal equation is only required
to first order in the sense of `Teq`, and we propagate an actual
variation of the polarization law, without needing a manifold of
exact solutions.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
namespace EAlg.Reduced.Polar
open SmoothBranching SmoothBranching.EAlg

open _root_.Matrix hiding mul_inv_rev
open _root_.Set _root_.Filter Function Real SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "N" => Mat 10 10
local notation "Z" => Param × Jet2 G

/-! ## Expansion of the phase rate -/

def first (z : Z) := (z.1, z.2.1)

def p (z : Z) (k : X) : ℝ := (psym z.2.1.1 *ᵥ k) 0

def expand (z : Z) (ξ : Cov) :=
  boxJet (psym z.2.1.1) ξ.2 + rayDiv (first z) ⬝ᵥ ξ.1

variable {z : Z} {ξ : Cov}

lemma lin_a (z : Z) : (form.lin z).a = psym z.2.1.1 := rfl

lemma lin_b (z : Z) : (form.lin z).b = form.linB (first z) := rfl

lemma sym (u : G) : (psym u).IsSymm := (isSymm_mat _).inv.smul _

lemma vec (z : Z) (k : X) : (form.lin z).vec k = (-2:ℝ) • (psym z.2.1.1 *ᵥ k) :=
  LC.vec_eq _ (sym _) _

lemma tc (z : Z) (k : X) : (form.lin z).tc k = -2 * p z k := congrFun (vec z k) _

lemma vel_eq (z : Z) (k : X) :
    (form.lin z).vel k = (p z k)⁻¹ • (psym z.2.1.1 *ᵥ k) := by
  rw [LC.vel, tc, vec, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]

lemma vel (h : Good z.2.1.1) (k : X) :
    (form.lin z).vel k = rayVel (body z.2.1.1) k := by
  rw [vel_eq, p, psym_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ (inv_ne_zero h.den_pos.ne'), mul_one]
  rfl

lemma rate (z : Z) (ξ : Cov) :
    (form.lin z).phaseRate ξ =
      rayGen (first z) ξ.1 - (expand z ξ / (2 * p z ξ.1)) • (1 : N) := by
  rw [LC.phaseRate, LC.phasePot, tc, lin_a, lin_b, rayGen, LC.rate, expand,
    neg_mul, inv_neg, div_eq_inv_mul, mul_smul]
  change _ = (2 * p z ξ.1)⁻¹ • _ - _
  rw [← smul_sub, neg_smul, ← smul_neg]
  congr 1
  rw [add_smul]
  abel

lemma current {u : G} (h : Good u) (k : X) :
    ttCurrent u k = -(flux u)^2 • (psym u *ᵥ k) := by
  have v : √|(decode u).det| = (Real.exp (2*size u))^2 * dvol (body u) := by
    rw [← dvol_smul]
    simp only [dvol, map_smul, decode]
  rw [ttCurrent, v, decode, mat_inv_real_smul, smul_mulVec, ← neg_smul, smul_smul,
    psym_mulVec, smul_smul]
  change _ • rayVec _ k = _ • rayVec _ k
  congr 1
  rw [flux, mul_pow, sq_sqrt (mul_pos h.den_pos (dvol_pos h.det_ne)).le, two_mul, Real.exp_add]
  field_simp [h.den_pos.ne']

lemma current_cd {u : G} (h : Good u) (k : X) :
    ContDiffAt ℝ ∞ (uncurry ttCurrent) (u, k) := by
  refine (((flux_cd contDiffAt_fst h).pow 2).neg.smul
    ((psym_cd contDiffAt_fst h).matrix_mulVec contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (isOpen_good.mem_nhds h)]
    with y hy using current hy _

lemma d_current {u : G} (h : Good u) (k : X) (v : G) (l : X) :
    fderiv ℝ (uncurry ttCurrent) (u,k) (v,l) =
      (-(2 * flux u * fderiv ℝ flux u v)) • (psym u *ᵥ k) +
      -(flux u)^2 • (fderiv ℝ psym u v *ᵥ k + psym u *ᵥ l) := by
  have d := Varies.line (u,k) (v,l)
  have dp := (d.fst.map ((psym_cd contDiffAt_id h).differentiableAt one_ne_zero)).mv d.snd
  have dv := d.fst.map ((flux_cd contDiffAt_id h).differentiableAt one_ne_zero)
  have ds : Varies (fun t => -(flux (u + t • v))^2) (-(flux u)^2)
      (-(2 * flux u * fderiv ℝ flux u v)) := by
    refine ⟨by simp, ?_⟩
    simpa using! (dv.deriv.pow 2).neg
  refine (d.map ((current_cd h k).differentiableAt (by decide))).unique
    ((ds.smul dp).congr ?_)
  filter_upwards [d.fst.tendsto.eventually (isOpen_good.mem_nhds h)]
    with t ht using (current ht _).symm

lemma expand_eq (z : Z) (ξ : Cov) :
    ∑ i, (fderiv ℝ psym z.2.1.1 (z.2.1.2 i) *ᵥ ξ.1 + psym z.2.1.1 *ᵥ ξ.2 i) i =
      expand z ξ := by
  simp only [expand, rayDiv, rayDA, first, Pi.add_apply, mulVec, dotProduct,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, add_comm]
  rfl

lemma pVel (h : Good z.2.1.1) {k : X} (hp : p z k ≠ 0) :
    psym z.2.1.1 *ᵥ k = p z k • rayVel (body z.2.1.1) k := by
  rw [← vel h, vel_eq, smul_inv_smul₀ hp]

lemma ttRate_eq (h : Good z.2.1.1) (hp : p z ξ.1 ≠ 0) :
    ttRate z ξ = -2 * drift (first z) ξ.1 - expand z ξ / p z ξ.1 := by
  let u := z.2.1.1
  have e :
      ∑ i, -(2 * flux u * fderiv ℝ flux u (z.2.1.2 i)) * (psym u *ᵥ ξ.1) i =
      -(2 * flux u * p z ξ.1) * fderiv ℝ flux u (rayDU (first z) ξ.1) := by
    dsimp only [u]
    simp only [pVel h hp, rayDU, first, map_sum, Finset.mul_sum, map_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only [ttRate, drift, first]
  simp only [current h, d_current h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  dsimp only [u] at e
  have ee := expand_eq z ξ
  simp only [Pi.add_apply] at ee
  rw [e, ← Finset.mul_sum, ee, dotProduct_smul,
    ← p, pVel h hp, dotProduct_smul, dotProduct_comm]
  simp only [first, smul_eq_mul]
  field_simp [(flux_pos h).ne']
  ring

lemma null_of {u : G} {k : X} (h : Good u) (hne : k ≠ 0)
    (he : bil (psym u) k k = 0) : RayNull u k := by
  refine ⟨h, hne, ?_⟩
  rw [bil, psym_mulVec, dotProduct_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero h.den_pos.ne')

lemma nonzero (h : RayNull z.2.1.1 ξ.1) :
    ttCurrent z.2.1.1 ξ.1 0 ≠ 0 := by
  rw [current h.good, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (flux_pos h.good).ne')) h.time

private lemma shift {Q S dQ dS A : N} {v : ℝ}
    (hQ : Q * Q = Q)
    (hl : (dQ + Q * A) * (1 - Q) = 0)
    (hs : (1 - Q)ᵀ * (dS + Aᵀ * S + S * A + (2*v) • S) * (1 - Q) = 0)
    (b p : ℝ) : PolarLaw Q S dQ dS (A - (b / (2*p)) • 1) (-2*v - b/p) := by
  constructor
  · rw [Matrix.mul_sub Q, ← add_sub_assoc, Matrix.sub_mul, hl, Matrix.mul_smul,
      mul_one, Matrix.smul_mul, Matrix.mul_sub, mul_one, hQ, sub_self, smul_zero, sub_self]
  · refine Eq.trans ?_ hs
    congr 2
    simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    module

lemma formal [RateAPI] (h : RayNull z.2.1.1 ξ.1) :
    PolarLaw (proj2 z.2.1.1 ξ.1) (tt z.2.1.1)
      (fderiv ℝ (uncurry proj2) (z.2.1.1, ξ.1) (rayD (first z) ξ.1))
      (fderiv ℝ tt z.2.1.1 (rayDU (first z) ξ.1))
      ((form.lin z).phaseRate ξ) (ttRate z ξ) := by
  rw [rate, ttRate_eq h.good h.time]
  exact shift (proj2_idem h.good h.ne)
    (rate_proj2 (z := first z) h) (rate_tt_proj (z := first z) h) _ _

section

variable (P : Param) {u : X → G} {φ : X → ℝ} {x : X}

lemma dk (hu : DifferentiableAt ℝ u x) (hφ : ContDiffAt ℝ 2 φ x)
    (h : RayNull (u x) (grad φ x))
    (he : ∀ᶠ y in 𝓝 x, bil (psym (u y)) (grad φ y) (grad φ y) = 0) :
    fderiv ℝ (grad φ) x ((form.lin (P, j2 u x)).vel (grad φ x)) =
      rayDK (P, j1 u x) (grad φ x) := by
  let k := grad φ
  let a := psym ∘ u
  let v := a x *ᵥ k x
  have dk : DifferentiableAt ℝ k x :=
    (j1_cd hφ (m := 1) (by decide)).snd.differentiableAt one_ne_zero
  have dp : DifferentiableAt ℝ psym (u x) :=
    (psym_cd contDiffAt_id h.good).differentiableAt one_ne_zero
  have da : DifferentiableAt ℝ a x := dp.comp x hu
  change (fun y => k y ⬝ᵥ a y *ᵥ k y) =ᶠ[𝓝 x] 0 at he
  rw [vel_eq, map_smul, fderiv_apply_eq_sum_pd]
  funext i
  have e := he.pd_eq (i := i)
  rw [pd_dotProduct dk (da.matrix_mulVec dk), pd_matrix_mulVec da dk, dotProduct_add,
    dot_mv _ _ (pd i k x), (show (a x).IsSymm from sym _).eq,
    dotProduct_comm (pd i k x), pd_zero] at e
  have w (j : Ix) : pd j k x i = pd i k x j := by
    rw [← pd_apply dk, ← pd_apply dk]
    exact pd_comm hφ j i
  have a' : pd i a x = rayDA (P, j1 u x) i := pd_comp dp hu
  rw [rayDK, ← a']
  change ((v 0)⁻¹ • ∑ j, v j • pd j k x) i =
    -(k x ⬝ᵥ pd i a x *ᵥ k x) / (2 * v 0)
  simp only [Pi.smul_apply, Finset.sum_apply, w, smul_eq_mul]
  change (v 0)⁻¹ * (v ⬝ᵥ pd i k x) = _
  have hv : v 0 ≠ 0 := h.time
  field_simp
  dsimp only [v]
  linarith

lemma actual [RateAPI] (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (h : Good (u x)) (hne : grad φ x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, bil (psym (u y)) (grad φ y) (grad φ y) = 0) :
    let V := (form.lin (P, j2 u x)).vel (grad φ x)
    PolarLaw (proj2 (u x) (grad φ x)) (tt (u x))
      (fderiv ℝ (fun y => proj2 (u y) (grad φ y)) x V)
      (fderiv ℝ (fun y => tt (u y)) x V)
      ((form.lin (P, j2 u x)).phaseRate (jCov φ x)) (ttRate (P, j2 u x) (jCov φ x)) := by
  intro V
  have n := null_of h hne he.self_of_nhds
  have du := hu.differentiableAt (by decide)
  have dp : DifferentiableAt ℝ (uncurry proj2) (u x, grad φ x) :=
    (proj2_cd contDiffAt_fst contDiffAt_snd h hne).differentiableAt one_ne_zero
  have ds : DifferentiableAt ℝ tt (u x) :=
    (tt_cd contDiffAt_id h).differentiableAt one_ne_zero
  have dk₁ : DifferentiableAt ℝ (grad φ) x :=
    (j1_cd hφ (m := 1) (by decide)).snd.differentiableAt one_ne_zero
  have dq := dp.hasFDerivAt.comp (f := fun y => (u y, grad φ y)) x
    (du.hasFDerivAt.prodMk dk₁.hasFDerivAt)
  have eq : fderiv ℝ u x V = rayDU (P, j1 u x) (grad φ x) := by
    dsimp [V]; rw [vel h, fderiv_apply_eq_sum_pd]; rfl
  change PolarLaw _ _
    (fderiv ℝ (uncurry proj2 ∘ fun y => (u y, grad φ y)) x V)
    (fderiv ℝ (tt ∘ u) x V) _ _
  rw [dq.fderiv, fderiv_comp x ds du]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eq,
    show fderiv ℝ (grad φ) x V = _ from dk P du hφ n he]
  exact formal (z := (P, j2 u x)) (ξ := jCov φ x) n

end

lemma smooth (h : RayNull z.2.1.1 ξ.1) :
    ContDiffAt ℝ ∞ (uncurry ttRate) (z, ξ) := by
  have c₁ : ContDiffAt ℝ ∞ Prod.fst (z, ξ) := contDiffAt_fst
  have c₂ : ContDiffAt ℝ ∞ Prod.snd (z, ξ) := contDiffAt_snd
  have c := c₁.snd.fst.fst.prodMk c₂.fst
  have e := current_cd h.good ξ.1
  have j := e.comp (z, ξ) c
  have d := (e.fderiv_right (m := ∞) (by decide)).comp (z, ξ) c
  exact (((c₁.fst.snd.fst.fst.dotProduct j).add (.sum fun i _ =>
    contDiffAt_pi.mp (d.clm_apply ((contDiffAt_pi.mp c₁.snd.fst.snd i).prodMk
      (contDiffAt_pi.mp c₂.snd i))) i)).neg).div (contDiffAt_pi.mp j 0) (nonzero h)

private lemma div_law {f σ : X → ℝ} {j : X → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hσ : DifferentiableAt ℝ σ x)
    (hj : DifferentiableAt ℝ j x)
    (hd : ∑ i, pd i (((fun y => Real.exp (σ y)) * f) • j) x i = 0) :
    fderiv ℝ f x ((j x 0)⁻¹ • j x) =
      -(grad σ x ⬝ᵥ j x + ∑ i, pd i j x i) / j x 0 * f x := by
  have e (i) :
      pd i (((fun y => Real.exp (σ y)) * f) • j) x i =
        Real.exp (σ x) * (j x i * pd i f x + f x * (pd i σ x * j x i + pd i j x i)) := by
    have d : pd i (fun y => Real.exp (σ y)) x = Real.exp (σ x) * pd i σ x := by
      unfold pd
      rw [hσ.hasFDerivAt.exp.fderiv]
      rfl
    rw [pd_smul (hσ.exp.mul hf) hj, pd_mul hσ.exp hf, d]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  simp only [e, ← Finset.mul_sum] at hd
  replace hd := (mul_eq_zero.mp hd).resolve_left (Real.exp_ne_zero _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← eq_neg_iff_add_eq_zero] at hd
  rw [map_smul, fderiv_apply_eq_sum_pd]
  simp only [smul_eq_mul, hd, dotProduct, grad]
  ring

lemma vel_current (h : Good z.2.1.1) (k : X) :
    (form.lin z).vel k =
      (ttCurrent z.2.1.1 k 0)⁻¹ • ttCurrent z.2.1.1 k := by
  rw [vel_eq, current h, Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (flux_pos h).ne')), mul_one]
  rfl

theorem api [RateAPI] : PolarAPI where
  ttRate_cd h hne he := smooth (null_of h hne he)
  polar P := actual P
  ttRate_flux := by
    intro u φ x P hu hφ h _ _ σ f hσ hf hp hdiv
    let j := uncurry ttCurrent ∘ fun y => (u y, grad φ y)
    let a := uncurry ttCurrent
    have di : DifferentiableAt ℝ a (u x, grad φ x) :=
      (current_cd h _).differentiableAt (by decide)
    have du := hu.differentiableAt (by decide)
    have dk : DifferentiableAt ℝ (grad φ) x :=
      (j1_cd hφ (m := 1) (by decide)).snd.differentiableAt one_ne_zero
    have v := du.prodMk dk
    have dj : DifferentiableAt ℝ j x := di.comp x v
    have dp (i) :
        pd i j x = fderiv ℝ a (u x, grad φ x) (pd i u x, hess φ x i) := by
      unfold j
      rw [pd_comp (f := fun y => (u y, grad φ y)) di v, pd_prodMk du dk]
      rw [show pd i (grad φ) x = hess φ x i from funext fun _ => (pd_apply dk _).symm]
    rw [vel_current h]
    change fderiv ℝ f x ((j x 0)⁻¹ • j x) = _
    rw [div_law hf hσ dj]
    · simp only [← hp, dp]; rfl
    · convert hdiv using 1
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun g : X → X => pd i g x i)
      funext y
      change (Real.exp (σ y) * f y) • ttCurrent (u y) (grad φ y) = _
      rw [ttCurrent, smul_smul, mul_right_comm]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.Polar.api

end EAlg.Reduced.Polar
end

/-! ## Calculus of first-order agreement -/

section
namespace Wedge
open SmoothBranching SmoothBranching.Wedge

open SmoothBranching.WJ Function _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth, agreeing through first order in s (locally in x). -/
structure Pact (x : X) (f g : ℝ → X → E) : Prop where
  left : ContDiffAt ℝ ∞ (uncurry f) (0,x)
  right : ContDiffAt ℝ ∞ (uncurry g) (0,x)
  near : ∀ᶠ y in 𝓝 x, Teq (fun s => f s y) (fun s => g s y)

namespace Pact

variable {x : X} {f g : ℝ → X → E}

lemma point (p : Pact x f g) : Teq (fun s => f s x) (fun s => g s x) :=
  p.near.self_of_nhds

lemma symm (p : Pact x f g) : Pact x g f :=
  ⟨p.right, p.left, p.near.mono fun _ py => py.symm⟩

lemma trans {h : ℝ → X → E} (p : Pact x f g) (q : Pact x g h) : Pact x f h :=
  ⟨p.left, q.right, (p.near.and q.near).mono fun _ r => r.1.trans r.2⟩

lemma refl (h : ContDiffAt ℝ ∞ (uncurry f) (0,x)) : Pact x f f := by
  refine ⟨h, h, ?_⟩
  have d := (h.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d] with y hy using
    Teq.refl (hasDerivAt_delta (hy.differentiableAt one_ne_zero)).differentiableAt

lemma germ (h : ContDiffAt ℝ ∞ (uncurry f) (0,x))
    (e : uncurry f =ᶠ[𝓝 (0,x)] uncurry g) :
    Pact x f g := by
  refine ⟨h, h.congr_of_eventuallyEq e.symm, ?_⟩
  filter_upwards [(refl h).near, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (eventually_eventually_nhds.mpr e.symm)] with y hy he
  exact hy.congr_right ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he)

lemma prodMk {u v : ℝ → X → F} (p : Pact x f g) (q : Pact x u v) :
    Pact x (fun s y => (f s y, u s y)) (fun s y => (g s y, v s y)) :=
  ⟨p.left.prodMk q.left, p.right.prodMk q.right,
    (p.near.and q.near).mono fun _ r => r.1.prodMk r.2⟩

lemma map (φ : E → F) (p : Pact x f g) (hφ : ContDiffAt ℝ ∞ φ (f 0 x)) :
    Pact x (fun s y => φ (f s y)) (fun s y => φ (g s y)) := by
  have hφ' := p.point.eq ▸ hφ
  refine ⟨hφ.comp (f := uncurry f) (0,x) p.left,
    hφ'.comp (f := uncurry g) (0,x) p.right, ?_⟩
  have d := (hφ.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)
  filter_upwards [p.near, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (p.left.continuousAt.eventually d)] with y hy hd using hy.comp (hd.differentiableAt one_ne_zero)

protected lemma fderiv (p : Pact x f g) :
    Pact x (fun s => fderiv ℝ (f s)) (fun s => fderiv ℝ (g s)) := by
  refine ⟨cd_fderiv p.left (by decide), cd_fderiv p.right (by decide), ?_⟩
  have d : (2:ℕ∞ω) ≤ ∞ := by decide
  have e := ((p.left.of_le d).eventually (by decide)).and ((p.right.of_le d).eventually (by decide))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e,
    eventually_eventually_nhds.mpr p.near] with y h hy using Teq.fderiv h.1 h.2 hy

lemma trail {z : ℝ → X} (p : Pact (z 0) f g) (hz : DifferentiableAt ℝ z 0) :
    Teq (fun s => f s (z s)) (fun s => g s (z s)) :=
  (Teq.refl hz).apply (p.left.differentiableAt (by decide))
    (p.right.differentiableAt (by decide)) p.near

lemma clm_apply {u v : ℝ → X → (E →L[ℝ] F)} (p : Pact x u v) (q : Pact x f g) :
    Pact x (fun s y => u s y (f s y)) (fun s y => v s y (g s y)) :=
  (p.prodMk q).map (fun z => z.1 z.2) (contDiffAt_fst.clm_apply contDiffAt_snd)

protected lemma pi {ι : Type*} [Fintype ι] {u v : ℝ → X → ι → E}
    (p : ∀ i, Pact x (fun s y => u s y i) (fun s y => v s y i)) :
    Pact x u v := by
  refine ⟨contDiffAt_pi.mpr fun i => (p i).left, contDiffAt_pi.mpr fun i => (p i).right, ?_⟩
  filter_upwards [eventually_all.mpr fun i => (p i).near] with y hy using Teq.pi hy

section

variable {x : V 4} {f g : ℝ → V 4 → E}

protected lemma pd (p : Pact x f g) (i) :
    Pact x (fun s => SmoothBranching.pd i (f s)) (fun s => SmoothBranching.pd i (g s)) :=
  p.fderiv.clm_apply (refl (f := fun _ _ => Pi.single i 1) contDiffAt_const)

protected lemma grad (p : Pact x f g) :
    Pact x (fun s => SmoothBranching.grad (f s)) (fun s => SmoothBranching.grad (g s)) :=
  Pact.pi p.pd

protected lemma hess (p : Pact x f g) :
    Pact x (fun s => hess (f s)) (fun s => hess (g s)) :=
  Pact.pi fun i => Pact.pi fun j => (p.pd j).pd i

protected lemma j2 (p : Pact x f g) :
    Pact x (fun s => j2 (f s)) (fun s => j2 (g s)) :=
  (p.prodMk p.grad).prodMk p.hess

protected lemma jCov {f g : ℝ → V 4 → ℝ} (p : Pact x f g) :
    Pact x (fun s => jCov (f s)) (fun s => jCov (g s)) :=
  p.grad.prodMk p.hess

end
end Pact
end

section

open EAlg.Reduced
variable {Q Q' S S' dQ dQ' dS dS' A A' : ℝ → Mat 10 10} {c c' : ℝ → ℝ}

lemma TPolar.of_exact (q : Teq Q Q') (s : Teq S S') (dq : Teq dQ dQ')
    (ds : Teq dS dS') (a : Teq A A') (r : Teq c c')
    (h : ∀ᶠ t in 𝓝 0, Q' t * Q' t = Q' t ∧
      PolarLaw (Q' t) (S' t) (dQ' t) (dS' t) (A' t) (c' t)) :
    TPolar Q S dQ dS A c := by
  have u := (Teq.const 1).sub q
  exact ⟨((q.mmul q).congr_right (h.mono fun _ ht => ht.1.symm)).trans q.symm,
    ((dq.add (q.mmul a)).mmul u).congr_right (h.mono fun _ ht => ht.2.lor.symm),
    ((u.transpose.mmul (((ds.add (a.transpose.mmul s)).add (s.mmul a)).sub
      (r.smul s))).mmul u).congr_right (h.mono fun _ ht => ht.2.intensity.symm)⟩

lemma TPolar.congr_dir (h : TPolar Q S dQ dS A c)
    (dq : dQ =ᶠ[𝓝 0] dQ') (ds : dS =ᶠ[𝓝 0] dS') (a : A =ᶠ[𝓝 0] A') :
    TPolar Q S dQ' dS' A' c := by
  refine ⟨h.proj, h.lor.congr_left ?_, h.gram.congr_left ?_⟩
  · filter_upwards [dq, a] with t h g
    rw [h, g]
  · filter_upwards [ds, a] with t h g
    rw [h, g]

end
end Wedge
end

namespace EAlg.Reduced.Polar
open SmoothBranching SmoothBranching.EAlg

open _root_.Matrix _root_.Set _root_.Filter Function Real SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

/-! ## Correcting to an exact null phase

With a phase satisfying eikonal to first order we will correct the metric
so as to satisfy eikonal identically. Since the correction is zero to
first order, and we have the exact theorem, this proves the first-order
theorem. No field equations are needed, a convenient feature of using
the pointwise rate lemmas.
-/

section Correction

def symbol (u : G) (k : X) := bil (psym u) k k

variable (i : Ix)

private def adjust (z : (G × X) × ℝ) : M :=
  let A := (decode z.1.1)⁻¹
  A - (-A 0 0 * z.2 / z.1.2 i ^ 2) • single i i 1

private lemma adjust_sym (z) : (adjust i z).IsSymm := by
  have e : (single i i 1 : M).IsSymm := by rw [Matrix.IsSymm, transpose_single]
  exact (decode_sym _).inv.sub (e.smul _)

private lemma adjust_zero (u k) :
    adjust i ((u,k),0) = (decode u)⁻¹ := by simp [adjust]

private lemma adjust_null {u : G} {k : X} (h : Good u) (hi : k i ≠ 0) :
    bil (adjust i ((u,k),symbol u k)) k k = 0 := by
  have b : k ⬝ᵥ single i i 1 *ᵥ k = k i ^ 2 := by
    simp [single, mulVec, dotProduct, ite_and, sq]
  have h' := ((sliced_decode _).mpr h).inv_neg
  simp only [adjust, symbol, bil, psym_decode, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, b, smul_eq_mul]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hi), mul_inv_cancel_left₀ (neg_ne_zero.mpr h'.ne), sub_self]

private def patch (z) := encode (adjust i z)⁻¹

private lemma zero {u : G} (h : Good u) (k : X) :
    patch i ((u,k),0) = u := by
  rw [patch, adjust_zero, nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr ((sliced_decode _).mpr h).toLorentz.det_ne), encode_decode h]

private lemma near {u : G} {k : X} (h : Good u) (hi : k i ≠ 0) :
    ContDiffAt ℝ ∞ (patch i) ((u,k),0) ∧
    ∀ᶠ z : (G × X) × ℝ in 𝓝 ((u,k),0),
      z.2 = symbol z.1.1 z.1.2 → symbol (patch i z) z.1.2 = 0 := by
  let x : (G × X) × ℝ := ((u,k),0)
  have sl := (sliced_decode _).mpr h
  have hn : (adjust i x).det ≠ 0 := by
    unfold x
    rw [adjust_zero]; exact sl.toLorentz.inv.det_ne
  have cd : ContDiffAt ℝ ∞ (fun z => (decode z.1.1)⁻¹) x :=
    (decode_cd contDiffAt_fst.fst).matrix_inv sl.toLorentz.det_ne
  have ca : ContDiffAt ℝ ∞ (adjust i) x :=
    cd.sub ((((cd.matrix_elem 0 0).neg.mul contDiffAt_snd).div
      ((contDiffAt_pi.mp contDiffAt_fst.snd i).pow 2) (pow_ne_zero _ hi)).smul contDiffAt_const)
  have cg := ca.matrix_inv hn
  have sg : Sliced (adjust i x)⁻¹ := by
    unfold x
    rw [adjust_zero, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr sl.toLorentz.det_ne)]
    exact sl
  refine ⟨encode_cd cg sg, ?_⟩
  have ci : ContinuousAt (fun z => z.1.2 i) x :=
    (continuous_apply i).continuousAt.comp (continuousAt_fst.snd)
  filter_upwards [cg.continuousAt.eventually (isOpen_sliced.mem_nhds (fun _ => sg)),
    continuousAt_fst.fst.eventually (isOpen_good.mem_nhds h),
    ca.continuousAt.matrix_det.eventually_ne hn, ci.eventually_ne hi]
    with ⟨⟨u,k⟩,r⟩ sg hu hn hi e
  change r = symbol u k at e
  dsimp only at hu hi ⊢
  subst r
  rw [patch, symbol, psym_decode,
    decode_encode_sliced (sg (adjust_sym i _).inv),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), bil, smul_mulVec, dotProduct_smul,
    ← bil, adjust_null i hu hi, smul_zero]

end Correction

structure Field where
  u : ℝ → X → G
  φ : ℝ → X → ℝ
  param : ℝ → X → Param

namespace Field

variable (f : Field)

def k (s : ℝ) := grad (f.φ s)
def ξ (s : ℝ) := jCov (f.φ s)
def z (s : ℝ) (x : X) := (f.param s x, j2 (f.u s) x)

def l (s : ℝ) (x : X) := form.lin (f.z s x)

def velocity (s : ℝ) (x : X) := (f.l s x).vel (f.k s x)
def rate (s : ℝ) (x : X) := (f.l s x).phaseRate (f.ξ s x)
def scalar (s : ℝ) (x : X) := ttRate (f.z s x) (f.ξ s x)
def Q (s : ℝ) (x : X) := proj2 (f.u s x) (f.k s x)
def S (s : ℝ) (x : X) := tt (f.u s x)

def dQ (s : ℝ) (x : X) := fderiv ℝ (f.Q s) x (f.velocity s x)
def dS (s : ℝ) (x : X) := fderiv ℝ (f.S s) x (f.velocity s x)

structure Fine (x : X) : Prop where
  u : ContDiffAt ℝ ∞ (uncurry f.u) (0,x)
  φ : ContDiffAt ℝ ∞ (uncurry f.φ) (0,x)
  param : ContDiffAt ℝ ∞ (uncurry f.param) (0,x)
  good : Good (f.u 0 x)
  ne : f.k 0 x ≠ 0
  eik : ∀ᶠ y in 𝓝 x, Teq (fun s => symbol (f.u s y) (f.k s y)) 0

namespace Fine

variable {f} {x : X} (h : Fine f x)

include h

lemma null : RayNull (f.u 0 x) (f.k 0 x) :=
  null_of h.good h.ne h.eik.self_of_nhds.eq

lemma cd_k : ContDiffAt ℝ ∞ (uncurry f.k) (0,x) :=
  (Pact.refl h.φ).grad.left

lemma cd_z : ContDiffAt ℝ ∞ (uncurry f.z) (0,x) :=
  h.param.prodMk (Pact.refl h.u).j2.left

lemma cd_Q : ContDiffAt ℝ ∞ (uncurry f.Q) (0,x) :=
  proj2_cd h.u h.cd_k h.good h.ne

lemma cd_S : ContDiffAt ℝ ∞ (uncurry f.S) (0,x) :=
  tt_cd h.u h.good

lemma cd_scalar : ContDiffAt ℝ ∞ (uncurry f.scalar) (0,x) :=
  (smooth (z := f.z 0 x) (ξ := f.ξ 0 x) h.null).comp
    (f := fun p => (f.z p.1 p.2, f.ξ p.1 p.2)) (0,x)
    (h.cd_z.prodMk (Pact.refl h.φ).jCov.left)

lemma tc_ne : (f.l 0 x).tc (f.k 0 x) ≠ 0 := by
  rw [l, tc]
  exact mul_ne_zero (by norm_num) h.null.time

lemma mend :
    ∃ u, Pact x f.u u ∧ ∀ᶠ y in 𝓝 ((0:ℝ), x),
      symbol (u y.1 y.2) (f.k y.1 y.2) = 0 := by
  let b s y := symbol (f.u s y) (f.k s y)
  have j : Pact x b (fun _ _ => 0) :=
    ⟨h.cd_k.dotProduct ((psym_cd h.u h.good).matrix_mulVec h.cd_k), contDiffAt_const, h.eik⟩
  obtain ⟨i, hi⟩ : ∃ i, f.k 0 x i ≠ 0 := not_forall.mp (mt funext h.ne)
  obtain ⟨d, e⟩ := near i h.good hi
  have v := ((Pact.refl h.u).prodMk (Pact.refl h.cd_k)).prodMk j.symm
  refine ⟨_, (Pact.germ h.u ?_).trans (v.map (patch i) d), ?_⟩
  · filter_upwards [h.u.continuousAt.eventually (isOpen_good.mem_nhds h.good)]
      with y hy using (zero i hy _).symm
  · rw [v.point.eq] at e
    filter_upwards [v.right.continuousAt.eventually e] with y hy using hy rfl

omit h in
private lemma exact_near [RateAPI] (hu : ContDiffAt ℝ ∞ (uncurry f.u) (0,x))
    (hφ : ContDiffAt ℝ ∞ (uncurry f.φ) (0,x))
    (hg : Good (f.u 0 x)) (hne : f.k 0 x ≠ 0)
    (he : ∀ᶠ y in 𝓝 ((0:ℝ), x), symbol (f.u y.1 y.2) (f.k y.1 y.2) = 0) :
    ∀ᶠ y in 𝓝 ((0:ℝ), x),
      f.Q y.1 y.2 * f.Q y.1 y.2 = f.Q y.1 y.2 ∧
      PolarLaw (f.Q y.1 y.2) (f.S y.1 y.2) (f.dQ y.1 y.2) (f.dS y.1 y.2)
        (f.rate y.1 y.2) (f.scalar y.1 y.2) := by
  have hk : ContinuousAt (uncurry f.k) (0,x) := (Pact.refl hφ).grad.left.continuousAt
  have a : (2:ℕ∞ω) ≤ ∞ := by decide
  have b : (2:ℕ∞ω) ≠ ∞ := by decide
  filter_upwards [hu.continuousAt.eventually (isOpen_good.mem_nhds hg), hk.eventually_ne hne,
    (hu.of_le a).eventually b, (hφ.of_le a).eventually b, eventually_eventually_nhds.mpr he]
    with ⟨s,y⟩ g n u φ e
  exact ⟨proj2_idem g n, actual (f.param s y)
    (u.comp (f := fun y => (s,y)) y (contDiffAt_const.prodMk contDiffAt_id))
    (φ.comp (f := fun y => (s,y)) y (contDiffAt_const.prodMk contDiffAt_id)) g n
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e)⟩

/-- First-order Eulerian polarization law, including at a moving observation point. -/
theorem polarity [RateAPI] {y : ℝ → X} (dy : DifferentiableAt ℝ y 0) (e : y 0 = x) :
    TPolar (fun s => f.Q s (y s)) (fun s => f.S s (y s))
      (fun s => f.dQ s (y s)) (fun s => f.dS s (y s))
      (fun s => f.rate s (y s)) (fun s => f.scalar s (y s)) := by
  subst x
  obtain ⟨u, p, m⟩ := h.mend
  let f' := { f with u }
  have k : Pact (y 0) f.k f'.k := .refl h.cd_k
  have ξ : Pact (y 0) f.ξ f'.ξ := (Pact.refl h.φ).jCov
  have z : Pact (y 0) f.z f'.z := (Pact.refl h.param).prodMk p.j2
  have l : Pact (y 0) f.l f'.l :=
    z.map form.lin (Form.smoothAt.lin (form_smoothAt h.good))
  have v : Pact (y 0) f.velocity f'.velocity :=
    (l.prodMk k).map (fun z => z.1.vel z.2) (LC.vel_cd (z := (f.l 0 (y 0), f.k 0 (y 0))) h.tc_ne)
  have a : Pact (y 0) f.rate f'.rate :=
    (l.prodMk ξ).map (fun z => z.1.phaseRate z.2)
      (LC.phaseRate_cd (z := (f.l 0 (y 0), f.ξ 0 (y 0))) h.tc_ne)
  have r : Pact (y 0) f.scalar f'.scalar :=
    (z.prodMk ξ).map (uncurry ttRate) (smooth h.null)
  have q : Pact (y 0) f.Q f'.Q :=
    (p.prodMk k).map (uncurry proj2) (proj2_cd contDiffAt_fst contDiffAt_snd h.good h.ne)
  have s : Pact (y 0) f.S f'.S := p.map tt (tt_cd contDiffAt_id h.good)
  have dq : Pact (y 0) f.dQ f'.dQ := q.fderiv.clm_apply v
  have ds : Pact (y 0) f.dS f'.dS := s.fderiv.clm_apply v
  have g : Good (u 0 (y 0)) := p.point.eq ▸ h.good
  exact TPolar.of_exact (q.trail dy) (s.trail dy) (dq.trail dy) (ds.trail dy)
    (a.trail dy) (r.trail dy)
    ((tendsto_id.prodMk_nhds dy.continuousAt).eventually
      (exact_near (f := f') p.right h.φ g h.ne m))

end Fine
end Field
end EAlg.Reduced.Polar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
