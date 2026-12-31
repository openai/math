module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Glazier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine.Matrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal

/-!
# The meter in transported coordinates

Use the inverse frame, and the log Jacobian in the weight. Robust
under small errors in the transport identities.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Glazier
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix
open scoped Engine

variable {s : Scale}
local notation "X" => V 4
local notation "M" => Mat 4 4

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {x : Hy X} {r : Hy ℝ}

lemma compose_cost {f : Hy (X → E)} {g : Hy (E → F)} (l : 1 ≲ r)
    (a : JetAt .base k r f x) (b : JetAt .base k 1 g (f x)) :
    JetAt .base k (r^k) (g ∘ f) x := by
  refine ⟨filter_all _ => (¡b.cd).comp x (¡a.cd),?_⟩
  have : Ev (jnorm k (g ∘ f) x ≤ k.factorial * jnorm k g (f x) *
      max 1 (jnorm k f x) ^ k) := filter_all _ => jnorm_comp (¡b.cd) (¡a.cd)
  have o : Ev (0 ≤ jnorm k (g ∘ f) x) := .of_forall (jnorm_nonneg ..)
  have w : max 1 (jnorm k f x) ≲ r := by
    by_cases t : Ev (1 ≤ jnorm k f x)
    · ugrow [a.bound,t.mono max_eq_right]
    · have d : Ev (jnorm k f x ≤ 1) := (ev_not.mpr t).mono fun h => (not_le.mp h).le
      ugrow [l,d.mono max_eq_left]
  ugrow [this,o,l,w.pow k,b.bound]

lemma homo_cost [FiniteDimensional ℝ E] {f : Hy (X → E)} {g : E → F} (n : ℕ)
    (hom : ∀ (R : ℝ) y, g (R • y) = R^n • g y) (cd : ContDiff ℝ k g)
    (a : JetAt .base k r f x) (l : Ev (0 < r)) :
    JetAt .base k (r^n) (g ∘ f) x := by
  have j : JetAt .base k 1 (fun y => r⁻¹ • f y) x :=
    (a.const_smul (B := (r⁻¹)) (by ugrow [])).mono (by ugrow [l])
  refine (((jet_post j cd).const_smul (c := r^n) (B := r^n)
    (by ugrow [])).mono (by ugrow [])).congr ?_
  exact l.mono fun e => .of_forall fun y => by
    dsimp only [Function.comp_apply]; rw [← hom, smul_inv_smul₀ e.ne']

end

def temper (R δ : ℝ) (A : X → ℝ) (J : X → M) : RayMeter where
  age y := δ * A y - Real.log (J y).det
  frame y := R • (J y)⁻¹ᵀ

def slip (J : X → M) (Y : X → X) (x : X) :=
  fderiv ℝ J x (Y x) + J x * jacmat Y x

lemma temper_inv {R δ : ℝ} {A : X → ℝ} {J : X → M} {x : X} (r : R ≠ 0)
    (u : IsUnit (J x).det) :
    IsUnit ((temper R δ A J).frame x).det ∧
      ((temper R δ A J).frame x)⁻¹ = R⁻¹ • (J x)ᵀ := by
  suffices h : (temper R δ A J).frame x * (R⁻¹ • (J x)ᵀ) = 1 from
    ⟨Matrix.isUnit_det_of_right_inverse h, Matrix.inv_eq_right_inv h⟩
  dsimp [temper]
  rw [smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ r,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ u,Matrix.transpose_one]

def flip : M →L[ℝ] M := Matrix.transposeLinearEquiv _ _ ℝ ℝ |>.toLinearMap |>.toContinuousLinearMap

section

variable {R δ : ℝ} {A : X → ℝ} {J : X → M} {x : X}
variable (c : DifferentiableAt ℝ J x) (u : (J x).det ≠ 0)

include c u

lemma frame_deriv (v : X) :
    fderiv ℝ (temper R δ A J).frame x v =
      R • (-( (J x)⁻¹ * fderiv ℝ J x v * (J x)⁻¹))ᵀ := by
  have d := ((contDiffAt_matrix_inv (k := 1) u).differentiableAt (by decide)).hasFDerivAt.comp x
    c.hasFDerivAt
  rw [show (temper R δ A J).frame = (R • (flip ∘ (fun z => z⁻¹) ∘ J)) from rfl,
    ((flip.hasFDerivAt.comp x d).const_smul R).fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,fderiv_matrix_inv u]
  rfl

lemma conn_eq (r : R ≠ 0) (Y : X → X) :
    (temper R δ A J).conn Y x = (-(slip J Y x * (J x)⁻¹))ᵀ := by
  have hi := isUnit_iff_ne_zero.mpr u
  rw [RayMeter.conn, frame_deriv c u, (temper_inv r hi).2]
  dsimp only [temper,slip]
  rw [mul_neg,smul_mul_assoc, ← smul_neg,← smul_add,smul_mul_assoc,mul_smul_comm,
    smul_inv_smul₀ r,← Matrix.transpose_mul, ← Matrix.transpose_neg,← Matrix.transpose_add,
    ← Matrix.transpose_mul,mul_add,mul_neg,mul_neg,
    ← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _ hi,one_mul,
    ← mul_assoc,add_mul, neg_add]

lemma wash_eq (a : DifferentiableAt ℝ A x) (Y : X → X) (ε : ℝ) :
    (temper R δ A J).wash Y ε x = δ * fderiv ℝ A x (Y x) - 2 * ε -
      ((J x)⁻¹ * slip J Y x).trace := by
  have d := ((Real.hasDerivAt_log u).hasFDerivAt.comp x
    (((contDiff_det (k := 1)).differentiable (by decide) _).hasFDerivAt.comp x c.hasFDerivAt))
  unfold RayMeter.wash
  rw [show (temper R δ A J).age = ((fun y => δ * A y) - Real.log ∘ (Matrix.det ∘ J)) from rfl,
    ((a.hasFDerivAt.const_mul δ).sub d).fderiv]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,
    fderiv_det_apply_of_ne_zero u]
  rw [slip, mul_add,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr u),
    one_mul,Matrix.trace_add]
  simp
  rw [mul_comm _ (_⁻¹), inv_mul_cancel_left₀ u]
  abel

end

lemma budget (s : Scale) :
    Ev (0 < H s) ∧ (1 ≺ H s) ∧ (small s * H s ^ 512 ≺ 1) ∧
      (rate s ^ 8 ≺ H s) ∧ (dust s * H s ^ 512 ≺ small s) := by
  unfold H small rate dust
  refine ⟨s.huge.rpow_pos _,?_⟩
  ugrow [s.K_pos,s.K_sub]

structure Compass (s : Scale) (δ : ℝ) (A : Hy (X → ℝ)) (J : Hy (X → M)) (x : Hy X) : Prop where
  positive : 0 < δ
  age : JetAt .base 2 (H s) A x
  span : Ev (|δ * A x| ≤ Real.log (H s))
  jac : JetAt .base 2 (H s) J x
  unit : Ev ((J x).det ≠ 0)
  vol : ((J x).det)⁻¹ ≲ H s

namespace Compass

variable {x : Hy X} {J : Hy (X → M)} {A : Hy (X → ℝ)} {δ : ℝ}
  (p : Compass s δ A J x)
include p
local notation "meter" => temper (H s) δ A J

lemma det : JetAt .base 2 (H s ^ 4) (Matrix.det ∘ J) x :=
  homo_cost 4 (fun r y => by simp) contDiff_det p.jac (budget s).1

lemma det_size : (J x).det ≲ H s ^ 4 := by
  have h : ‖(J x).det‖ ≲ H s^4 := Budget.bound_base.mp p.det.val
  ugrow [h]

lemma inverse : ‖(J x)⁻¹‖ ≲ H s ^ 4 := by
  have a := (homo_cost 3 (fun r y => by simp [Matrix.adjugate_smul])
    contDiff_adjugate p.jac (budget s).1).val
  have e : Ev ((J x)⁻¹ = (J x).det⁻¹ • (J x).adjugate) :=
    .of_forall (by simp [Matrix.inv_def])
  have b : ‖(J x).adjugate‖ ≲ H s ^ 3 := Budget.bound_base.mp a
  vgrow [e,b,p.vol]

lemma log_size : Ev (|Real.log (J x).det| ≤ 5 * Real.log (H s)) := by
  have lo : Ev (|(J x).det⁻¹| ≤ H s ^ 5) := by ugrow [budget s,p.vol]
  have hi : Ev (|(J x).det| ≤ H s ^ 5) := by ugrow [budget s,p.det_size]
  filter_upwards [p.unit,lo,hi] with i n a b
  have l := Real.log_le_log (abs_pos.mpr (inv_ne_zero n)) a
  have u := Real.log_le_log (abs_pos.mpr n) b
  rw [Real.log_abs,Real.log_pow] at l u
  rw [Real.log_inv,neg_le] at l
  exact abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast u⟩

lemma log_jet : JetAt .base 2 (H s ^ 10) (fun y => Real.log (J y).det) x := by
  have a : JetAt .base 2 (H s ^ 5) (fun y => (J x).det⁻¹ * (J y).det) x :=
    (p.det.const_smul (Budget.bound_base.mpr p.vol)).mono (by ugrow [])
  have c : JetAt .base 2 (H s ^ 10) (fun _ => Real.log (J x).det) x := by
    have : Ev (|Real.log (J x).det| ≤ 5 * H s) :=
      filter_all _ => (¡p.log_size).trans (by
        gcongr
        exact (Real.log_le_sub_one_of_pos (¡(budget s).1)).trans (sub_le_self _ zero_le_one))
    exact .const (by ugrow [this,budget s])
  have w : JetAt .base 2 1 Real.log 1 :=
    .of_near (Real.contDiffAt_log.mpr one_ne_zero) (.const _)
  have j := compose_cost (by ugrow [budget s]) a (w.congr_point
    (p.unit.mono fun n => (inv_mul_cancel₀ n).symm))
  refine (((j.mono (by ugrow [])).add c)).congr ?_
  filter_upwards [p.unit,p.det.cd] with i n h
  filter_upwards [h.continuousAt.eventually_ne n] with y e
  dsimp at e ⊢
  rw [Real.log_mul (inv_ne_zero n) e,Real.log_inv]
  abel

omit p in
lemma op_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (X →L[ℝ] E)} {r : Hy ℝ}
    (h : ∀ v : Hy X, ‖F v‖ ≲ r * ‖v‖) : ‖F‖ ≲ r := by
  by_cases n : Ev (0 < ‖F‖)
  · obtain ⟨v,w⟩ := ev_exists.mp (n.mono fun t =>
      F.exists_mul_lt_of_lt_opNorm (half_pos t).le (half_lt_self t))
    ugrow [n,w,h v]
  · have : Ev (‖F‖ ≤ 0) := (ev_not.mpr n).mono not_lt.mp
    ugrow [this]

lemma diff : Ev (DifferentiableAt ℝ J x) :=
  p.jac.cd.mono fun h => h.differentiableAt (by decide)

lemma frame_grad : ‖fderiv ℝ (meter).frame x‖ ≲ H s ^ 40 := by
  apply op_cost
  intro v
  have e := (p.diff.and p.unit).mono fun h => frame_deriv (R := H s) (δ := δ) (A := A) h.1 h.2 v
  have g : ‖fderiv ℝ J x‖ ≲ H s := Budget.bound_base.mp (p.jac.fderiv (k := 1)).val
  mgrow [e,p.inverse,g,budget s]

lemma lease {Y : Hy (X → X)} {ε : ℝ} (w : ε < δ / 8)
    (flight : fderiv ℝ A x (Y x) - 1 ≺ 1) (error : ‖slip J Y x‖ ≲ (H s ^ 16)⁻¹) :
    Lease s meter Y ε x := by
  have a : JetAt .base 2 (H s ^ 32) (meter).age x :=
    ((p.age.const_smul (c := δ) (B := 1) (by ugrow [])).mono
      (by ugrow [budget s])).sub (p.log_jet.mono (by ugrow [budget s]))
  have u := (p.unit.and (budget s).1).mono fun h =>
    temper_inv (A := A) (δ := δ) h.2.ne' (isUnit_iff_ne_zero.mpr h.1)
  have d : 0 < δ - 2 * ε := by linarith [p.positive]
  have wclose : (meter).wash Y ε x - (δ - 2 * ε) ≺ 1 := by
    have e : Ev ((meter).wash Y ε x - (δ - 2 * ε) = δ * (fderiv ℝ A x (Y x) - 1) -
        ((Matrix.traceLinearMap _ ℝ ℝ).toContinuousLinearMap ((J x)⁻¹ * slip J Y x))) := by
      change Ev (_ = _ - ((J x)⁻¹ * slip J Y x).trace)
      filter_upwards [p.diff,p.unit,p.age.cd] with i c g h
      rw [wash_eq c g (h.differentiableAt (by decide)), mul_sub,mul_one]
      abel
    mgrow [e,flight,error,budget s,p.inverse]
  have lo : Ev (|(meter).wash Y ε x - (δ - 2 * ε)| ≤ (δ - 2 * ε) / 2) := by ugrow [d,wclose]
  have l : 1 ≲ (meter).wash Y ε x := by ugrow [wclose,d]
  refine ⟨a.cd,j2_of_jet a,?_,?_,?_,p.frame_grad,u.mono And.left,?_,?_,l,?_⟩
  · filter_upwards [p.span,p.log_size] with i b h
    change |δ * A x - Real.log (J x).det| ≤ _
    apply (abs_sub _ _).trans
    linarith [abs_nonneg (δ * A x)]
  · filter_upwards [p.jac.cd,p.unit] with i j n
    exact (contDiffAt_const (c := H s)).smul (flip.contDiff.contDiffAt.comp x
      ((contDiffAt_matrix_inv (k := 1) n).comp x (j.of_le (by decide))))
  · dsimp only [temper]
    mgrow [p.inverse,budget s]
  · mgrow [u.mono And.right,p.jac.val,budget s]
  · filter_upwards [lo] with i h
    linarith [(abs_le.mp h).1]
  · have e := ((p.diff.and p.unit).and (budget s).1).mono fun h =>
      conn_eq (A := A) (δ := δ) h.1.1 h.1.2 h.2.ne' Y
    mgrow [e,p.inverse,budget s,error,l]

end Compass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal
