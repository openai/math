module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.PulseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Local linearization near the ray

No feedback terms. Smooth model and vanishing identities.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {θ : Turf} {i : Input θ} {x : V 4} {P : ℝ}

local notation "G" => Ten ℝ
local notation "H" => V 4 → G

def cw (i : Input θ) (x : V 4) :=
  Reduced.cw (i.env x, j1 i.u.uncurry x)

def dif (i : Input θ) (f : H) (x : V 4) :=
  (Reduced.normC (i.u.uncurry x))⁻¹ *ᵥ Reduced.D (i.env x, j1 i.u.uncurry x)
    (j1 (fun y => Reduced.normE (i.u.uncurry y) *ᵥ f y) x)

theorem env_params (i : Input θ) :
    i.env = Reduced.params i.s.uncurry (fun y => -2 * y 0) 0 0 := by
  have e : grad (fun y : V 4 => -2 * y 0) = fun _ => Pi.single 0 (-2) := by
    funext x j
    simp only [grad, pd_const_mul, pd_proj, Pi.single_apply, eq_comm (a := j)]
    split <;> simp
  funext x
  rw [Input.env, Reduced.params, e, zero_mul]
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl (funext fun _ => (pd_const _).symm)) rfl)

theorem cw_eq [Reduced.ReducedAPI] {v : H}
    (hs : ContDiffAt ℝ 2 i.s.uncurry x)
    (hu : ContDiffAt ℝ 3 i.u.uncurry x)
    (hg : Reduced.Good (i.u.uncurry x))
    (hc : ∀ᶠ y in 𝓝 x, i.constraint y = 0)
    (hf : ∀ᶠ y in 𝓝 x, Reduced.form.resid (i.env y, j2 i.u.uncurry y) = 0)
    (hv : ContDiffAt ℝ 3 v x) :
    (cw i x).resid (j2 (cons i v) x) = dif i (op i v) x := by
  rw [dif, ← inv_mv hg.normC_det ((cw i x).resid _)]
  exact congrArg _ (Reduced.propagate_lin (Filter.EventuallyEq.of_eq (env_params i)) hs
    (contDiffAt_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt) hu hg hc hf hv)

private theorem into {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : V 4} {f : V 4 → E} {g : E → F}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    ContDiffAt ℝ ∞ (fun y => g (f y)) x :=
  hg.comp _ hf

namespace Model
open SmoothBranching.Extensions

variable (hi : Model i P) (t : ℝ)
include hi

theorem good : Reduced.Good (i.u.uncurry (i.tip t)) :=
  hi.fine.good t trivial

theorem cd_env : ContDiffAt ℝ ∞ i.env (i.tip t) :=
  (j1_cd hi.s.contDiffAt le_rfl).prodMk contDiffAt_const

theorem cd1 :
    ContDiffAt ℝ ∞ (fun x => (i.env x, j1 i.u.uncurry x)) (i.tip t) :=
  (hi.cd_env t).prodMk (j1_cd hi.u.contDiffAt le_rfl)

theorem cd_lc : ContDiffAt ℝ ∞ i.lc (i.tip t) := by
  have d := into ((hi.cd_env t).prodMk (j2_cd hi.u.contDiffAt le_rfl))
    (Reduced.lin_cd (hi.good t))
  exact d

theorem cd_cw : ContDiffAt ℝ ∞ (cw i) (i.tip t) :=
  Reduced.cw_cd (hi.cd1 t) (hi.good t)

variable {v : H}

theorem cd_op (hv : ContDiffAt ℝ ∞ v (i.tip t)) :
    ContDiffAt ℝ ∞ (op i v) (i.tip t) := by
  have d := into ((hi.cd_lc t).prodMk (j2_cd hv le_rfl)) LC.resid_cd.contDiffAt
  exact d

theorem cd_cons (hv : ContDiffAt ℝ ∞ v (i.tip t)) :
    ContDiffAt ℝ ∞ (cons i v) (i.tip t) := by
  have d : ContDiffAt ℝ ∞ Reduced.C (i.env (i.tip t), j1 i.u.uncurry (i.tip t)) :=
    Reduced.C_cd contDiffAt_id (hi.good t)
  exact (into (hi.cd1 t) (d.fderiv_right le_rfl)).clm_apply
    (contDiffAt_const.prodMk (j1_cd hv le_rfl))

theorem cd_metric (hv : ContDiffAt ℝ ∞ v (i.tip t)) :
    ContDiffAt ℝ ∞ (metric i v) (i.tip t) := by
  have d : ContDiffAt ℝ ∞ Reduced.decode (i.u.uncurry (i.tip t)) :=
    Reduced.decode_cd contDiffAt_id
  exact (into hi.u.contDiffAt (d.fderiv_right le_rfl)).clm_apply hv

theorem cd_dif (hv : ContDiffAt ℝ ∞ v (i.tip t)) :
    ContDiffAt ℝ ∞ (dif i v) (i.tip t) :=
  ((Reduced.normC_cd hi.u.contDiffAt (hi.good t)).matrix_inv (hi.good t).normC_det).matrix_mulVec
    ((Reduced.D_cd (hi.cd1 t) (hi.good t)).clm_apply
      (j1_cd ((Reduced.normE_cd hi.u.contDiffAt (hi.good t)).matrix_mulVec hv) le_rfl))

theorem cd_side (hv : ContDiffAt ℝ ∞ v (i.tip t)) :
    ContDiffAt ℝ ∞ (fun x => (cw i x).resid (j2 (cons i v) x)) (i.tip t) := by
  have d := into ((hi.cd_cw t).prodMk (j2_cd (hi.cd_cons t hv) le_rfl))
    LC.resid_cd.contDiffAt
  exact d

end Model

theorem flat_of_frequently {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hd : ∀ t, ContDiffAt ℝ ∞ f (i.tip t))
    (hf : ∀ t, ∃ᶠ x in 𝓝 (i.tip t), f =ᶠ[𝓝 x] fun _ => 0) :
    Flat i f := by
  intro t n
  apply tendsto_nhds_unique_of_frequently_eq
    ((hd t).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)) tendsto_const_nhds
  refine (hf t).mono fun x hx => ?_
  exact (hx.iteratedFDeriv ℝ n).eq_of_nhds.trans (congrFun iteratedFDeriv_fun_zero x)

theorem Model.flat_cw [Reduced.ReducedAPI] (hi : Model i P) (hr : Rich i)
    {v : H} (hv : ContDiff ℝ ∞ v) :
    Flat i (fun x => (cw i x).resid (j2 (cons i v) x) - dif i (op i v) x) := by
  apply flat_of_frequently fun t => (hi.cd_side t hv.contDiffAt).sub
    (hi.cd_dif t (hi.cd_op t hv.contDiffAt))
  intro t
  apply (mem_closure_iff_frequently.mp (hr t)).mp
  have hg := hi.u.continuous.continuousAt.tendsto.eventually
    (Reduced.isOpen_good.eventually_mem (hi.good t))
  filter_upwards [hg.eventually_nhds] with x hgx hx
  filter_upwards [hgx, isOpen_interior.eventually_mem hx] with y hgy hy
  have e := mem_interior_iff_mem_nhds.mp hy
  apply sub_eq_zero.mpr
  exact cw_eq (hi.s.contDiffAt.of_le (by decide)) (hi.u.contDiffAt.of_le (by decide))
    hgy (eventually_mem_set.mpr e |>.mono fun _ h => h.2)
    (eventually_mem_set.mpr e |>.mono fun _ h => h.1)
    (hv.contDiffAt.of_le (by decide))

/-! ## Linearity and deck action -/

section

variable (i) {u v : H}

theorem op_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    op i (u + v) = op i u + op i v := by
  funext x
  rw [op, j2_add (hu.contDiffAt.of_le (by decide)) (hv.contDiffAt.of_le (by decide)),
    LC.resid_add]
  rfl

theorem op_smul (r : ℝ) (u : H) :
    op i (r • u) = r • op i u := by
  funext x
  rw [op, j2_smul, LC.resid_smul]
  rfl

theorem cons_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    cons i (u + v) = cons i u + cons i v := by
  funext x
  simp only [Pi.add_apply, cons,
    j1_add (hu.contDiffAt.differentiableAt (by decide))
      (hv.contDiffAt.differentiableAt (by decide)), ← map_add, Prod.mk_add_mk, add_zero]

theorem cons_smul (r : ℝ) (u : H) :
    cons i (r • u) = r • cons i u := by
  funext x
  rw [cons, j1_smul, Pi.smul_apply, cons, ← map_smul, Prod.smul_mk _ (0 : Reduced.Param), smul_zero]

theorem op_neg (u : H) : op i (-u) = -op i u := by simpa using op_smul i (-1) u

theorem cons_neg (u : H) : cons i (-u) = -cons i u := by simpa using cons_smul i (-1) u

theorem op_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    op i (u - v) = op i u - op i v := by
  rw [sub_eq_add_neg, op_add i (v := -v) hu hv.neg, op_neg, ← sub_eq_add_neg]

theorem cons_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    cons i (u - v) = cons i u - cons i v := by
  rw [sub_eq_add_neg, cons_add i (v := -v) hu hv.neg, cons_neg, ← sub_eq_add_neg]

end

theorem periodic_uncurry {E : Type*} {u : Ground E} (hu : Function.Periodic u P) :
    Function.Periodic u.uncurry (tx P 0) := by
  intro x
  have e : sp (x + tx P 0) = sp x := by ext; simp [sp]
  simp [Ground.uncurry, hu _, e]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_shift (f : V 4 → E) j p x :
    pd j (fun y => f (y + p)) x = pd j f (x + p) := by
  rw [pd, fderiv_comp_add_right]
  rfl

theorem j1_shift (f : V 4 → E) p x :
    j1 (fun y => f (y + p)) x = j1 f (x + p) :=
  Prod.ext rfl (funext fun j => pd_shift f j p x)

theorem j2_shift (f : V 4 → E) p x :
    j2 (fun y => f (y + p)) x = j2 f (x + p) := by
  refine Prod.ext (j1_shift ..) ?_
  funext j k
  change pd j (pd k _) x = pd j (pd k f) _
  rw [funext (pd_shift f k p), pd_shift]

variable {p : V 4} {f : V 4 → E}

theorem j1_periodic (hf : Function.Periodic f p) : Function.Periodic (j1 f) p := by
  intro x; rw [← j1_shift, funext hf]

theorem j2_periodic (hf : Function.Periodic f p) : Function.Periodic (j2 f) p := by
  intro x; rw [← j2_shift, funext hf]

end

section
variable (hi : i.Periodic P)
include hi

theorem env_periodic : Function.Periodic i.env (tx P 0) := by
  intro x
  rw [Input.env, Input.env, j1_periodic (periodic_uncurry hi.s)]

theorem lc_periodic : Function.Periodic i.lc (tx P 0) := by
  intro x
  rw [Input.lc, Input.lc, env_periodic hi, j2_periodic (periodic_uncurry hi.u)]

theorem op_shift (u : H) :
    op i (fun x => u (x + tx P 0)) = fun x => op i u (x + tx P 0) := by
  funext x
  rw [op, op, j2_shift, lc_periodic hi]

theorem cons_shift (u : H) :
    cons i (fun x => u (x + tx P 0)) = fun x => cons i u (x + tx P 0) := by
  funext x
  rw [cons, cons, j1_shift, env_periodic hi, j1_periodic (periodic_uncurry hi.u)]

theorem op_defect {u : Cx H} (hu : ∀ w, ContDiff ℝ ∞ (u w)) (z w : ℂ) :
    op i (defect (tx P 0) z u w) =
    (fun x => op i (u w) (x + tx P 0)) - op i (u (w * z)) := by
  rw [← op_shift hi]
  exact op_sub i ((hu w).comp (contDiff_id.add contDiff_const)) (hu _)

theorem cons_defect {u : Cx H} (hu : ∀ w, ContDiff ℝ ∞ (u w)) (z w : ℂ) :
    cons i (defect (tx P 0) z u w) =
    (fun x => cons i (u w) (x + tx P 0)) - cons i (u (w * z)) := by
  rw [← cons_shift hi]
  exact cons_sub i ((hu w).comp (contDiff_id.add contDiff_const)) (hu _)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : V 4 → E}

private theorem order (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem Flat.add (hu : Flat i u) (hv : Flat i v)
    (du : ∀ t, ContDiffAt ℝ ∞ u (i.tip t)) (dv : ∀ t, ContDiffAt ℝ ∞ v (i.tip t)) :
    Flat i (u + v) := by
  intro t n
  rw [iteratedFDeriv_add_apply ((du t).of_le (order n)) ((dv t).of_le (order n)),
    hu, hv, add_zero]

theorem Flat.smul (hu : Flat i u) (r : ℝ) (du : ∀ t, ContDiffAt ℝ ∞ u (i.tip t)) :
    Flat i (r • u) := by
  intro t n
  rw [iteratedFDeriv_const_smul_apply ((du t).of_le (order n)), hu, smul_zero]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
