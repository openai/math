module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec

/-!
# Estimates and execution for the gate kernel

See Cc, Cn, Cs and V. Pre-Annual: on the station given by a trial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Stab Code EAlg Param Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Colors]

/-- Leading gate coefficient on trial stations: bounded coefficients,
stability under a twist, and computability in trial workloads. -/
class KernelOK : Prop where
  bound [Scale] {t : Hy Trial} {g : Hy Gate} :
    Trial.Live t → Ev (g ∈ circuit.gates) → ∀ v : Hy (Fin 4 → Ten ℂ),
    ‖kick (factory t.req) g v‖ ≲[Budget.level YY] ∏ i, ‖v i‖
  twist [Scale] {t u : Hy Trial} {g : Hy Gate} :
    Trial.Live t → Trial.Live u → Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
    Ev (g ∈ circuit.gates) → ∀ v : Hy (Fin 4 → Ten ℂ),
      ‖kick (factory t.req) g v - kick (factory u.req) g v‖ ≲[sub]
        hh ^ (0.8 : ℝ) * ∏ i, ‖v i‖
  comp [Session] {p : Precision} {W : Work} {t : Var Trial} {g : Hy Gate}
    {v : Var (Fin 4 → Ten ℂ)} :
    Trial.Feasible p W t → Ev (g ∈ circuit.gates) → Comp (plan p) W v →
    Comp (plan p) W (kick (factory t.req) g v)

end

/-! ## Cost estimates -/

theorem sum_bound {ι E : Type*} [SeminormedAddCommGroup E] {b : Budget} {r : Hy ℝ}
    {x : Hy (ι → E)} (s : Finset ι) (hx : ∀ i : ι, ‖x i‖ ≲[b] r) :
    ‖∑ i ∈ s, x i‖ ≲[b] r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact .zero
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _)))
      ((hx i).add ih)

theorem prod_cost {ι : Type*} [Scale] (ok : Scale.Ok)
    {x d : Hy (ι → ℝ)} (s : Finset ι)
    (hx : ∀ i : ι, x i ≲[sub] hh ^ d i) :
    (∏ i ∈ s, x i) ≲[sub] hh ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
    exact .refl _
  | @insert i s h ih =>
    simp only [Finset.prod_insert h, Finset.sum_insert h]
    exact ((hx i).mul ih).trans (.of_ev_eq (ok.pos.mono fun e => (Real.rpow_add e _ _).symm))

theorem multilinear_diff {ι E F : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup E] [Module ℂ E] [NormedAddCommGroup F] [Module ℂ F]
    [Scale] (ok : Scale.Ok) {T : Hy (MultilinearMap ℂ (fun _ : ι => E) F)}
    (h : ∀ v : Hy (ι → E), ‖T v‖ ≲[sub] ∏ i, ‖v i‖)
    {d : Hy (ι → ℝ)} {e : Hy ℝ} {u v : Hy (ι → E)}
    (hu : ∀ i : ι, ‖u i‖ ≲[sub] hh ^ d i)
    (hv : ∀ i : ι, ‖v i‖ ≲[sub] hh ^ d i)
    (h' : ∀ i : ι, ‖u i - v i‖ ≲[sub] hh ^ (d i + e)) :
    ‖T u - T v‖ ≲[sub] hh ^ ((∑ i, d i) + e) := by
  let w : Hy (ι → ι → E) :=
    fun i j => if j < i then u j else if i = j then u j - v j else v j
  have hw : Ev (‖T u - T v‖ = ‖∑ i, T (w i)‖) := .of_forall (congrArg _ (by
    simpa [w] using T.map_sub_map_piecewise u v Finset.univ))
  refine .trans (.of_ev_eq hw) (sum_bound _ fun i => (h (w i)).trans ?_)
  let d' : Hy (ι → ℝ) := fun j => d j + if i = j then e else 0
  have hd (j : ι) : ‖w i j‖ ≲[sub] hh ^ d' j := by
    obtain rfl | ne := eq_or_ne i j
    · simpa [w, d'] using h' i
    by_cases lt : j < i
    · simpa [w, d', ne, lt] using hu j
    · simpa [w, d', ne, lt] using hv j
  simpa only [d', Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using prod_cost ok Finset.univ hd

namespace KernelOK

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Colors] [KernelOK]
    [Scale] {t u : Hy Trial} {g : Hy Gate} {v v' : Hy (Fin 4 → Ten ℂ)} {d : Hy (Fin 4 → ℝ)}

theorem cost (ht : Trial.Live t) (hg : Ev (g ∈ circuit.gates))
    (hv : ∀ i : Fin 4, ‖v i‖ ≲[sub] hh ^ d i) :
    ‖kick (factory t.req) g v‖ ≲[sub] hh ^ (∑ i, d i) :=
  ((bound ht hg v).mono level_le_sub).trans (prod_cost ht.ok _ hv)

theorem diff {e : Hy ℝ} (ht : Trial.Live t) (hg : Ev (g ∈ circuit.gates))
    (hv : ∀ i : Fin 4, ‖v i‖ ≲[sub] hh ^ d i)
    (hv' : ∀ i : Fin 4, ‖v' i‖ ≲[sub] hh ^ d i)
    (hv'' : ∀ i : Fin 4, ‖v i - v' i‖ ≲[sub] hh ^ (d i + e)) :
    ‖kick (factory t.req) g v - kick (factory t.req) g v'‖ ≲[sub] hh ^ ((∑ i, d i) + e) :=
  multilinear_diff ht.ok (T := kickM (factory t.req) g)
    (fun w => (bound ht hg w).mono level_le_sub) hv hv' hv''

end KernelOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
