module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Square root resolution

Averaging data in $C^{2k}$ over the two branches of a square root gives
$C^k$. Induct on $k$, using the odd-part secant for the normal derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SquareRoot

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public def lift (f : E × ℝ → F) (p : E × ℝ) : F :=
  (2⁻¹ : ℝ) • (f (p.1, √p.2) + f (p.1, -√p.2))

omit [NormedSpace ℝ E] in
lemma continuous_lift {f : E × ℝ → F} (h : Continuous f) :
    Continuous (lift f) :=
  continuous_const.smul <| (h.comp (continuous_fst.prodMk continuous_snd.sqrt)).add
    (h.comp (continuous_fst.prodMk continuous_snd.sqrt.neg))

/-! ## Vertical secant -/

@[expose] public def divide (f : E × ℝ → F) (p : E × ℝ) : F :=
  ∫ t in (0:ℝ)..1, deriv (fun r => f (p.1,r)) (t * p.2)

section
variable {f : E × ℝ → F} {x : E}

public lemma smul_divide [CompleteSpace F]
    (hf : ∀ r, ContDiffAt ℝ 1 f (x,r)) (r : ℝ) :
    r • divide f (x,r) = f (x,r) - f (x,0) := by
  have h : ContDiff ℝ 1 (fun r => f (x,r)) := contDiff_iff_contDiffAt.mpr fun r =>
    (hf r).comp r (contDiffAt_const.prodMk contDiffAt_id)
  rw [divide, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  exact intervalIntegral.integral_deriv_eq_sub (fun _ _ => h.differentiable one_ne_zero _)
    (h.continuous_deriv_one.intervalIntegrable _ _)

public lemma divide_cd {k : ℕ∞ω} (hk : k ≠ ω)
    (hf : ∀ r, ContDiffAt ℝ (k + 1) f (x,r)) (r : ℝ) :
    ContDiffAt ℝ k (divide f) (x,r) := by
  unfold divide
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine contDiffAt_setIntegral_compact isCompact_Icc (fun t _ => ?_) hk
  exact (ContDiffAt.fderiv (f := fun p : (E × ℝ) × ℝ => fun r => f (p.1.1,r))
    ((hf _).comp (((x,r),t),t*r) (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd))
    (contDiffAt_snd.mul contDiffAt_fst.snd) le_rfl).clm_apply contDiffAt_const

end

/-! ## Derivative recurrence -/

/-- Descending this gives the derivative on the half-space interior.
Tangential slots are ordinary derivatives. The normal slot uses the
derivative's vertical secant so the recurrence has no singularity. -/
@[expose] public def step (f : E × ℝ → F) (p : E × ℝ) : E × ℝ →L[ℝ] F :=
  (fderiv ℝ f p).comp ((.fst .. : E × ℝ →L[ℝ] E).prod 0) +
  (2⁻¹ : ℝ) • (divide (fderiv ℝ f) p).comp (.prod 0 (.snd ..))

lemma step_cd {k : ℕ∞ω} (hk : k ≠ ω)
    {f : E × ℝ → F} (hf : ContDiff ℝ (k + 1 + 1) f) :
    ContDiff ℝ k (step f) :=
  have hg := hf.fderiv_right le_rfl
  have hd : ContDiff ℝ k (divide (fderiv ℝ f)) :=
    contDiff_iff_contDiffAt.mpr fun _ => divide_cd hk (fun _ => hg.contDiffAt) _
  ((hg.of_le le_self_add).clm_comp contDiff_const).add
    ((hd.clm_comp contDiff_const).const_smul _)

variable [CompleteSpace F]

public lemma differential {f : E × ℝ → F} {x : E} {t : ℝ}
    (hf : ∀ r, ContDiffAt ℝ (1 + 1) f (x,r)) (ht : 0 < t) :
    HasFDerivAt (lift f) (lift (step f) (x,t)) (x,t) := by
  let g := fderiv ℝ f
  let B := divide g
  have eq (r : ℝ) : g (x, r) = g (x, 0) + r • B (x, r) :=
    sub_eq_iff_eq_add'.mp (smul_divide (fun r => (hf r).fderiv_right le_rfl) r).symm
  have d (r) : HasFDerivAt f (g (x,r)) (x,r) :=
    ((hf r).differentiableAt (by simp)).hasFDerivAt
  have hp := (d _).comp (f := fun p : E × ℝ => (p.1, √p.2)) (x,t)
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sqrt ht.ne'))
  have hm := (d _).comp (f := fun p : E × ℝ => (p.1, -√p.2)) (x,t)
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sqrt ht.ne').neg)
  refine ((hp.add hm).const_smul (2⁻¹ : ℝ)).congr_fderiv ?_
  apply congrArg ((2⁻¹ : ℝ) • ·)
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  let a := 1 / (2 * √t)
  change g (x, √t) (u, a * v) + g (x, -√t) (u, -(a * v)) =
    (g (x, √t) (u, 0) + (2⁻¹ : ℝ) • B (x, √t) (0, v)) +
    (g (x, -√t) (u, 0) + (2⁻¹ : ℝ) • B (x, -√t) (0, v))
  have split (r c : ℝ) (hc : c * r = 2⁻¹) :
      g (x, r) (u, c * v) = g (x, r) (u, 0) +
        (c • g (x, 0) (0, v) + (2⁻¹ : ℝ) • B (x, r) (0, v)) := by
    rw [show (u, c * v) = (u, 0) + c • ((0, v) : E × ℝ) by ext <;> simp, map_add, map_smul]
    congr 1
    rw [eq r, add_apply, smul_apply, smul_add, smul_smul, hc]
  have ha : a * √t = 2⁻¹ := by
    have ht' : 0 < √t := Real.sqrt_pos.mpr ht
    simp only [a, one_div, mul_inv_rev]
    rw [mul_right_comm, inv_mul_cancel₀ ht'.ne', one_mul]
  rw [split _ _ ha, ← neg_mul, split _ _ ((neg_mul_neg ..).trans ha), neg_smul]
  abel

/-! ## Resolution -/

lemma resolution {f : E × ℝ → F} {k : ℕ} (hf : ContDiff ℝ ↑(2 * k) f) :
    ContDiffOn ℝ k (lift f) (univ ×ˢ Ici 0) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuous_lift hf.continuous).continuousOn
  | succ k ih =>
    rw [show 2 * k.succ = 2 * k + 1 + 1 by omega, Nat.cast_succ, Nat.cast_succ] at hf
    have hJ := step_cd (WithTop.coe_ne_top) hf
    have d (p : E × ℝ) (hp : 0 < p.2) :=
      differential (x := p.1) (fun _ => (hf.of_le (by gcongr; simp)).contDiffAt) hp
    let S : Set (E × ℝ) := univ ×ˢ Ioi 0
    have ho : IsOpen S := isOpen_univ.prod isOpen_Ioi
    have hc : Convex ℝ S := convex_univ.prod (convex_Ioi _)
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    refine ⟨_, by rw [insert_eq_of_mem hp]; exact self_mem_nhdsWithin, by simp, _, ?_, ih hJ⟩
    intro z _
    have eq : closure S = univ ×ˢ Ici 0 := by simp [S, closure_prod_eq]
    rw [← eq]
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (d y hy.2).differentiableAt.differentiableWithinAt) hc ho
      (fun _ _ => (continuous_lift hf.continuous).continuousWithinAt)
      ((continuous_lift hJ.continuous).continuousWithinAt.tendsto.congr'
        (mem_of_superset self_mem_nhdsWithin fun y hy => (d y hy.2).fderiv.symm))

variable [FiniteDimensional ℝ E]

public lemma resolve {f : E × ℝ → F} {k : ℕ} {z : E × ℝ} (hz : 0 ≤ z.2)
    (hp : ContDiffAt ℝ ↑(2 * k) f (z.1, √z.2))
    (hm : ContDiffAt ℝ ↑(2 * k) f (z.1, -√z.2)) :
    ContDiffWithinAt ℝ k (lift f) (univ ×ˢ Ici 0) z := by
  let K : Set (E × ℝ) := {(z.1, √z.2), (z.1, -√z.2)}
  let U := {p | ContDiffAt ℝ ↑(2 * k) f p}
  have hk : (↑(2 * k) : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  have hc : IsClosed K := ((finite_singleton _).insert _).isClosed
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h hk.ne
  have hs : K ⊆ U := insert_subset hp (singleton_subset_iff.mpr hm)
  obtain ⟨g, hg, he⟩ := PDE.exists_global_contDiff hk.le hc ho hs
    (f := f) (fun _ h => ContDiffAt.contDiffWithinAt h)
  have e : lift f =ᶠ[𝓝 z] lift g := by
    filter_upwards [
      (continuous_fst.prodMk continuous_snd.sqrt).continuousAt.eventually
        (he _ (mem_insert ..)),
      (continuous_fst.prodMk continuous_snd.sqrt.neg).continuousAt.eventually
        (he _ (mem_insert_of_mem _ rfl))] with p h h'
    exact congrArg ((2⁻¹ : ℝ) • ·) (congrArg₂ (· + ·) h.symm h'.symm)
  exact (resolution hg z ⟨trivial, hz⟩).congr_of_eventuallyEq
    (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SquareRoot
