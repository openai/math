module

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Bounds for compact integrals

Along with differentiation under the integral in partial coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
open Filter Topology MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed

universe u
variable {X E : Type u} {Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem jnorm_partial_left {f : X × Y → E} {x : X} {y : Y} {k : ℕ}
    (hf : ContDiffAt ℝ k f (x, y)) :
    jnorm k (fun z => f (z, y)) x ≤ jnorm k f (x, y) := by
  let L := ContinuousLinearMap.inl ℝ X Y
  have e (z : X) : (0, y) + L z = (z, y) := Prod.ext (zero_add _) (add_zero _)
  have h : ContDiffAt ℝ k (fun v => f ((0, y) + v)) (L x) := by
    refine ContDiffAt.comp (f := fun v => (0, y) + v) (g := f) _ ?_
      (contDiffAt_const.add contDiffAt_id)
    rwa [e]
  have hj := jnorm_comp_clm L h
  rw [jnorm_comp_add_left, e, max_eq_left (ContinuousLinearMap.norm_inl_le_one ..),
    one_pow, one_mul] at hj
  simpa only [e] using hj

variable [MeasurableSpace Y] [OpensMeasurableSpace Y]

section
open SmoothBranching.Extensions

variable {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {K : Set Y}

theorem jnorm_setIntegral_compact {f : X → Y → E} {x : X} {k : ℕ} {C : ℝ}
    (hK : IsCompact K)
    (hf : ∀ y ∈ K, ContDiffAt ℝ k (Function.uncurry f) (x, y))
    (hb : ∀ y ∈ K, jnorm k (fun z => f z y) x ≤ C) :
    jnorm k (fun z => ∫ y in K, f z y ∂μ) x ≤ C * μ.real K := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [iteratedFDeriv_setIntegral_compact hK (fun y hy => (hf y hy).of_le (by exact_mod_cast hj))]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy =>
    (iteratedFDeriv_le_jnorm hj).trans (hb y hy)

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
private theorem diffX {f : X → Y → E} {x : X} {y : Y} {n m : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, y)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : X × Y => fderiv ℝ (fun z => f z p.2) p.1) (x, y) := by
  exact ContDiffAt.fderiv (f := fun p : X × Y => fun z => f z p.2)
    (hf.comp ((x, y), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    contDiffAt_fst hm

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → Y → E} {x : ι → ℝ}

theorem pd_setIntegral_compact (hK : IsCompact K)
    (hf : ∀ y ∈ K, ContDiffAt ℝ 1 (Function.uncurry f) (x, y)) (i : ι) :
    pd i (fun z => ∫ y in K, f z y ∂μ) x =
      ∫ y in K, pd i (fun z => f z y) x ∂μ := by
  unfold pd
  rw [(hasFDerivAt_setIntegral_compact hK hf).fderiv]
  refine ContinuousLinearMap.integral_apply ?_ _
  refine ContinuousOn.integrableOn_compact hK fun y hy => ?_
  exact ((diffX (m := 0) (hf y hy) le_rfl).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- Partial derivatives in the first argument, depending on a parameter. -/
theorem contDiffAt_pds_param {y : Y} {n m : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, y))
    (l : List ι) (hm : m + l.length ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun z w => pds l (fun a => f a w) z) (x, y) := by
  induction l generalizing m with
  | nil => exact hf.of_le (by simpa using hm)
  | cons i l ih =>
    have h : m + 1 + l.length ≤ n := by
      simpa only [add_assoc, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_comm (l.length : ℕ∞ω) 1] using hm
    exact (diffX (ih h) le_rfl).clm_apply contDiffAt_const

theorem pds_setIntegral_compact (hK : IsCompact K)
    (l : List ι) (hf : ∀ y ∈ K, ContDiffAt ℝ l.length (Function.uncurry f) (x, y)) :
    pds l (fun z => ∫ y in K, f z y ∂μ) x =
      ∫ y in K, pds l (fun z => f z y) x ∂μ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have he : ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ContDiffAt ℝ l.length (Function.uncurry f) (z, y) :=
      hK.eventually_forall_of_forall_eventually fun y hy =>
        ((hf y hy).of_le (by simp)).eventually (by simp)
    have hp : pds l (fun z => ∫ y in K, f z y ∂μ) =ᶠ[𝓝 x]
        fun z => ∫ y in K, pds l (fun a => f a y) z ∂μ :=
      he.mono fun _ hz => ih hz
    refine (hp.pd i).eq_of_nhds.trans ?_
    exact pd_setIntegral_compact hK (fun y hy =>
      contDiffAt_pds_param (hf y hy) l (by simp [add_comm])) i

end
namespace Ultra

variable {b : Budget} {k : Hy ℕ} {A : Hy ℝ} {x : Hy X}

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
theorem JetAt.partial_left {f : Hy (X × Y → E)} {y : Hy Y}
    (hf : JetAt b k A f (x, y)) : JetAt b k A (fun z => f (z, y)) x := by
  apply of_bound hf.bound
  filter_upwards [hf.cd] with i hi
  exact ⟨hi.comp x (contDiffAt_id.prodMk contDiffAt_const), jnorm_partial_left hi⟩

variable {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
variable {f : Hy (X → Y → E)} {K : Hy (Set Y)}

theorem JetAt.setIntegral_compact' (hK : Ev (IsCompact K))
    (hc : ∀ y : Hy Y, Ev (y ∈ K) → Ev (ContDiffAt ℝ k (Function.uncurry f) (x, y)))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) → JetAt b k A (fun z => f z y) x) :
    JetAt b k (A * μ.real K) (fun z => ∫ y in K, f z y ∂μ) x := by
  obtain ⟨C, hb, _, hC⟩ := jetAt_uniform b (· ∈ K) (fun _ => k) (fun _ => A)
    (fun y z => f z y) (fun _ => x) hf
  apply of_bound ((hb.mul_left (.abs (.refl A))).mul (.refl (μ.real K)))
  have hc' : Ev (∀ y ∈ K, ContDiffAt ℝ k (Function.uncurry f) (x, y)) :=
    ev_forall.mpr fun y => ev_imp.mpr (hc y)
  filter_upwards [hK, hC, hc'] with i hK hC hc
  exact ⟨contDiffAt_setIntegral_compact hK hc (by simp),
    jnorm_setIntegral_compact hK hc (fun y hy => (hC y hy).2)⟩

theorem JetAt.setIntegral_compact (hK : Ev (IsCompact K))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) → JetAt b k A (Function.uncurry f) (x, y)) :
    JetAt b k (A * μ.real K) (fun z => ∫ y in K, f z y ∂μ) x :=
  setIntegral_compact' hK (fun y hy => (hf y hy).cd) fun y hy => (hf y hy).partial_left

theorem AllJetAt.setIntegral_compact (hK : Ev (IsCompact K))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) → AllJetAt b A (Function.uncurry f) (x, y)) :
    AllJetAt b (A * μ.real K) (fun z => ∫ y in K, f z y ∂μ) x :=
  fun n => JetAt.setIntegral_compact hK fun y hy => hf y hy n

end Ultra

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
