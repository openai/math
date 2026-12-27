module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Lifting for a matrix of holomorphic germs

One-variable, finite dimension. Seek a column in a matrix kernel, with
prescribed coordinates off a free set of indices. Near zero (punctured),
if solvable it has a solution of norm bounded by the data times a pole.
We eliminate the free indices one by one, clearing denominators.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.LocalLift
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invariants after eliminating a set of free columns of A. P operates
on candidates: off `s`, it preserves coordinates up to the common denominator
factor h. It preserves ker A and AP is already zero in the columns `s`. -/
private structure Pivot (A P : Matrix ι ι ℂ) (h : ℂ) (s : Finset ι) : Prop where
  ne : h ≠ 0
  off (x : ι → ℂ) (k) : k ∉ s → (P *ᵥ x) k = h * x k
  kernel (x) : A *ᵥ x = 0 → (A * P) *ᵥ x = 0
  kill (j) : j ∈ s → ∀ i, (A * P) i j = 0

private lemma single_coeff (B : Matrix ι ι ℂ) (j i k l : ι) :
    (B * (single j i (1 : ℂ) * B)) k l = B k j * B i l := by
  rw [mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [mul_apply, Matrix.single]
  · intro x _ h
    simp [mul_apply, Matrix.single, Ne.symm h]

private lemma Pivot.step {A P : Matrix ι ι ℂ} {h : ℂ} {s : Finset ι}
    (hp : Pivot A P h s) {i j : ι} (hn : (A * P) i j ≠ 0) :
    Pivot A ((A * P) i j • P - P * (single j i (1 : ℂ) * (A * P)))
      ((A * P) i j * h) (insert j s) where
  ne := mul_ne_zero hn hp.ne
  off x k hk := by
    obtain ⟨hne,hk⟩ : k ≠ j ∧ k ∉ s := by simpa using hk
    rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      Pi.sub_apply, Pi.smul_apply, hp.off _ _ hk, hp.off _ _ hk]
    rw [single_mulVec]
    simp [hne, mul_assoc]
  kernel x hx := by
    rw [mul_sub, mul_smul_comm, ← mul_assoc A P, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec x (A*P), ← mulVec_mulVec x (single _ _ _), hp.kernel x hx]
    simp
  kill k hk l := by
    rw [mul_sub, mul_smul_comm, ← mul_assoc A P, Matrix.sub_apply, Matrix.smul_apply,
      single_coeff, smul_eq_mul]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact sub_eq_zero.mpr (mul_comm _ _)
    · simp [hp.kill k hk]

private lemma Pivot.skip {A P : Matrix ι ι ℂ} {h : ℂ} {s : Finset ι}
    (hp : Pivot A P h s) {j : ι} (hk : ∀ i, (A * P) i j = 0) :
    Pivot A P h (insert j s) where
  ne := hp.ne
  kernel := hp.kernel
  off x k hk := hp.off x k (fun he => hk (Finset.mem_insert_of_mem he))
  kill k h := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hk
    · exact hp.kill k h

private lemma eliminate {A : ℂ → Matrix ι ι ℂ} (ha : AnalyticAt ℂ A 0) (s : Finset ι) :
    ∃ (P : ℂ → Matrix ι ι ℂ) (h : ℂ → ℂ),
      AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ h 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), Pivot (A z) (P z) (h z) s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => 1, analyticAt_const, analyticAt_const,
      Eventually.of_forall fun _ => ⟨one_ne_zero, by simp, by simp, by simp⟩⟩
  | @insert j s _ ih =>
    obtain ⟨P,h,hP,hh,hp⟩ := ih
    let f (i : ι) (z : ℂ) := (A z * P z) i j
    by_cases hz : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), f i z = 0
    · exact ⟨P,h,hP,hh,
        (hp.and (eventually_all.mpr hz |>.filter_mono nhdsWithin_le_nhds)).mono
          fun _ h => h.1.skip h.2⟩

    · obtain ⟨i,hz⟩ := not_forall.mp hz
      have hf : AnalyticAt ℂ (f i) 0 :=
        ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp (ha.mul hP)
      have nz := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hz
      refine ⟨fun z => f i z • P z - P z * (single j i (1:ℂ) * (A z * P z)),
        _, ?_, hf.mul hh, (hp.and nz).mono fun _ h => h.1.step h.2⟩
      exact (hf.smul hP).sub (hP.mul (analyticAt_const.mul (ha.mul hP)))

private lemma Pivot.lift {A P : Matrix ι ι ℂ} {h : ℂ} {s : Finset ι}
    (hp : Pivot A P h s)
    (x : ι → ℂ) (hex : ∃ y, (∀ i, i ∉ s → y i = x i) ∧ A *ᵥ y = 0) :
    ∃ y, (∀ i, i ∉ s → y i = x i) ∧ A *ᵥ y = 0 ∧
      ‖y‖ ≤ ‖P‖ / ‖h‖ * ‖x‖ := by
  refine ⟨h⁻¹ • (P *ᵥ x), ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.smul_apply, hp.off _ _ hi, smul_eq_mul, inv_mul_cancel_left₀ hp.ne]
  · obtain ⟨y,e,hy⟩ := hex
    have hxy : (A * P) *ᵥ x = (A * P) *ᵥ y := by
      ext j
      apply Finset.sum_congr rfl
      intro i _
      beta_reduce
      by_cases hi : i ∈ s
      · rw [hp.kill i hi, zero_mul, zero_mul]
      · rw [e i hi]
    rw [mulVec_smul, mulVec_mulVec, hxy, hp.kernel y hy, smul_zero]
  · rw [norm_smul, norm_inv, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.linfty_opNorm_mulVec x) (by positivity)

private lemma pole {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z ≠ 0)
    {f : ℂ → ℝ} (hf : ContinuousAt f 0) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z / ‖h z‖ ≤ (‖z‖^N)⁻¹ := by
  have hz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0 := by
    intro h0
    obtain ⟨z,hn,hz⟩ := (hne.and (h0.filter_mono nhdsWithin_le_nhds)).exists
    exact hn hz
  obtain ⟨n,g,hg,hg0,he⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  refine ⟨n+1, ?_⟩
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ * f z < ‖g z‖ :=
    Tendsto.eventually_lt (continuousAt_id.norm.mul hf) hg.continuousAt.norm (by simpa using hg0)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (he.and hs),
      hne, self_mem_nhdsWithin] with z hes hn hz
  have : z ≠ 0 := hz
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    hes.1, sub_zero, norm_smul, norm_pow, one_mul,
    mul_comm (f z), pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hes.2.le (by positivity)

/-- Uniform lifting bound for analytic kernel constraints. -/
public theorem analytic_kernel_lift {A : ℂ → Matrix ι ι ℂ}
    (ha : AnalyticAt ℂ A 0) (s : Finset ι) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x : ι → ℂ,
      (∃ y, (∀ i, i ∉ s → y i = x i) ∧ A z *ᵥ y = 0) →
      ∃ y, (∀ i, i ∉ s → y i = x i) ∧ A z *ᵥ y = 0 ∧
        ‖y‖ ≤ (‖z‖ ^ N)⁻¹ * ‖x‖ := by
  obtain ⟨P,h,hP,hh,hp⟩ := eliminate ha s
  obtain ⟨N,hN⟩ := pole hh (hp.mono fun _ h => h.ne) hP.continuousAt.norm
  use N
  filter_upwards [hp,hN] with z hp hN x hex
  obtain ⟨y,hy,he,hb⟩ := hp.lift x hex
  exact ⟨y,hy,he,hb.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩

/-- Variant with selected output rows. -/
public theorem analytic_mask_lift {A : ℂ → Matrix ι ι ℂ}
    (ha : AnalyticAt ℂ A 0) (s : Finset ι) (p : ι → Prop) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x : ι → ℂ,
      (∃ y, (∀ i, i ∉ s → y i = x i) ∧ ∀ i, p i → (A z *ᵥ y) i = 0) →
      ∃ y, (∀ i, i ∉ s → y i = x i) ∧
        (∀ i, p i → (A z *ᵥ y) i = 0) ∧ ‖y‖ ≤ (‖z‖ ^ N)⁻¹ * ‖x‖ := by
  classical
  let d := diagonal fun i => if p i then (1:ℂ) else 0
  let B z := d * A z
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.mul ha
  have e (z) (x) : B z *ᵥ x = 0 ↔ ∀ i, p i → (A z *ᵥ x) i = 0 := by
    simp [B, d, ← mulVec_mulVec, funext_iff, mulVec_diagonal]
  simpa only [e] using analytic_kernel_lift hB s

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.LocalLift
