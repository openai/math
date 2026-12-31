module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Exact identities for quantization and mollification

No estimates on symbols are needed here. We give the coefficient formulas
for quantization, exact identities (in particular adjoint at coefficient
level), and continuity and time-derivative formulas for varying symbols.
Similarly we give the integral formulas and parameter dependence for
mollification. The estimates live in separate files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ}

namespace Moll

/-! ## Averaging kernel -/

def ball (n : ℕ) : Set (PS n) := Metric.closedBall 0 (radius n)

theorem ball_compact (n : ℕ) : IsCompact (ball n) := isCompact_closedBall ..

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem kernel_spec (n : ℕ) : IsKernel (kernel n) := by
  let p : ContDiffBump (0 : PS n) :=
    ⟨radius n / 2, radius n, half_pos (radius_pos _), half_lt_self (radius_pos _)⟩
  apply Classical.epsilon_spec
  refine ⟨p.normed volume, p.contDiff_normed, ?_, p.integral_normed⟩
  rw [p.support_normed_eq]
  exact Metric.ball_subset_closedBall

theorem kernel_vanish {z : PS n} (hz : z ∉ ball n) : kernel n z = 0 :=
  not_not.mp (fun h => hz ((kernel_spec n).2.1 h))

theorem kernel_cont : Continuous (kernel n) := (kernel_spec n).1.continuous

def mean (n : ℕ) : (PS n → ℂ) →ₗ[ℂ] ℂ :=
  hintegral volume ∘ₗ diagOp (fun h => (kernel n h : ℂ))

theorem mean_integral {f : PS n → ℂ} (hf : ContinuousOn f (ball n)) :
    mean n f = ∫ u, kernel n u • f u := by
  refine hintegral_eq _ ((integrableOn_iff_integrable_of_support_subset ?_).mp
    ((kernel_cont.continuousOn.smul hf).integrableOn_compact (ball_compact n)))
  exact fun u hu => not_not.mp fun h => hu (show kernel n u • f u = 0 by rw [kernel_vanish h, zero_smul])

theorem mean_eq {f : PS n → ℂ} (hf : ContinuousOn f (ball n)) :
    mean n f = ∫ u in ball n, kernel n u • f u := by
  rw [mean_integral hf]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ h => by rw [kernel_vanish h, zero_smul])).symm

theorem mean_const (c : ℂ) : mean n (fun _ => c) = c := by
  rw [mean_integral continuousOn_const, integral_smul_const, (kernel_spec n).2.2, one_smul]

def coeff (N i : ℕ) : ℝ := -((-1 : ℝ) ^ i * N.choose i)

theorem avg_apply (ρ δ r) (f : PS n → ℂ) (z) :
    avg ρ δ r f z = mean n (fun u => f (symZoom ρ δ z (r • u))) := rfl

theorem raw_apply (ρ δ N) (f : PS n → ℂ) (z) :
    raw ρ δ N f z =
      ∑ i ∈ Finset.Icc 1 N, coeff N i • avg ρ δ (i / (N : ℝ)) f z := by
  simp [raw, coeff, Complex.real_smul, Finset.sum_apply]

theorem refl_apply (f : PS n → ℂ) (z) : refl f z = f (z.1, -z.2) := rfl

theorem refl_refl (f : PS n → ℂ) : refl (refl f) = f := by funext z; simp [refl_apply]

end Moll
open Moll

variable {I J : Type} {N : ℕ}

theorem mollC_apply (ρ δ N) (f : PS n → ℂ) (z) :
    mollC ρ δ N f z =
      (2 : ℝ)⁻¹ • (raw ρ δ N f z + raw ρ δ N (refl f) (z.1, -z.2)) := by
  simp [mollC, refl_apply, Complex.real_smul]

theorem moll_entry (ρ δ N) (f : MSym n I J) (z j i) :
    moll ρ δ N f z j i = mollC ρ δ N (fun z => f z j i) z := rfl

/-! ## Symmetries (no regularity needed) -/

theorem mollC_refl (ρ δ N) (f : PS n → ℂ) (z) :
    mollC ρ δ N (refl f) z = mollC ρ δ N f (z.1, -z.2) := by
  simp [mollC_apply, refl_refl, add_comm]

namespace Moll

theorem mean_conj (f : PS n → ℂ) :
    mean n (fun u => conj (f u)) = conj (mean n f) := by
  change hintegral _ (fun u => kernel n u • conj (f u)) =
    star (hintegral _ (fun u => kernel n u • f u))
  rw [← hintegral_star]
  exact congrArg _ (funext fun _ => (star_smul ..).symm)

private lemma conj_smul (r : ℝ) (z : ℂ) : conj (r • z) = r • conj z := star_smul ..

theorem raw_conj (ρ δ N) (f : PS n → ℂ) (z) :
    raw ρ δ N (fun u => conj (f u)) z = conj (raw ρ δ N f z) := by
  simp only [raw_apply, avg_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mean_conj, Moll.conj_smul]

end Moll

theorem mollC_conj (ρ δ N) (f : PS n → ℂ) (z) :
    mollC ρ δ N (fun u => conj (f u)) z = conj (mollC ρ δ N f z) := by
  rw [mollC_apply, mollC_apply, raw_conj, Moll.conj_smul, map_add]
  rw [← raw_conj _ _ _ (refl f)]
  rfl

theorem moll_conjTranspose (ρ δ N) (f : MSym n I J) (z) :
    moll ρ δ N (fun u => (f u)ᴴ) z = (moll ρ δ N f z)ᴴ := by
  ext i j
  exact mollC_conj _ _ _ (fun u => f u j i) z

namespace Moll

theorem per_refl {f : PS n → ℂ} (hf : ∀ ξ, TPer fun x => f (x, ξ)) :
    ∀ ξ, TPer fun x => refl f (x, ξ) := fun ξ => hf (-ξ)

theorem per_avg {f : PS n → ℂ} (hf : ∀ ξ, TPer fun x => f (x, ξ)) (ρ δ r) :
    ∀ ξ, TPer fun x => avg ρ δ r f (x, ξ) := by
  intro ξ x k
  simp only [avg_apply, symZoom, zoom]
  exact congrArg _ (funext fun _ => by rw [add_right_comm x]; exact hf ..)

theorem per_raw {f : PS n → ℂ} (hf : ∀ ξ, TPer fun x => f (x, ξ)) (ρ δ N) :
    ∀ ξ, TPer fun x => raw ρ δ N f (x, ξ) := by
  intro ξ x k
  simp only [raw_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (per_avg hf ..)

end Moll

theorem per_mollC {f : PS n → ℂ} (hf : ∀ ξ, TPer fun x => f (x, ξ)) (ρ δ N) :
    ∀ ξ, TPer fun x => mollC ρ δ N f (x, ξ) := by
  intro ξ x k
  simp only [mollC_apply]
  exact congrArg _ (congrArg₂ _ (per_raw hf ..) (per_raw (per_refl hf) ..))

/-! ## Compact integrals with a time derivative -/

section
variable {P S E : Type*} [TopologicalSpace P] [TopologicalSpace S]
variable [NormedAddCommGroup E]
variable {K : Set S} {T : Set P}

theorem uniform_param_on {f : P → S → E} {t : P}
    (hK : IsCompact K) (ht : t ∈ T) (hf : ContinuousOn (Function.uncurry f) (T ×ˢ K))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[T] t, ∀ x ∈ K, ‖f u x - f t x‖ ≤ ε := by
  have h : ∀ᶠ u in 𝓝 t, ∀ x ∈ K, u ∈ T → x ∈ K → ‖f u x - f t x‖ ≤ ε := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc := hf.sub (hf.comp
      ((continuous_const (y := t)).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨ht, h.2⟩))
    have hv : ∀ᶠ z in 𝓝[T ×ˢ K] (t,x), ‖f z.1 z.2 - f t z.2‖ ≤ ε :=
      (hc.norm _ ⟨ht, hx⟩).eventually (ge_mem_nhds (by simpa [Function.uncurry]))
    exact (eventually_nhdsWithin_iff.mp hv).mono fun _ h a b => h ⟨a,b⟩
  exact eventually_nhdsWithin_iff.mpr (h.mono fun _ h ht x hx => h x hx ht hx)

variable [T2Space S] [MeasurableSpace S] [OpensMeasurableSpace S]
variable [NormedSpace ℝ E] {μ : Measure S} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ E] in
private lemma joint_int {f : P → S → E} {t : P}
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ K)) (hK : IsCompact K) (ht : t ∈ T) :
    Integrable (f t) (μ.restrict K) :=
  (hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨ht,h⟩)).integrableOn_compact hK

theorem continuousOn_setIntegral_joint {f : P → S → E}
    (hK : IsCompact K) (hf : ContinuousOn (Function.uncurry f) (T ×ˢ K)) :
    ContinuousOn (fun t => ∫ x in K, f t x ∂μ) T := by
  intro t ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hp, hc⟩ := exists_pos_mul_lt hε (μ.real K)
  filter_upwards [uniform_param_on hK ht hf hp, self_mem_nhdsWithin] with u h hu
  rw [dist_eq_norm, ← integral_sub (joint_int hf hK hu) (joint_int hf hK ht)]
  exact (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h).trans_lt ((mul_comm ..).trans_lt hc)

theorem hasDerivWithinAt_setIntegral_joint {T : Set ℝ} {f g : ℝ → S → E} {t : ℝ}
    (hK : IsCompact K) (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ K))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ K))
    (hd : ∀ u ∈ T, ∀ x ∈ K, HasDerivWithinAt (fun w => f w x) (g u x) T u)
    (ht : t ∈ T) :
    HasDerivWithinAt (fun u => ∫ x in K, f u x ∂μ) (∫ x in K, g t x ∂μ) T t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨c, hp, he⟩ := exists_pos_mul_lt hε (μ.real K)
  obtain ⟨r, hr, hn⟩ := Metric.mem_nhdsWithin_iff.mp (uniform_param_on hK ht hg hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hr), self_mem_nhdsWithin] with u hu hT
  rw [← integral_sub (joint_int hf hK hT) (joint_int hf hK ht), ← integral_smul,
    ← integral_sub (f := fun x => f u x - f t x) (g := fun x => (u-t) • g t x)
      ((joint_int hf hK hT).sub (joint_int hf hK ht))
      ((joint_int hg hK ht).smul (u - t))]
  refine (norm_setIntegral_le_of_norm_le_const (C := c * ‖u - t‖) hK.measure_lt_top ?_).trans ?_
  · intro x hx
    have hv := (convex_ball t r).inter hc.convex
    have d (v) (hv : v ∈ Metric.ball t r ∩ T) :
        HasDerivWithinAt (fun w => f w x - f t x - (w-t) • g t x) (g v x - g t x)
          (Metric.ball t r ∩ T) v := by
      apply HasDerivWithinAt.mono _ Set.inter_subset_right
      refine ((hd _ hv.2 x hx).sub_const _).sub ?_
      simpa only [one_smul, id_eq] using ((hasDerivWithinAt_id v T).sub_const t).smul_const (g t x)
    simpa using hv.norm_image_sub_le_of_norm_hasDerivWithin_le d
      (fun _ h => hn h x hx) ⟨Metric.mem_ball_self hr, ht⟩ ⟨hu, hT⟩
  · rw [mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he.le (norm_nonneg _)

end

/-! ## Parameter dependence of mollification -/

namespace Moll

section
variable {P : Type*} [TopologicalSpace P] {S : Set P}

theorem mean_continuousOn {f : P → PS n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ ball n)) :
    ContinuousOn (fun p => mean n (f p)) S := by
  refine (continuousOn_setIntegral_joint (μ := volume) (f := fun p u => kernel n u • f p u)
    (ball_compact _) ((kernel_cont.comp continuous_snd).continuousOn.smul hf)).congr ?_
  exact fun _ hp => mean_eq (hf.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hp,h⟩))

variable {f : P → PS n → ℂ} {z : P → PS n}
variable (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ))
include hf

theorem refl_continuousOn :
    ContinuousOn (Function.uncurry (fun p => refl (f p))) (S ×ˢ Set.univ) :=
  hf.comp (continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk continuousOn_snd.snd.neg))
    (fun _ h => ⟨h.1,trivial⟩)

omit hf in
private theorem cont_pow (r : ℝ) : Continuous (fun ξ : V n => brk ξ ^ r) :=
  (show Continuous (@brk (Fin n) _) by unfold brk; fun_prop).rpow
    continuous_const (fun _ => .inl (brk_pos _).ne')

private theorem avg_input (hz : ContinuousOn z S) (ρ δ r : ℝ) :
    ContinuousOn (Function.uncurry (fun p u => f p (symZoom ρ δ (z p) (r • u))))
      (S ×ˢ ball n) := by
  have h : ContinuousOn (fun p : P × PS n => z p.1) (S ×ˢ ball n) :=
    hz.comp continuousOn_fst (fun _ h => h.1)
  have k := (continuousOn_const (c := r)).smul (continuousOn_snd (s := S ×ˢ ball n))
  exact hf.comp (continuousOn_fst.prodMk
    ((h.fst.add (((cont_pow (-δ)).comp_continuousOn h.snd).smul k.fst)).prodMk
     (h.snd.add (((cont_pow ρ).comp_continuousOn h.snd).smul k.snd))))
    (fun _ h => ⟨h.1,trivial⟩)

theorem avg_cont (hz : ContinuousOn z S) (ρ δ r) :
    ContinuousOn (fun p => avg ρ δ r (f p) (z p)) S :=
  mean_continuousOn (avg_input hf hz ρ δ r)

theorem raw_cont (hz : ContinuousOn z S) (ρ δ N) :
    ContinuousOn (fun p => raw ρ δ N (f p) (z p)) S := by
  simp only [raw_apply]
  exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.smul (avg_cont hf hz ρ δ _)

end

section
variable {T : Set ℝ} {f g : ℝ → PS n → ℂ} {t : ℝ}

theorem mean_deriv
    (hc : IsPreconnected T) (hf : ContinuousOn (Function.uncurry f) (T ×ˢ ball n))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ ball n))
    (hd : ∀ b ∈ T, ∀ u ∈ ball n, HasDerivWithinAt (fun w => f w u) (g b u) T b)
    (ht : t ∈ T) :
    HasDerivWithinAt (fun w => mean n (f w)) (mean n (g t)) T t := by
  rw [mean_eq (f := g t)
    (hg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨ht,h⟩))]
  refine (hasDerivWithinAt_setIntegral_joint (μ := volume)
    (f := fun w u => kernel n u • f w u) (ball_compact _) hc
    ((kernel_cont.comp continuous_snd).continuousOn.smul hf)
    (g := fun w u => kernel n u • g w u)
    ((kernel_cont.comp continuous_snd).continuousOn.smul hg)
    (fun b hb _ hu => (hd b hb _ hu).const_smul _) ht).congr_of_mem ?_ ht
  exact fun w hw => mean_eq (hf.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hw,h⟩))

variable (hc : IsPreconnected T)
  (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
  (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
  (hd : ∀ b ∈ T, ∀ z, HasDerivWithinAt (fun w => f w z) (g b z) T b) (ht : t ∈ T)
include hc hf hg hd ht

theorem avg_deriv (ρ δ r z) :
    HasDerivWithinAt (fun w => avg ρ δ r (f w) z) (avg ρ δ r (g t) z) T t := by
  simp only [avg_apply]
  exact mean_deriv hc (avg_input hf (continuousOn_const (c := z)) ρ δ r)
    (avg_input hg (continuousOn_const (c := z)) ρ δ r)
    (fun _ hb _ _ => hd _ hb _) ht

theorem raw_deriv (ρ δ N z) :
    HasDerivWithinAt (fun w => raw ρ δ N (f w) z) (raw ρ δ N (g t) z) T t := by
  simp only [raw_apply]
  exact HasDerivWithinAt.fun_sum fun _ _ => (avg_deriv hc hf hg hd ht _ _ _ _).const_smul _

end
end Moll

section
variable {P : Type*} [TopologicalSpace P] {S : Set P}

theorem continuousOn_mollC {f : P → PS n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (ρ δ N) :
    ContinuousOn (Function.uncurry fun p => mollC ρ δ N (f p)) (S ×ˢ Set.univ) := by
  have hg : ContinuousOn (Function.uncurry fun p : P × PS n => f p.1)
      ((S ×ˢ Set.univ) ×ˢ Set.univ) :=
    hf.comp (continuousOn_fst.fst.prodMk continuousOn_snd) (fun _ h => ⟨h.1.1,h.2⟩)
  simp only [Function.uncurry_def, mollC_apply]
  exact continuousOn_const.smul ((raw_cont hg continuousOn_snd _ _ _).add
    (raw_cont (refl_continuousOn hg)
      (continuousOn_snd.fst.prodMk continuousOn_snd.snd.neg) _ _ _))

end

theorem mollC_deriv {T : Set ℝ} {f g : ℝ → PS n → ℂ} {t : ℝ}
    (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ z, HasDerivWithinAt (fun w => f w z) (g u z) T u)
    (ht : t ∈ T) (ρ δ N z) :
    HasDerivWithinAt (fun w => mollC ρ δ N (f w) z) (mollC ρ δ N (g t) z) T t := by
  simp only [mollC_apply]
  exact ((raw_deriv hc hf hg hd ht ..).add (raw_deriv hc (refl_continuousOn hf)
    (refl_continuousOn hg) (fun _ hu _ => hd _ hu _) ht ..)).const_smul _

section
variable {P : Type*} [TopologicalSpace P] {S : Set P} {T : Set ℝ} {t : ℝ}

private theorem matrix_cont {f : P → Matrix J I ℂ} :
    ContinuousOn f S ↔ ∀ j i, ContinuousOn (fun x => f x j i) S := by
  change ContinuousOn (fun x j i => f x j i) S ↔ _
  rw [continuousOn_pi]
  exact forall_congr' (fun _ => continuousOn_pi)

private theorem matrix_dt [Fintype I] {f : ℝ → Matrix J I ℂ} {v : Matrix J I ℂ} :
    HasDerivWithinAt f v T t ↔ ∀ j i, HasDerivWithinAt (fun w => f w j i) (v j i) T t := by
  change HasDerivWithinAt (fun w j i => f w j i) (fun j i => v j i) T t ↔ _
  rw [hasDerivWithinAt_pi]
  exact forall_congr' (fun _ => hasDerivWithinAt_pi)

end

theorem continuousOn_moll {P : Type*} [TopologicalSpace P] {S : Set P}
    {f : P → MSym n I J}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (ρ δ N) :
    ContinuousOn (Function.uncurry fun p => moll ρ δ N (f p)) (S ×ˢ Set.univ) :=
  matrix_cont.mpr fun j i =>
    continuousOn_mollC (f := fun p z => f p z j i) (matrix_cont.mp hf j i) _ _ _

theorem moll_deriv [Fintype I] {T : Set ℝ} {f g : ℝ → MSym n I J} {t : ℝ}
    (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ z, HasDerivWithinAt (fun w => f w z) (g u z) T u)
    (ht : t ∈ T) (ρ δ N z) :
    HasDerivWithinAt (fun w => moll ρ δ N (f w) z) (moll ρ δ N (g t) z) T t :=
  matrix_dt.mpr fun j i =>
    mollC_deriv (f := fun u z => f u z j i) (g := fun u z => g u z j i) hc
      (matrix_cont.mp hf j i) (matrix_cont.mp hg j i)
      (fun _ hu _ => matrix_dt.mp (hd _ hu _) j i) ht ..

/-! ## Exact quantization identities -/

section

theorem qtCenter_zero (k l : Λ n) : qtCenter 0 k l = freq l := by simp [qtCenter]

theorem qtCenter_one (k l : Λ n) : qtCenter 1 k l = freq k := by
  rw [qtCenter, one_smul, freq_sub, add_sub_cancel]

theorem qtCenter_diag (t) (k : Λ n) : qtCenter t k k = freq k := by
  simp [qtCenter, freq_zero]

theorem qtCenter_symm (t) (k l : Λ n) :
    qtCenter (1-t) l k = qtCenter t k l := by
  simp only [qtCenter, freq_sub, sub_smul, one_smul, smul_sub]
  abel

theorem qtCenter_neg (t) (k l : Λ n) :
    qtCenter t (-k) (-l) = -qtCenter t k l := by
  simp only [qtCenter, freq_sub, freq_neg, smul_sub, smul_neg]
  abel

theorem xhat_entry (f : MSym n I J) (k ξ j i) :
    xhat f k ξ j i = analyze (fun x => f (x, ξ) j i) k := rfl

theorem xhat_conjTranspose (f : MSym n I J) (k ξ) :
    xhat (fun z => (f z)ᴴ) k ξ = (xhat f (-k) ξ)ᴴ :=
  manalyze_conjTranspose (fun x => f (x,_)) _

theorem qtKernel_apply (t) (f : MSym n I J) (k l) :
    qtKernel t f k l = xhat f (k-l) (qtCenter t k l) := rfl

theorem qtC_eq (t) (f : PS n → ℂ) :
    qtC t f = scalarK (fun k l => analyze (fun x => f (x, qtCenter t k l)) (k-l)) := by
  rw [qtC]
  rfl

theorem produces_qtC (t) (f : PS n → ℂ) :
    Produces (qtC t f) (fun k l => analyze (fun x => f (x, qtCenter t k l)) (k-l)) := by
  rw [qtC_eq]; exact produces_scalarK _

theorem mat_qtC (t) (f : PS n → ℂ) (k l) :
    mat (qtC t f) k l = analyze (fun x => f (x, qtCenter t k l)) (k-l) := by
  rw [qtC_eq, mat_scalarK]

variable [Fintype I]

theorem qt_eq (t) (f : MSym n I J) : qt t f = matK (qtKernel t f) := by rw [qt]; rfl

theorem produces_qt (t) (f : MSym n I J) :
    Produces (qt t f) (fun p q => qtKernel t f p.1 q.1 p.2 q.2) := by
  rw [qt_eq]; exact produces_matK _

theorem mat_qt (t) (f : MSym n I J) (k j l i) :
    mat (qt t f) (k,j) (l,i) = xhat f (k-l) (qtCenter t k l) j i := by
  rw [qt_eq, mat_matK, qtKernel_apply]

theorem mat_adjoint_qt [Fintype J] (t) (f : MSym n I J) :
    mat (adj (qt t f)) = mat (qt (1-t) (fun z => (f z)ᴴ)) := by
  funext ⟨k,i⟩ ⟨l,j⟩
  rw [mat_adj, mat_qt, mat_qt, xhat_conjTranspose, neg_sub, qtCenter_symm]
  rfl

theorem mat_adjoint_weyl [Fintype J] (f : MSym n I J) :
    mat (adj (weyl f)) = mat (weyl (fun z => (f z)ᴴ)) := by
  unfold weyl
  rw [mat_adjoint_qt, show (1:ℝ) - 1/2 = 1/2 by norm_num]

theorem entry_qt (t) (f : MSym n I J) (j i) :
    entry (qt t f) j i = qtC t (fun z => f z j i) := by
  rw [qt_eq, entry_matK, qtC_eq]
  rfl

theorem vflipConj_qt (t) (f : MSym n I J) (u) :
    vflipConj (qt t f u) =
      qt t (fun z => (f (z.1, -z.2)).map conj) (vflipConj u) := by
  rw [qt_eq, vflipConj_matK, qt_eq]
  congr 2
  funext k l
  rw [qtKernel_apply, qtKernel_apply, qtCenter_neg, show -k - -l = -(k-l) by abel]
  exact (manalyze_conj (fun x => f (x,_)) _).symm

theorem qt_position (t) (f : V n → Matrix J I ℂ) :
    qt t (fun z => f z.1) = vmulOp f := by
  rw [qt_eq, vmulOp_eq]; rfl

end

theorem moll_reflect_conj (ρ δ N) (f : MSym n I J) (z) :
    moll ρ δ N (fun z => (f (z.1, -z.2)).map conj) z =
      (moll ρ δ N f (z.1, -z.2)).map conj := by
  ext j i
  exact (mollC_conj _ _ _ (refl (fun u => f u j i)) z).trans
    (congrArg _ (mollC_refl ..))

theorem bentry_qt {A B : Type} [Fintype I] [Fintype A]
    (t) (f : MSym n (I × A) (J × B)) (j i) :
    bentry (qt t f) j i = qt t (fun z => (f z).submatrix (Prod.mk j) (Prod.mk i)) := by
  rw [qt_eq, bentry_matK, qt_eq]; rfl

section
variable {K : Type} [Fintype I] [Fintype J]

theorem mmulOp_comp_qt (A : Matrix K J ℂ) (t) (f : MSym n I J) :
    mmulOp (fun _ => A) ∘ₗ qt t f = qt t (fun z => A * f z) := by
  rw [qt_eq, mmulOp_comp_matK, qt_eq]
  exact congrArg _ (funext fun _ => funext fun _ =>
    (manalyze_mul_left _ (fun x => f (x,_)) _).symm)

theorem qt_comp_mmulOp (t) (f : MSym n J K) (A : Matrix J I ℂ) :
    qt t f ∘ₗ mmulOp (fun _ => A) = qt t (fun z => f z * A) := by
  rw [qt_eq, matK_comp_mmulOp, qt_eq]
  exact congrArg _ (funext fun _ => funext fun _ =>
    (manalyze_mul_right (fun x => f (x,_)) _ _).symm)

/-- Frequency multiplier after a right quantization. -/
theorem mmulOp_comp_qt_one (A : V n → Matrix K J ℂ) (f : MSym n I J) :
    mmulOp (fun k => A (freq k)) ∘ₗ qt 1 f = qt 1 (fun z => A z.2 * f z) := by
  rw [qt_eq, mmulOp_comp_matK, qt_eq]
  refine congrArg _ (funext fun k => funext fun l => ?_)
  rw [qtKernel_apply, qtKernel_apply, qtCenter_one]
  exact (manalyze_mul_left _ (fun x => f (x,_)) _).symm

theorem qt_zero_comp_mmulOp (f : MSym n J K) (A : V n → Matrix J I ℂ) :
    qt 0 f ∘ₗ mmulOp (fun l => A (freq l)) = qt 0 (fun z => f z * A z.2) := by
  rw [qt_eq, matK_comp_mmulOp, qt_eq]
  refine congrArg _ (funext fun k => funext fun l => ?_)
  rw [qtKernel_apply, qtKernel_apply, qtCenter_zero]
  exact (manalyze_mul_right (fun x => f (x,_)) _ _).symm

end

/-! ## Parameter derivatives of coefficients -/

variable {P : Type*} [TopologicalSpace P] {S : Set P} {T : Set ℝ} {t : ℝ}

private theorem analyze_param {f : P → V n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.Icc 0 1)) {p : P} (hp : p ∈ S) (k) :
    analyze (f p) k = ∫ x in Set.Icc 0 1, osc (-k) x * f p x :=
  analyze_eq ((hf.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hp,h⟩)).integrableOn_compact isCompact_Icc) _

private theorem osc_param {f : P → V n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.Icc 0 1)) (k) :
    ContinuousOn (Function.uncurry fun p x => osc k x * f p x) (S ×ˢ Set.Icc 0 1) :=
  ((continuous_osc k).comp continuous_snd).continuousOn.mul hf

theorem analyze_param_cont_cube {f : P → V n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.Icc 0 1)) (k) :
    ContinuousOn (fun p => analyze (f p) k) S :=
  (continuousOn_setIntegral_joint (μ := volume) isCompact_Icc (osc_param hf (-k))).congr
    (fun _ hp => analyze_param hf hp _)

theorem analyze_param_deriv_cube {f g : ℝ → V n → ℂ} (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.Icc 0 1))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.Icc 0 1))
    (hd : ∀ u ∈ T, ∀ x ∈ Set.Icc 0 1, HasDerivWithinAt (fun w => f w x) (g u x) T u)
    (ht : t ∈ T) (k) :
    HasDerivWithinAt (fun w => analyze (f w) k) (analyze (g t) k) T t := by
  rw [analyze_param hg ht]
  exact (hasDerivWithinAt_setIntegral_joint isCompact_Icc hc (osc_param hf (-k))
    (osc_param hg (-k)) (fun _ hu x hx => (hd _ hu x hx).const_mul _) ht).congr_of_mem
    (fun _ hp => analyze_param hf hp _) ht

theorem analyze_param_cont {f : P → V n → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (k) :
    ContinuousOn (fun p => analyze (f p) k) S :=
  analyze_param_cont_cube (hf.mono (fun _ h => ⟨h.1,trivial⟩)) _

theorem analyze_param_deriv {f g : ℝ → V n → ℂ} (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ x, HasDerivWithinAt (fun w => f w x) (g u x) T u)
    (ht : t ∈ T) (k) :
    HasDerivWithinAt (fun w => analyze (f w) k) (analyze (g t) k) T t :=
  analyze_param_deriv_cube hc (hf.mono (fun _ h => ⟨h.1,trivial⟩))
    (hg.mono (fun _ h => ⟨h.1,trivial⟩)) (fun _ hu _ _ => hd _ hu _) ht _

theorem vanalyze_param_cont {f : P → V n → I → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (a) :
    ContinuousOn (fun p => vanalyze (f p) a) S :=
  analyze_param_cont (f := fun p x => f p x a.2) (continuousOn_pi.mp hf _) _

theorem vanalyze_param_deriv {f g : ℝ → V n → I → ℂ} (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ x, HasDerivWithinAt (fun w => f w x) (g u x) T u)
    (ht : t ∈ T) (a) :
    HasDerivWithinAt (fun w => vanalyze (f w) a) (vanalyze (g t) a) T t :=
  analyze_param_deriv hc (continuousOn_pi.mp hf _) (continuousOn_pi.mp hg _)
    (fun _ hu x => hasDerivWithinAt_pi.mp (hd _ hu x) _) ht _

theorem manalyze_param_cont {f : P → V n → Matrix J I ℂ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (k) :
    ContinuousOn (fun p => manalyze (f p) k) S :=
  matrix_cont.mpr fun j i =>
    analyze_param_cont (f := fun p x => f p x j i) (matrix_cont.mp hf j i) _

theorem manalyze_param_deriv [Fintype I] {f g : ℝ → V n → Matrix J I ℂ} (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ x, HasDerivWithinAt (fun w => f w x) (g u x) T u)
    (ht : t ∈ T) (k) :
    HasDerivWithinAt (fun w => manalyze (f w) k) (manalyze (g t) k) T t :=
  matrix_dt.mpr fun j i =>
    analyze_param_deriv hc (matrix_cont.mp hf j i) (matrix_cont.mp hg j i)
      (fun _ hu x => matrix_dt.mp (hd _ hu x) j i) ht _

private theorem fixed_freq {f : P → MSym n I J}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (ξ) :
    ContinuousOn (Function.uncurry fun p x => f p (x, ξ)) (S ×ˢ Set.univ) :=
  hf.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
    (fun _ h => ⟨h.1,trivial⟩)

theorem xhat_param_cont {f : P → MSym n I J}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (k ξ) :
    ContinuousOn (fun p => xhat (f p) k ξ) S :=
  manalyze_param_cont (fixed_freq hf ξ) _

variable [Fintype I]

theorem qt_param_cont {f : P → MSym n I J}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Set.univ)) (r a b) :
    ContinuousOn (fun p => mat (qt r (f p)) a b) S := by
  cases a; cases b
  simp only [mat_qt]
  exact matrix_cont.mp (xhat_param_cont hf _ _) _ _

section

variable {f g : ℝ → MSym n I J} (hc : IsPreconnected T)
    (hf : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (T ×ˢ Set.univ))
    (hd : ∀ u ∈ T, ∀ z, HasDerivWithinAt (fun w => f w z) (g u z) T u)
    (ht : t ∈ T)
include hc hf hg hd ht

theorem xhat_param_deriv (k ξ) :
    HasDerivWithinAt (fun w => xhat (f w) k ξ) (xhat (g t) k ξ) T t :=
  manalyze_param_deriv hc (fixed_freq hf ξ) (fixed_freq hg ξ) (fun _ hu _ => hd _ hu _) ht _

theorem qt_param_deriv (r a b) :
    HasDerivWithinAt (fun w => mat (qt r (f w)) a b) (mat (qt r (g t)) a b) T t := by
  cases a; cases b
  simp only [mat_qt]
  exact matrix_dt.mp (xhat_param_deriv hc hf hg hd ht ..) _ _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
