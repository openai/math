module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Average


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

open TimeType (haarProb)
open Common

private lemma resolved_aux {f : Prof p} {F : Level} (h : resolved F f) :
    resolved F (fun σ => ∫ u in Ioi (-1 : ℝ), (avg u f σ - f σ)) :=
  fun _ _ e => integral_congr_ae (ae_of_all _ fun u =>
    congrArg₂ (· - ·) (h.avg u _ _ e) (h _ _ e))

/-- Potential, renormalized to be linear even on overlapping support.
When the target profile vanishes at σ the subtraction drops out. -/
def peek : Prof p →ₗ[ℝ] Prof p where
  toFun f := ⟨fun σ => ∫ u in Ioi (-1 : ℝ), (avg u f σ - f σ), by
    obtain ⟨_,h⟩ := (eventually_resolved f).exists
    exact (resolved_aux h).isLocallyConstant⟩
  map_add' f g := by
    ext σ
    refine Eq.trans ?_ (integral_add (integrable_avg_sub f σ _) (integrable_avg_sub g σ _))
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [map_add]
    exact add_sub_add_comm ..
  map_smul' a f := by
    ext σ
    refine Eq.trans ?_ (integral_const_mul a (fun u => avg u f σ - f σ))
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [map_smul, mul_sub]
    rfl

lemma peek_eq (f : Prof p) (σ : inert p) :
    peek f σ = ∫ u in Ioi (-1 : ℝ), (avg u f σ - f σ) := rfl

lemma resolved.peek {f : Prof p} {F : Level} (h : resolved F f) :
    resolved F (peek f) := resolved_aux h

lemma peek_reverseProf (f : Prof p) :
    peek (reverseProf f) = reverseProf (peek f) := by
  ext σ
  simp only [reverseProf_apply, peek_eq, avg_reverseProf]

/-- Full displacement calculation at a finite resolution of the profile. -/
lemma peek_calc {G : Type*} [Group G] [Fintype G]
    (φ : inert p →* G) (U : ℝ → Subgroup G) (hU : Herbrand.IsUpper U)
    (hφ : ∀ u, (inert.upper p u).map φ = U u)
    (f : Prof p) (F : G → ℝ) (hf : ∀ σ, f σ = F (φ σ)) (σ : inert p) :
    peek f σ = ∑ g : G, Herbrand.mass U g * (F (φ σ * g) - f σ) := by
  simp_rw [peek_eq, avg_calc_sub φ _ _ (hφ _) f F hf]
  exact hU.integral_expect _ (by simp [hf])

lemma wd_le_peek {f : Prof p} (h : 0 ≤ f) {σ : inert p} (hσ : f σ = 0) :
    wd f ≤ peek f σ := by
  calc
    _ = ∫ _ in Ioc (-1 : ℝ) 0, wd f := by simp
    _ = ∫ u in Ioc (-1 : ℝ) 0, (avg u f σ - f σ) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [avg_nonpos hu.2, hσ, sub_zero]
    _ ≤ _ := setIntegral_mono_set (integrable_avg_sub f σ _)
      (ae_of_all _ fun u => sub_nonneg.mpr (hσ.le.trans (avg_nonneg u h σ)))
      (ae_of_all _ fun _ hu => hu.1)

lemma peek_nonneg {f : Prof p} (h : 0 ≤ f) {σ : inert p} (hσ : f σ = 0) :
    0 ≤ peek f σ :=
  (wd_nonneg h).trans (wd_le_peek h hσ)

/-- Bilinear contact. On disjoint effective profiles this will measure
a double colength. -/
def tip : Prof p →ₗ[ℝ] Prof p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => wd (f * peek g))
    (fun _ _ _ => by rw [add_mul, map_add])
    (fun _ _ _ => by rw [smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add])
    (fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul])

lemma tip_eq_wd (f g : Prof p) : tip f g = wd (f * peek g) := rfl

lemma tip_apply (f g : Prof p) : tip f g = ∫ σ, f σ * peek g σ ∂haarProb _ := rfl

lemma tip_eq (f g : Prof p) :
    tip f g = ∫ u in Ioi (-1 : ℝ), wd (f * (avg u g - g)) := by
  obtain ⟨L,hf,hg⟩ := ((eventually_resolved f).and (eventually_resolved g)).exists
  exact wd_integral_of_resolved _ (fun u => f * (avg u g - g))
    (fun σ => (integrable_avg_sub g σ _).integrable.const_mul _)
    L (fun u _ _ e => congrArg₂ (· * ·) (hf _ _ e)
      (congrArg₂ (· - ·) (hg.avg u _ _ e) (hg _ _ e)))
    (f * peek g) (fun σ => (integral_const_mul _ (fun u => avg u g σ - g σ)).symm)

lemma tip_comm (f g : Prof p) : tip f g = tip g f := by
  rw [tip_eq, tip_eq]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  beta_reduce
  rw [mul_comm, sub_mul, mul_sub, map_sub, map_sub, wd_avg_mul]

@[simp] lemma tip_reverseProf (f g : Prof p) :
    tip (reverseProf f) (reverseProf g) = tip f g := by
  rw [tip_eq_wd, peek_reverseProf, wd_reverseProf_mul, reverseProf_reverseProf, tip_eq_wd]

lemma wd_mul_le_tip {f g : Prof p} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ σ, f σ = 0 ∨ g σ = 0) :
    wd f * wd g ≤ tip f g := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  refine wd_mono (fun σ => ?_)
  change wd g * f σ ≤ f σ * peek g σ
  rcases h σ with e|e
  · simp [e]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (wd_le_peek hg e) (hf σ)

/-- Separation control: supports do not meet, and off-support price on
the other's support stays within a prescribed multiple of own width. -/
structure Purse (f g : Prof p) (M : ℝ) : Prop where
  apart (σ) : f σ = 0 ∨ g σ = 0
  left {σ} : g σ ≠ 0 → peek f σ ≤ M * wd f
  right {σ} : f σ ≠ 0 → peek g σ ≤ M * wd g

namespace Purse

variable {f g k : Prof p} {M : ℝ}

lemma symm (h : Purse f g M) : Purse g f M where
  apart σ := (h.apart σ).symm
  left := h.right
  right := h.left

lemma reverseProf (h : Purse f g M) :
    Purse (reverseProf f) (reverseProf g) M where
  apart σ := h.apart σ⁻¹
  left := by
    rw [peek_reverseProf, wd_reverseProf]
    exact h.left
  right := by
    rw [peek_reverseProf, wd_reverseProf]
    exact h.right

lemma mono (h : Purse f g M) (hf : 0 ≤ f) (hg : 0 ≤ g) {M' : ℝ} (hM : M ≤ M') :
    Purse f g M' where
  apart := h.apart
  left nz := (h.left nz).trans (mul_le_mul_of_nonneg_right hM (wd_nonneg hf))
  right nz := (h.right nz).trans (mul_le_mul_of_nonneg_right hM (wd_nonneg hg))

lemma tip_le (h : Purse f g M) (hf : 0 ≤ f) :
    tip f g ≤ M * wd g * wd f := by
  rw [← smul_eq_mul (a := M * wd g), ← map_smul]
  refine wd_mono (fun σ => ?_)
  change f σ * peek g σ ≤ M * wd g * f σ
  by_cases e : f σ = 0
  · simp [e]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.right e) (hf σ)

lemma tip_nonneg (h : Purse f g M) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ tip f g :=
  (mul_nonneg (wd_nonneg hf) (wd_nonneg hg)).trans (wd_mul_le_tip hf hg h.apart)

lemma zero_left : Purse 0 g M where
  apart _ := .inl rfl
  left _ := by simp
  right n := (n rfl).elim

lemma zero_right : Purse f 0 M := zero_left.symm

lemma add_left (h : Purse f g M) (h' : Purse k g M) : Purse (f+k) g M where
  apart σ := by
    by_cases e : g σ = 0
    · exact .inr e
    · exact .inl (by simp [(h.apart σ).resolve_right e, (h'.apart σ).resolve_right e])
  left nz := by
    rw [map_add, map_add, mul_add]
    exact add_le_add (h.left nz) (h'.left nz)
  right {σ} nz := by
    by_cases e : f σ = 0
    · exact h'.right (by simpa [e] using nz)
    · exact h.right e

lemma add_right (h : Purse f g M) (h' : Purse f k M) : Purse f (g+k) M :=
  (h.symm.add_left h'.symm).symm

lemma smul_left (h : Purse f g M) {a : ℝ} (ha : 0 ≤ a) : Purse (a • f) g M where
  apart σ := (h.apart σ).imp_left (fun e => by simp [e])
  left nz := by
    rw [map_smul, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.left nz) ha
  right nz := h.right (fun e => nz (by simp [e]))

lemma smul_right (h : Purse f g M) {a : ℝ} (ha : 0 ≤ a) : Purse f (a • g) M :=
  (h.symm.smul_left ha).symm

lemma sum_left {ι : Type*} {s : Finset ι} {f : ι → Prof p}
    (h : ∀ i ∈ s, Purse (f i) g M) :
    Purse (∑ i ∈ s, f i) g M :=
  Finset.sum_induction f (fun a => Purse a g M) (fun _ _ => add_left) zero_left h

lemma sum_right {ι : Type*} {s : Finset ι} {g : ι → Prof p}
    (h : ∀ i ∈ s, Purse f (g i) M) :
    Purse f (∑ i ∈ s, g i) M :=
  (sum_left (fun i hi => (h i hi).symm)).symm

end Purse

lemma exists_Purse {f g : Prof p} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ σ, f σ = 0 ∨ g σ = 0) : ∃ M, 1 ≤ M ∧ Purse f g M := by
  have b {f : Prof p} (hf : 0 ≤ f) :
      ∀ᶠ M : ℝ in atTop, ∀ σ, peek f σ ≤ M * wd f := by
    rcases hf.eq_or_lt with e|hf
    · simp [← e]
    · obtain ⟨B,hB⟩ := (isCompact_range (peek f).continuous).bddAbove
      filter_upwards [eventually_ge_atTop (B / wd f)] with M hM
      exact fun σ => (hB (mem_range_self σ)).trans ((div_le_iff₀ (wd_pos hf)).mp hM)
  obtain ⟨M,hM,hf,hg⟩ := ((eventually_ge_atTop 1).and ((b hf).and (b hg))).exists
  exact ⟨M,hM,h,fun _ => hf _,fun _ => hg _⟩

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
