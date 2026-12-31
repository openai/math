module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling and the gradient integral in four dimensions

In applications we test for closeness of fields in the cylinder by the
fourth power gradient integral (in addition to uniform closeness).
To test on an arbitrary compact set one can use a finite number of
shifts and test on an annulus with radii ratio greater than two.

We use classical derivatives so the relevant integrands are continuous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def intGrad (K : Set (V 4)) (f : V 4 → E) : ℝ :=
  ∫ x in K, ‖fderiv ℝ f x‖ ^ 4

variable {K L : Set (V 4)} {f g : V 4 → E}

private theorem integrableOn_fderiv (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 4) K := by
  apply ContinuousOn.integrableOn_compact hK
  intro x hx
  exact (((hf x hx).continuousAt_fderiv one_ne_zero).norm.pow _).continuousWithinAt

theorem intGrad_mono (hL : IsCompact L)
    (hf : ∀ x ∈ L, ContDiffAt ℝ 1 f x) (h : K ⊆ L) :
    intGrad K f ≤ intGrad L f :=
  setIntegral_mono_set (integrableOn_fderiv hL hf)
    (.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (.of_forall h)

theorem intGrad_sub (hK : MeasurableSet K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) :
    intGrad K (f - g) = ∫ x in K, ‖fderiv ℝ f x - fderiv ℝ g x‖ ^ 4 := by
  apply setIntegral_congr_fun hK
  intro x hx
  dsimp only
  rw [fderiv_sub ((hf x hx).differentiableAt one_ne_zero)
    ((hg x hx).differentiableAt one_ne_zero)]

theorem intGrad_le (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {r : ℝ} (h : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ r) :
    intGrad K f ≤ volume.real K * r ^ 4 := calc
  _ ≤ ∫ _x in K, r ^ 4 :=
    setIntegral_mono_on (integrableOn_fderiv hK hf)
      (continuousOn_const.integrableOn_compact hK) hK.measurableSet
      (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h x hx) _)
  _ = _ := by rw [setIntegral_const, smul_eq_mul]

theorem intGrad_dilate (K : Set (V 4)) (f : V 4 → E) {a : ℝ} (ha : 0 < a) :
    intGrad K (fun x => f (a • x)) = intGrad ((a • ·) '' K) f := by
  have d : Module.finrank ℝ (V 4) = 4 := by simp [V]
  unfold intGrad
  simp only [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  rw [integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖fderiv ℝ f x‖ ^ 4) K ha,
    d, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]
  rfl

theorem intGrad_dy (K : Set (V 4)) (f : V 4 → E) (j : ℤ) :
    intGrad K (f ∘ dy j) = intGrad (dy j '' K) f :=
  intGrad_dilate _ _ (by positivity)

theorem intGrad_cover {ι : Type*} {s : Finset ι} {C : ι → Set (V 4)}
    (hK : IsCompact K) (hC : ∀ i ∈ s, IsCompact (C i))
    (hf : ∀ i ∈ s, ∀ x ∈ C i, ContDiffAt ℝ 1 f x)
    (h : K ⊆ ⋃ i ∈ s, C i) :
    intGrad K f ≤ ∑ i ∈ s, intGrad (C i) f := by
  let g (x : V 4) := ‖fderiv ℝ f x‖ ^ 4
  have cd (x : V 4) (hx : x ∈ K) : ContDiffAt ℝ 1 f x := by
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (h hx)
    exact hf i hi x hm
  have a (i) (hi : i ∈ s) : Integrable ((C i).indicator g) :=
    (integrableOn_fderiv (hC i hi) (hf i hi)).integrable_indicator (hC i hi).measurableSet
  calc
    _ = ∫ x, K.indicator g x := (integral_indicator hK.measurableSet).symm
    _ ≤ ∫ x, ∑ i ∈ s, (C i).indicator g x := by
      refine integral_mono
        ((integrableOn_fderiv hK cd).integrable_indicator hK.measurableSet)
        (integrable_finsetSum _ a) ?_
      intro x
      have n (i) : 0 ≤ (C i).indicator g x :=
        indicator_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _) _
      change K.indicator g x ≤ _
      by_cases hx : x ∈ K
      · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (h hx)
        rw [indicator_of_mem hx g, ← indicator_of_mem hm g]
        exact Finset.single_le_sum (f := fun j => (C j).indicator g x) (fun j _ => n j) hi
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun i _ => n i
    _ = _ := by
      rw [integral_finsetSum _ a]
      exact Finset.sum_congr rfl fun i hi => integral_indicator (hC i hi).measurableSet

variable {a b : ℝ}

theorem exists_shifts_cover {n : ℕ} {K : Set (V n)}
    (hK : IsCompact K) (hne : (0 : V n) ∉ K)
    (ha : 0 < a) (hb : a * 2 < b) :
    ∃ s : Finset ℤ, K ⊆ ⋃ j ∈ s, dy j '' {x | rad x ∈ Icc a b} := by
  let U (j : ℤ) := {x : V n | rad (dy (-j) x) ∈ Ioo a b}
  have op (j) : IsOpen (U j) :=
    isOpen_Ioo.preimage
      (continuous_rad.comp (contDiff_dy (-j) (m := 0)).continuous)
  have cov : K ⊆ ⋃ j, U j := by
    intro x hx
    have hp : 0 < rad x := rad_pos_iff.mpr fun e => hne (e ▸ hx)
    obtain ⟨j, lo, hi⟩ := exists_mem_Ioc_zpow (div_pos hp ha) (by norm_num : (1 : ℝ) < 2)
    rw [lt_div_iff₀ ha] at lo
    rw [div_le_iff₀ ha, zpow_add_one₀ (by norm_num), mul_assoc, mul_comm 2 a] at hi
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change rad (dy (-j) x) ∈ Ioo a b
    rw [rad_dy, zpow_neg]
    exact ⟨(lt_inv_mul_iff₀ (by positivity)).mpr lo,
      lt_of_le_of_lt ((inv_mul_le_iff₀ (by positivity)).mpr hi) hb⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U op cov
  exact ⟨s, hs.trans (iUnion₂_mono fun j _ x hx =>
    ⟨_, ⟨hx.1.le, hx.2.le⟩, dy_dy_neg j x⟩)⟩

theorem exists_shifts_intGrad (hK : IsCompact K) (hne : (0 : V 4) ∉ K)
    (ha : 0 < a) (hb : a * 2 < b) :
    ∃ s : Finset ℤ, ∀ f : V 4 → E,
      (∀ x, x ≠ 0 → ContDiffAt ℝ 1 f x) →
      intGrad K f ≤ ∑ j ∈ s, intGrad {x | rad x ∈ Icc a b} (f ∘ dy j) := by
  have cp : IsCompact {x : V 4 | rad x ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ hx =>
      hx.2
  obtain ⟨s, hs⟩ := exists_shifts_cover hK hne ha hb
  refine ⟨s, fun f hf => ?_⟩
  simp only [intGrad_dy]
  refine intGrad_cover hK (fun j _ => cp.image (contDiff_dy j (m := 0)).continuous) ?_ hs
  rintro j _ _ ⟨x, hx, rfl⟩
  exact hf _ ((dy_eq_zero j).not.mpr (rad_pos_iff.mp (ha.trans_le hx.1)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
