module

public import OAI.NumberTheory.BirchSwinnertonDyer.BV
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Operations on BV tests; mass identities

Includes quantitative `VariationBound` lemmas for multiplying an integrable
function by a real exponential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory

variable {E F J : Type*}

/-! ## Multiplication by exponentials -/

namespace VariationBound

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplying by an exponential bounded on the support. -/
lemma exp_smul {f : ℝ → E} {a K C : ℝ}
    (hf : VariationBound f univ C) (hi : Integrable f)
    (hK : 0 ≤ K) (hs : ∀ x, f x ≠ 0 → Real.exp (a * x) ≤ K) :
    VariationBound (fun x ↦ Real.exp (a * x) • f x) univ (2 * K * C) := by
  let g := fun x ↦ min (Real.exp (a * x)) K
  have h0 (x) : 0 ≤ g x := le_min (Real.exp_pos _).le hK
  have hg : VariationBound g univ K := by
    rw [← sub_zero K]
    rcases le_total 0 a with ha | ha
    · refine MonotoneOn.variationBound ?_ hK (fun x _ ↦ h0 x) (fun _ _ ↦ min_le_right ..)
      intro x _ y _ hxy
      unfold g
      gcongr
    · refine AntitoneOn.variationBound ?_ hK (fun x _ ↦ h0 x) (fun _ _ ↦ min_le_right ..)
      intro x _ y _ hxy
      exact min_le_min (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy ha)) le_rfl
  have hbd (x) (_ : x ∈ @univ ℝ) : ‖g x‖ ≤ K := by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact min_le_right ..
  rw [show 2 * K * C = C * K + K * C by ring]
  refine (hg.smul hf hK hf.nonneg hbd (fun _ _ ↦ hf.norm_le_of_integrable hi _)).congr ?_
  intro x _
  by_cases hx : f x = 0
  · simp [hx]
  · simp only [g, min_eq_left (hs x hx)]

end

lemma exp_mul {f : ℝ → ℝ} {a K C : ℝ}
    (hf : VariationBound f univ C) (hi : Integrable f)
    (hK : 0 ≤ K) (hs : ∀ x, f x ≠ 0 → Real.exp (a * x) ≤ K) :
    VariationBound (fun x ↦ Real.exp (a * x) * f x) univ (2 * K * C) :=
  hf.exp_smul hi hK hs

end VariationBound

lemma BoundedVariationOn.exp_mul {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hc : HasCompactSupport f) (a : ℝ) :
    BoundedVariationOn (fun x ↦ Real.exp (a * x) * f x) univ :=
  hf.contDiff_mul hc (by fun_prop) le_rfl

lemma BoundedVariationOn.cexp_mul {f : ℝ → ℂ} (hf : BoundedVariationOn f univ)
    (hc : HasCompactSupport f) (z : ℂ) :
    BoundedVariationOn (fun x : ℝ ↦ Complex.exp (z * x) * f x) univ :=
  hf.contDiff_mul hc ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp) le_rfl

/-! ## BVTest -/

namespace BSD.P1

namespace BVTest

section

variable [NormedAddCommGroup E] {f h : J → ℝ → E}

lemma zero : BVTest (0 : J → ℝ → E) :=
  ⟨fun _ ↦ HasCompactSupport.zero, fun _ ↦ BoundedVariationOn.const 0 _⟩

lemma add (hf : BVTest f) (hh : BVTest h) : BVTest (f + h) :=
  ⟨fun j ↦ (hf.compact j).add (hh.compact j), fun j ↦ (hf.bv j).add (hh.bv j)⟩

lemma neg (hf : BVTest f) : BVTest (-f) :=
  ⟨fun j ↦ (hf.compact j).neg, fun j ↦ (hf.bv j).neg⟩

lemma sub (hf : BVTest f) (hh : BVTest h) : BVTest (f - h) :=
  ⟨fun j ↦ (hf.compact j).sub (hh.compact j), fun j ↦ (hf.bv j).sub (hh.bv j)⟩

lemma smul [NormedAddCommGroup F] [SMulZeroClass F E] [IsBoundedSMul F E]
    (hf : BVTest f) (c : F) : BVTest (c • f) :=
  ⟨fun j ↦ (hf.compact j).smul_left (f := fun _ ↦ c), fun j ↦ (hf.bv j).const_smul c⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → J → ℝ → E}
    (hf : ∀ i ∈ s, BVTest (f i)) : BVTest (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

lemma reindex {J' : Type*} (hf : BVTest f) (φ : J' → J) : BVTest (fun j ↦ f (φ j)) :=
  ⟨fun _ ↦ hf.compact _, fun _ ↦ hf.bv _⟩

lemma comp_add (hf : BVTest f) (a : ℝ) : BVTest (fun j x ↦ f j (x + a)) :=
  ⟨fun j ↦ (hf.compact j).comp_homeomorph (.addRight a),
    fun j ↦ (hf.bv j).comp_mono (fun _ _ h ↦ by gcongr)⟩

lemma comp_neg (hf : BVTest f) : BVTest (fun j x ↦ f j (-x)) :=
  ⟨fun j ↦ (hf.compact j).comp_homeomorph (.neg ℝ),
    fun j ↦ (hf.bv j).comp_anti (fun _ _ h ↦ neg_le_neg h)⟩

lemma integrable (hf : BVTest f) (j : J) : Integrable (f j) :=
  (hf.bv j).integrable (hf.compact j)

lemma measurable [MeasurableSpace E] [BorelSpace E] (hf : BVTest f) (j : J) :
    Measurable (f j) :=
  (hf.bv j).measurable

lemma norm (hf : BVTest f) : BVTest (fun j x ↦ ‖f j x‖) :=
  ⟨fun j ↦ (hf.compact j).comp_left (g := fun x ↦ ‖x‖) (by simp), fun j ↦ (hf.bv j).norm⟩

lemma exists_variationBound [Finite J] (hf : BVTest f) :
    ∃ C, 0 ≤ C ∧ ∀ j, VariationBound (f j) univ C := by
  choose c hc using fun j ↦ (hf.bv j).exists_variationBound
  obtain ⟨a, ha⟩ := (finite_range c).bddAbove
  exact ⟨max a 0, le_max_right .., fun j ↦
    (hc j).mono (le_trans (ha (mem_range_self j)) (le_max_left ..))⟩

lemma exists_bound [Finite J] (hf : BVTest f) :
    ∃ C, 0 ≤ C ∧ ∀ j x, ‖f j x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hf.exists_variationBound
  exact ⟨C, hC, fun j ↦ (h j).norm_le_of_compact (hf.compact j)⟩

lemma exists_support [Finite J] (hf : BVTest f) :
    ∃ R, 0 ≤ R ∧ ∀ j x, f j x ≠ 0 → |x| ≤ R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isCompact_iUnion hf.compact).isBounded
  exact ⟨max r 0, le_max_right .., fun j x h ↦ le_trans
    (by simpa using hr (mem_iUnion.mpr ⟨j, subset_tsupport _ h⟩))
    (le_max_left _ _)⟩

end

lemma mul [NormedRing E] {f h : J → ℝ → E} (hf : BVTest f) (hh : BVTest h) :
    BVTest (f * h) :=
  ⟨fun j ↦ (hf.compact j).mul_right, fun j ↦ (hf.bv j).mul (hh.bv j)⟩

lemma integrable_norm_sq [NormedAddCommGroup E] {f : J → ℝ → E} (hf : BVTest f) (j : J) :
    Integrable (fun x ↦ ‖f j x‖ ^ 2) := by
  simp only [sq]
  exact (hf.norm.mul hf.norm).integrable j

lemma ofReal {f : J → ℝ → ℝ} (hf : BVTest f) :
    BVTest (fun j x ↦ (f j x : ℂ)) :=
  ⟨fun j ↦ (hf.compact j).comp_left Complex.ofReal_zero, fun j ↦ (hf.bv j).ofReal⟩

lemma exp_mul {f : J → ℝ → ℝ} (hf : BVTest f) (a : ℝ) :
    BVTest (fun j x ↦ Real.exp (a * x) * f j x) :=
  ⟨fun j ↦ (hf.compact j).mul_left (f := fun x ↦ Real.exp (a * x)),
    fun j ↦ (hf.bv j).exp_mul (hf.compact j) a⟩

lemma cexp_mul {f : J → ℝ → ℂ} (hf : BVTest f) (z : ℂ) :
    BVTest (fun j (x : ℝ) ↦ Complex.exp (z * x) * f j x) :=
  ⟨fun j ↦ (hf.compact j).mul_left (f := fun x : ℝ ↦ Complex.exp (z * x)),
    fun j ↦ (hf.bv j).cexp_mul (hf.compact j) z⟩

end BVTest

/-! ## Mass -/

variable [Finite J] {f h : J → ℝ → ℝ}

@[simp]
lemma mass_zero (a : ℝ) : mass (0 : J → ℝ → ℝ) a = 0 := by
  let := Fintype.ofFinite J
  simp [mass_def]

lemma mass_smul (c : ℝ) (f : J → ℝ → ℝ) (a : ℝ) : mass (c • f) a = c * mass f a := by
  let := Fintype.ofFinite J
  simp only [mass_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul,
    ← Finset.mul_sum]

lemma BVTest.mass_add (hf : BVTest f) (hh : BVTest h) (a : ℝ) :
    mass (f + h) a = mass f a + mass h a := by
  let := Fintype.ofFinite J
  simp only [mass_def, Pi.add_apply, mul_add]
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦
    integral_add ((hf.exp_mul a).integrable j) ((hh.exp_mul a).integrable j))

lemma BVTest.mass_sum {ι : Type*} {s : Finset ι} {f : ι → J → ℝ → ℝ}
    (hf : ∀ i ∈ s, BVTest (f i)) (a : ℝ) :
    mass (∑ i ∈ s, f i) a = ∑ i ∈ s, mass (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, BVTest (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (hf _ (Finset.mem_insert_self _ _)).mass_add (sum hs), ih hs]

end BSD.P1

end OAI.NumberTheory.BirchSwinnertonDyer
