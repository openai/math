module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniformly soft families

We specialize `Soft` to the case of bounded size parameter, i.e. a weight
and polynomial cost bound uniform in the indices. The main estimate
is summation over ℕ with linearly decaying weight.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Real
open scoped ENNReal Topology

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {ι : Type*} {X Y Z : ι → C} {F G : ∀ i, X i ⟶ Y i} {w w' : ι → ℝ}

lemma soft_bound (h : Soft 0 w F) :
    ∃ q : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
      ocost (F i) (w i - t) ≤ ENNReal.ofReal (q t) := by
  simpa using h.bound

lemma soft_of_bound (h : Weight 0 w F) (hb :
    ∃ q : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
      ocost (F i) (w i - t) ≤ ENNReal.ofReal (q t)) : Soft 0 w F where
  weight := h
  bound := by simpa using hb

lemma soft_neg (h : Soft 0 w F) : Soft 0 w (fun i ↦ -F i) :=
  h.of_ocost_le fun _ _ ↦ by simp

lemma ocost_add' {A B : C} (f g : A ⟶ B) (t : ℝ) :
    ocost (f+g) t ≤ ocost f (t-1) + ocost g (t-1) := by
  apply ocost_add
  rw [← two_mul]
  calc
    _ ≤ exp 1 * exp (t-1) := by
      gcongr
      linarith [add_one_le_exp 1]
    _ = exp t := by rw [← exp_add, add_sub_cancel]

lemma soft_add (h : Soft 0 w F) (k : Soft 0 w G) :
    Soft 0 w (fun i ↦ F i + G i) := by
  obtain ⟨q, hq⟩ := soft_bound h
  obtain ⟨p, hp⟩ := soft_bound k
  refine soft_of_bound (h.weight.add k.weight)
    ⟨(q+p).comp (Growth.id + 1), fun i t ht ↦ ?_⟩
  refine (ocost_add' _ _ _).trans ?_
  rw [Growth.comp_apply, Growth.add_apply, Growth.add_apply, Growth.id_apply,
    max_eq_right ht, Growth.one_apply, ENNReal.ofReal_add (q.nonneg _) (p.nonneg _), sub_sub]
  exact add_le_add (hq i _ (by positivity)) (hp i _ (by positivity))

lemma weight_uniform_one (h : Weight 0 w F) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ocost (F i) (w i + R) ≤ 1 := by
  obtain ⟨q, hq⟩ := weight_iff.mp h
  simp only [Pi.zero_apply, abs_zero, zero_add] at hq
  exact ⟨_, q.nonneg 1, fun i ↦ (hq i _ le_rfl).trans (by simp)⟩

private lemma soft_transfer (h : Soft 0 w F) {A B : ι → C} {g : ∀ i, A i ⟶ B i}
    (hw : Weight 0 w' g) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i t, ocost (g i) (w' i - t) ≤ ocost (F i) (w i - (t+R)) + 1) :
    Soft 0 w' g := by
  obtain ⟨q, hq⟩ := soft_bound h
  refine soft_of_bound hw
    ⟨q.comp (Growth.id + Growth.const R) + 1, fun i t ht ↦ ?_⟩
  refine (hb i t).trans ?_
  rw [Growth.add_apply, Growth.one_apply, Growth.comp_apply, Growth.add_apply, Growth.id_apply,
    max_eq_right ht, Growth.const_apply, abs_of_nonneg hR,
    ENNReal.ofReal_add (q.nonneg _) zero_le_one, ENNReal.ofReal_one]
  exact add_le_add (hq i _ (by positivity)) le_rfl

lemma soft_comp (h : Soft 0 w F) {g : ∀ i, Y i ⟶ Z i} (k : Weight 0 w' g) :
    Soft 0 (fun i ↦ w i + w' i) (fun i ↦ F i ≫ g i) := by
  obtain ⟨R, hR, hk⟩ := weight_uniform_one k
  refine soft_transfer h (h.weight.comp k) hR fun i t ↦ ?_
  rw [show w i + w' i - t = w i - (t+R) + (w' i + R) by ring]
  exact (ocost_comp ..).trans (add_le_add le_rfl (hk i))

lemma soft_precomp (h : Soft 0 w F) {g : ∀ i, Z i ⟶ X i} (k : Weight 0 w' g) :
    Soft 0 (fun i ↦ w' i + w i) (fun i ↦ g i ≫ F i) := by
  obtain ⟨R, hR, hk⟩ := weight_uniform_one k
  refine soft_transfer h (k.comp h.weight) hR fun i t ↦ ?_
  rw [add_comm _ 1, show w' i + w i - t = w' i + R + (w i - (t+R)) by ring]
  exact (ocost_comp ..).trans (add_le_add (hk i) le_rfl)

lemma soft_shift (h : Soft 0 w F) {A B : ι → C} {g : ∀ i, A i ⟶ B i}
    (hb : ∀ i t, ocost (g i) (w' i + t) ≤ ocost (F i) (w i + t)) :
    Soft 0 w' g where
  weight := by
    obtain ⟨q, hq⟩ := weight_iff.mp h.weight
    exact weight_iff.mpr ⟨q, fun i x hx ↦ (hb i _).trans (hq i x hx)⟩
  bound := by
    obtain ⟨q, hq⟩ := h.bound
    exact ⟨q, fun i t ht ↦ (hb i _).trans (hq i t ht)⟩

lemma soft_smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (h : Soft 0 w F) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ * exp (w i) ≤ exp (w' i)) :
    Soft 0 w' (fun i ↦ a i • F i) := by
  apply soft_shift h
  intro i t
  apply ocost_smul
  rw [exp_add, exp_add, ← mul_assoc]
  gcongr
  exact ha i

lemma nat_sum_fee {f : ℕ → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∀ n, f n * ENNReal.ofReal (intFee n) ≤ M) :
    ∑' n, f n ≤ M := by
  calc
    _ ≤ ∑' n : ℤ, f n.natAbs := by
      simpa using ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective
        (fun n : ℤ ↦ f n.natAbs)
    _ ≤ M := tsum_le_of_intFee fun n ↦ by simpa using h n.natAbs

/-- Rapid decay of costs with any polynomial marker. -/
lemma soft_profile_sum {A B : ι × ℕ → C} {f : ∀ j, A j ⟶ B j} {v : ι × ℕ → ℝ}
    (h : Soft 0 (fun j ↦ v j - j.2) f) (q : Growth) :
    ∃ p : Growth, ∀ (i : ι) (t : ℝ), 0 ≤ t →
      ∑' n, ocost (f (i,n)) (v (i,n) - t) * ENNReal.ofReal (q n)
        ≤ ENNReal.ofReal (p t) := by
  obtain ⟨p, hp⟩ := Soft.profile (u := fun _ ↦ 0) (w := v) (d := fun j ↦ j.2)
    ((h.of_le fun _ ↦ by simp).mono (Poly.const _ 0)) (q * intFee)
  refine ⟨p, fun i t ht ↦ nat_sum_fee fun n ↦ ?_⟩
  rw [mul_assoc, ← ENNReal.ofReal_mul (q.nonneg _)]
  simpa using hp (i,n) t ht

lemma exp_nat_allowance (x : ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, exp (x - n - 1) ≤ exp x := by
  have ha : exp (-1) < 1 := exp_lt_one_iff.mpr (by simp)
  have h := hasSum_geometric_of_lt_one (exp_pos _).le ha
  calc
    _ = exp (x-1) * ∑ n ∈ s, exp (-1) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring
    _ ≤ exp (x-1) * (1 - exp (-1))⁻¹ := by
      gcongr
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum s fun _ _ ↦ by positivity
    _ ≤ exp x := by
      rw [mul_inv_le_iff₀ (sub_pos.mpr ha), sub_eq_add_neg x, exp_add]
      gcongr
      have : exp (-1) ≤ 1/2 := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
      linarith

lemma ocost_hasSum_nat {A B : C} {f : ℕ → (A ⟶ B)} {g : A ⟶ B} (h : HasSum f g) (x : ℝ) :
    ocost g x ≤ ∑' n, ocost (f n) (x - n - 2) := by
  refine ocost_le_of_tendsto h (sub_lt_self x zero_lt_one)
    (Eventually.of_forall fun s ↦ ?_)
  refine (ocost_sum s f (fun n ↦ x - n - 2) ?_).trans (ENNReal.sum_le_tsum s)
  convert exp_nat_allowance (x-1) s using 1
  ring_nf

lemma ocost_tsum_nat {A B : C} (f : ℕ → (A ⟶ B)) (x : ℝ) :
    ocost (∑' n, f n) x ≤ ∑' n, ocost (f n) (x - n - 2) := by
  by_cases h : Summable f
  · exact ocost_hasSum_nat h.hasSum x
  · simp [tsum_eq_zero_of_not_summable h]

/-- A summation lemma for families of series with linearly decaying weight. -/
lemma soft_tsum {f : ∀ i, ℕ → (X i ⟶ Y i)}
    (h : Soft 0 (fun j : ι × ℕ ↦ w j.1 - 2*j.2) (fun j ↦ f j.1 j.2)) :
    Soft 0 w (fun i ↦ ∑' n, f i n) := by
  apply soft_of_bound
  · apply Weight.tsum (C := fun _ ↦ C) (F := f) (Grading.nat _)
    refine ((h.weight.reindex (fun j : (_ : ι) × ℕ ↦ (j.1,j.2))).mono (Poly.const _ 0)).of_le ?_
    intro j
    simp [Grading.decay]
    linarith
  · obtain ⟨q, hq⟩ := soft_profile_sum (v := fun j : ι × ℕ ↦ w j.1 - j.2)
      (h.of_le fun _ ↦ by linarith) 1
    refine ⟨q.comp (Growth.id + 2), fun i t ht ↦ (ocost_tsum_nat _ _).trans ?_⟩
    simp only [Growth.one_apply, ENNReal.ofReal_one, mul_one] at hq
    rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right ht, Growth.two_apply]
    refine (ENNReal.tsum_le_tsum fun n ↦ ocost_mono _ ?_).trans (hq i _ (by positivity))
    linarith

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
