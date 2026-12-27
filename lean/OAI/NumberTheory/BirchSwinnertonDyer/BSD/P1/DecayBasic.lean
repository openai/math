module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open scoped ContDiff
variable {J J' E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {k l : ℕ} {f g : J → ℝ → E}

lemma decayNorm_nonneg (a : ℝ) (k : ℕ) (f : J → ℝ → E) : 0 ≤ decayNorm a k f := by
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨_, _, _, _, rfl⟩)
  · exact le_rfl
  positivity

lemma decayNorm_le {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l ≤ k, ∀ j x, Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ M) :
    decayNorm a k f ≤ M := by
  apply csSup_le ⟨0, .inl rfl⟩
  rintro r (rfl | ⟨_, hl, _, _, rfl⟩)
  · exact hM
  exact h _ hl _ _

lemma hasDecay_and_norm_le (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (smooth : ∀ j, ContDiff ℝ ∞ (f j))
    (h : ∀ k l, l ≤ k → ∀ j x, Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ M k) :
    HasDecay a f ∧ ∀ k, decayNorm a k f ≤ M k :=
  ⟨⟨smooth, fun k => ⟨_, h k k le_rfl⟩⟩, fun k => decayNorm_le (hM k) (h k)⟩

namespace HasDecay
variable (hf : HasDecay a f)
include hf

lemma le_norm (hl : l ≤ k) (j : J) (x : ℝ) :
    Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ decayNorm a k f := by
  unfold decayNorm
  refine le_csSup ?_ (.inr ⟨l, hl, j, x, rfl⟩)
  choose M hM using hf.bound
  have h : (Finset.Iic k).Nonempty := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  use max 0 ((Finset.Iic k).sup' h M)
  rintro _ (rfl | ⟨l, hl, j, x, rfl⟩)
  · exact le_max_left ..
  exact (hM l j x).trans ((Finset.le_sup' M (Finset.mem_Iic.mpr hl)).trans (le_max_right ..))

lemma le_norm_zero (j : J) (x : ℝ) :
    Real.exp (a * |x|) * ‖f j x‖ ≤ decayNorm a 0 f := by
  simpa only [iteratedDeriv_zero] using hf.le_norm (l := 0) le_rfl j x

lemma iteratedDeriv_le (hl : l ≤ k) (j : J) (x : ℝ) :
    ‖iteratedDeriv l (f j) x‖ ≤ decayNorm a k f * Real.exp (-a * |x|) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact hf.le_norm hl j x

lemma apply_le (j : J) (x : ℝ) :
    ‖f j x‖ ≤ decayNorm a 0 f * Real.exp (-a * |x|) := by
  simpa only [iteratedDeriv_zero] using hf.iteratedDeriv_le (l := 0) le_rfl j x

lemma monotone_norm : Monotone (fun k => decayNorm a k f) :=
  fun _ _ hk => decayNorm_le (decayNorm_nonneg ..) fun _ hl => hf.le_norm (hl.trans hk)

lemma contDiffAt (j : J) (x : ℝ) (k : ℕ) : ContDiffAt ℝ k (f j) x :=
  ((hf.smooth j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

private lemma mono_and_norm (hba : b ≤ a) :
    HasDecay b f ∧
    ∀ k, decayNorm b k f ≤ decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..) hf.smooth ?_
  intro k l hl j x
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hba (abs_nonneg _))) (norm_nonneg _)).trans (hf.le_norm hl j x)

lemma mono (hba : b ≤ a) : HasDecay b f :=
  (mono_and_norm hf hba).1

lemma norm_mono (hba : b ≤ a) (k : ℕ) :
    decayNorm b k f ≤ decayNorm a k f :=
  (mono_and_norm hf hba).2 k

private lemma reindex_and_norm (φ : J' → J) :
    HasDecay a (fun j => f (φ j)) ∧
    ∀ k, decayNorm a k (fun j => f (φ j)) ≤ decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..) (fun j => hf.smooth _) ?_
  intro k l hl j x
  exact hf.le_norm hl _ _

lemma reindex (φ : J' → J) : HasDecay a (fun j => f (φ j)) :=
  (reindex_and_norm hf φ).1

lemma norm_reindex (φ : J' → J) (k : ℕ) :
    decayNorm a k (fun j => f (φ j)) ≤ decayNorm a k f :=
  (reindex_and_norm hf φ).2 k

private lemma add_and_norm (hg : HasDecay a g) :
    HasDecay a (f + g) ∧
    ∀ k, decayNorm a k (f + g) ≤ decayNorm a k f + decayNorm a k g := by
  refine hasDecay_and_norm_le _ (fun k => add_nonneg (decayNorm_nonneg ..) (decayNorm_nonneg ..))
    (fun j => (hf.smooth j).add (hg.smooth j)) ?_
  intro k l hl j x
  rw [Pi.add_apply, iteratedDeriv_add (hf.contDiffAt j x l) (hg.contDiffAt j x l)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf.le_norm hl j x) (hg.le_norm hl j x)

lemma add (hg : HasDecay a g) : HasDecay a (f + g) :=
  (add_and_norm hf hg).1

lemma norm_add (hg : HasDecay a g) (k : ℕ) :
    decayNorm a k (f + g) ≤ decayNorm a k f + decayNorm a k g :=
  (add_and_norm hf hg).2 k

section SMul
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

private lemma const_smul_and_norm (c : 𝕜) :
    HasDecay a (c • f) ∧
    ∀ k, decayNorm a k (c • f) ≤ ‖c‖ * decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg (norm_nonneg _) (decayNorm_nonneg ..))
    (fun j => (hf.smooth j).const_smul _) ?_
  intro k l hl j x
  rw [Pi.smul_apply, iteratedDeriv_const_smul (hf.contDiffAt j x l), norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.le_norm hl j x) (norm_nonneg _)

lemma const_smul (c : 𝕜) : HasDecay a (c • f) :=
  (const_smul_and_norm hf c).1

lemma norm_const_smul (c : 𝕜) (k : ℕ) :
    decayNorm a k (c • f) ≤ ‖c‖ * decayNorm a k f :=
  (const_smul_and_norm hf c).2 k

end SMul

lemma neg : HasDecay a (-f) := by
  simpa using hf.const_smul (-1 : ℝ)

lemma norm_neg (k : ℕ) : decayNorm a k (-f) ≤ decayNorm a k f := by
  simpa using hf.norm_const_smul (-1 : ℝ) k

lemma sub (hg : HasDecay a g) : HasDecay a (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma norm_sub (hg : HasDecay a g) (k : ℕ) :
    decayNorm a k (f - g) ≤ decayNorm a k f + decayNorm a k g := by
  rw [sub_eq_add_neg]
  exact (hf.norm_add hg.neg k).trans (add_le_add le_rfl (hg.norm_neg k))

private lemma reflect_and_norm :
    HasDecay a (fun j x => f j (-x)) ∧
    ∀ k, decayNorm a k (fun j x => f j (-x)) ≤ decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..)
    (fun j => (hf.smooth j).comp contDiff_id.neg) ?_
  intro k l hl j x
  rw [iteratedDeriv_comp_neg, norm_smul]
  simpa using hf.le_norm hl j (-x)

lemma reflect : HasDecay a (fun j x => f j (-x)) :=
  (reflect_and_norm hf).1

lemma norm_reflect (k : ℕ) :
    decayNorm a k (fun j x => f j (-x)) ≤ decayNorm a k f :=
  (reflect_and_norm hf).2 k

private lemma shift_and_norm (t : ℝ) :
    HasDecay a (fun j x => f j (x - t)) ∧
    ∀ k, decayNorm a k (fun j x => f j (x - t)) ≤ Real.exp (|a| * |t|) * decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg (Real.exp_nonneg _) (decayNorm_nonneg ..))
    (fun j => (hf.smooth j).comp (contDiff_id.sub contDiff_const)) ?_
  intro k l hl j x
  rw [iteratedDeriv_comp_sub_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.le_norm hl j (x - t)) (Real.exp_nonneg _))
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa using abs_abs_sub_abs_le_abs_sub x (x - t)

lemma shift (t : ℝ) : HasDecay a (fun j x => f j (x - t)) :=
  (shift_and_norm hf t).1

lemma norm_shift (t : ℝ) (k : ℕ) :
    decayNorm a k (fun j x => f j (x - t)) ≤ Real.exp (|a| * |t|) * decayNorm a k f :=
  (shift_and_norm hf t).2 k

private lemma deriv_and_norm :
    HasDecay a (fun j => _root_.deriv (f j)) ∧
    ∀ k, decayNorm a k (fun j => _root_.deriv (f j)) ≤ decayNorm a (k + 1) f := by
  refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..)
    (fun j => (contDiff_infty_iff_deriv.mp (hf.smooth j)).2) ?_
  intro k l hl j x
  rw [← iteratedDeriv_succ']
  exact hf.le_norm (Nat.succ_le_succ hl) j x

lemma deriv : HasDecay a (fun j => _root_.deriv (f j)) :=
  (deriv_and_norm hf).1

lemma norm_deriv (k : ℕ) :
    decayNorm a k (fun j => _root_.deriv (f j)) ≤ decayNorm a (k + 1) f :=
  (deriv_and_norm hf).2 k

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma clm_and_norm (T : E →L[ℝ] F) :
    HasDecay a (fun j x => T (f j x)) ∧
    ∀ k, decayNorm a k (fun j x => T (f j x)) ≤ ‖T‖ * decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg (norm_nonneg _) (decayNorm_nonneg ..))
    (fun j => T.contDiff.comp (hf.smooth j)) ?_
  intro k l hl j x
  have h : iteratedDeriv l (T ∘ f j) x = T (iteratedDeriv l (f j) x) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      T.iteratedFDeriv_comp_left (hf.contDiffAt _ _ _) le_rfl,
      iteratedDeriv_eq_iteratedFDeriv]
    rfl
  change _ * ‖iteratedDeriv l (T ∘ f j) x‖ ≤ _
  rw [h]
  refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.le_norm hl j x) (norm_nonneg _)

lemma clm (T : E →L[ℝ] F) : HasDecay a (fun j x => T (f j x)) :=
  (clm_and_norm hf T).1

lemma norm_clm (T : E →L[ℝ] F) (k : ℕ) :
    decayNorm a k (fun j x => T (f j x)) ≤ ‖T‖ * decayNorm a k f :=
  (clm_and_norm hf T).2 k

end HasDecay

section Smul
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

lemma iteratedDeriv_smul_le [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {u : ℝ → 𝕜} {v : ℝ → E} {x A B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hA : ∀ i ≤ k, ‖iteratedDeriv i u x‖ ≤ A)
    (hB : ∀ i ≤ k, ‖iteratedDeriv i v x‖ ≤ B) (hl : l ≤ k) :
    ‖iteratedDeriv l (fun x => u x • v x) x‖ ≤ 2 ^ k * A * B := by
  have h := norm_iteratedFDeriv_smul_le hu hv x (n := l) (WithTop.coe_le_coe.mpr le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hA' := (norm_nonneg _).trans (hA k le_rfl)
  have hB' := (norm_nonneg _).trans (hB k le_rfl)
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      gcongr
      · apply hA; omega
      · apply hB; omega
    _ = 2 ^ l * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := by gcongr; norm_num

namespace HasDecay
section
variable [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {u : J → ℝ → 𝕜}

private lemma smul_and_norm (hu : HasDecay a u) (hf : HasDecay b f) :
    HasDecay (a + b) (fun j x => u j x • f j x) ∧
    ∀ k, decayNorm (a + b) k (fun j x => u j x • f j x) ≤
      2 ^ k * decayNorm a k u * decayNorm b k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg
    (mul_nonneg (by positivity) (decayNorm_nonneg ..)) (decayNorm_nonneg ..))
    (fun j => (hu.smooth j).smul (hf.smooth j)) ?_
  intro k l hl j x
  refine (mul_le_mul_of_nonneg_left (iteratedDeriv_smul_le (hu.smooth j) (hf.smooth j)
    (fun i hi => hu.iteratedDeriv_le hi j x) (fun i hi => hf.iteratedDeriv_le hi j x) hl)
    (Real.exp_nonneg _)).trans (le_of_eq ?_)
  rw [add_mul, Real.exp_add, neg_mul, neg_mul, Real.exp_neg, Real.exp_neg]
  field_simp

lemma smul (hu : HasDecay a u) (hf : HasDecay b f) : HasDecay (a + b) (fun j x => u j x • f j x) :=
  (smul_and_norm hu hf).1

lemma norm_smul (hu : HasDecay a u) (hf : HasDecay b f) (k : ℕ) :
    decayNorm (a + b) k (fun j x => u j x • f j x) ≤ 2 ^ k * decayNorm a k u * decayNorm b k f :=
  (smul_and_norm hu hf).2 k
end

variable {u v : J → ℝ → 𝕜}
lemma mul (hu : HasDecay a u) (hv : HasDecay b v) : HasDecay (a + b) (u * v) :=
  hu.smul hv

lemma norm_mul (hu : HasDecay a u) (hv : HasDecay b v) (k : ℕ) :
    decayNorm (a + b) k (u * v) ≤ 2 ^ k * decayNorm a k u * decayNorm b k v :=
  hu.norm_smul hv k
end HasDecay
end Smul

lemma HasDecay.zero : HasDecay a (0 : J → ℝ → E) :=
  ⟨fun _ => contDiff_const, fun _ => ⟨0, by simp⟩⟩

@[simp] lemma decayNorm_zero (a : ℝ) (k : ℕ) : decayNorm a k (0 : J → ℝ → E) = 0 :=
  le_antisymm (decayNorm_le le_rfl (by simp)) (decayNorm_nonneg ..)

namespace HasDecay

private lemma const_and_norm (c : E) :
    HasDecay 0 (fun _ : J => fun _ => c) ∧
    ∀ k, decayNorm 0 k (fun _ : J => fun _ => c) ≤ ‖c‖ := by
  refine hasDecay_and_norm_le _ (fun k => norm_nonneg _)
    (fun _ => contDiff_const) ?_
  intro k l hl j x
  rw [iteratedDeriv_const]
  split <;> simp

lemma const (c : E) : HasDecay 0 (fun _ : J => fun _ => c) :=
  (const_and_norm c).1

lemma norm_const (c : E) (k : ℕ) :
    decayNorm 0 k (fun _ : J => fun _ => c) ≤ ‖c‖ :=
  (const_and_norm c).2 k

variable {ι : Type*} {s : Finset ι} {u : ι → J → ℝ → E}

lemma sum (hu : ∀ i ∈ s, HasDecay a (u i)) : HasDecay a (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (by simp)).add (ih fun j hj => hu j (by simp [hj]))

lemma norm_sum (hu : ∀ i ∈ s, HasDecay a (u i)) (k : ℕ) :
    decayNorm a k (∑ i ∈ s, u i) ≤ ∑ i ∈ s, decayNorm a k (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hu' : ∀ j ∈ s, HasDecay a (u j) := fun j hj => hu j (by simp [hj])
    exact ((hu i (by simp)).norm_add (sum hu') k).trans (add_le_add le_rfl (ih hu'))

end HasDecay

namespace HasDecay

lemma of_finite_range (hfin : (Set.range f).Finite)
    (h : ∀ j, HasDecay a (fun _ : Unit => f j)) : HasDecay a f := by
  refine ⟨fun j => (h j).smooth (), fun k => ?_⟩
  obtain ⟨C, hC⟩ := (hfin.image (fun g => decayNorm a k (fun _ : Unit => g))).exists_le
  exact ⟨C, fun j x => ((h j).le_norm le_rfl () x).trans (hC _ ⟨_, ⟨j, rfl⟩, rfl⟩)⟩

lemma of_compact (hfin : (Set.range f).Finite) (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (hc : ∀ j, HasCompactSupport (f j)) : HasDecay a f := by
  refine of_finite_range hfin (fun j => ⟨fun _ => hs j, fun k => ?_⟩)
  have h : HasCompactSupport (iteratedDeriv k (f j)) := by
    induction k with
    | zero => simpa using hc j
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have h' : HasCompactSupport
      ((fun x => Real.exp (a * |x|)) * (fun x => ‖iteratedDeriv k (f j) x‖)) :=
    h.norm.mul_left
  obtain ⟨C, hC⟩ := h'.exists_bound_of_continuous
    (Continuous.mul (by fun_prop) (((hs j).continuous_iteratedDeriv k
      (WithTop.coe_le_coe.mpr le_top)).norm))
  exact ⟨C, fun _ x => (le_abs_self _).trans (hC x)⟩

private lemma weight_and_norm (hf : HasDecay a f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j x, f j x ≠ 0 → Real.exp ((b - a) * |x|) ≤ M) :
    HasDecay b f ∧
    ∀ k, decayNorm b k f ≤ M * decayNorm a k f := by
  refine hasDecay_and_norm_le _ (fun k => mul_nonneg hM (decayNorm_nonneg ..))
    hf.smooth ?_
  intro k l hl j x
  by_cases hx : Real.exp ((b - a) * |x|) ≤ M
  · refine le_trans ?_ (mul_le_mul hx (hf.le_norm hl j x) (by positivity) hM)
    rw [← mul_assoc, ← Real.exp_add, sub_mul, sub_add_cancel]
  · have he : Filter.EventuallyEq (nhds x) (f j) 0 := by
      have hc : Continuous (fun y => Real.exp ((b - a) * |y|)) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
      exact not_ne_iff.mp fun hy' => not_le_of_gt hy (h _ _ hy')
    rw [he.iteratedDeriv_eq l, iteratedDeriv_const_zero, norm_zero, mul_zero]
    exact mul_nonneg hM (decayNorm_nonneg ..)

lemma weight (hf : HasDecay a f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j x, f j x ≠ 0 → Real.exp ((b - a) * |x|) ≤ M) :
    HasDecay b f :=
  (weight_and_norm hf hM h).1

lemma norm_weight (hf : HasDecay a f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j x, f j x ≠ 0 → Real.exp ((b - a) * |x|) ≤ M) (k : ℕ) :
    decayNorm b k f ≤ M * decayNorm a k f :=
  (weight_and_norm hf hM h).2 k

lemma norm_eq_zero (hf : HasDecay a f) (k : ℕ) : decayNorm a k f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, decayNorm_zero]⟩
  ext j x
  have := hf.iteratedDeriv_le (Nat.zero_le k) j x
  simpa [h] using this

end HasDecay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
