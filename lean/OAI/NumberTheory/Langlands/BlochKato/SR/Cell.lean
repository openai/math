module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # Kernel estimates for thin pulses -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Age _root_.MeasureTheory TimeGroup
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

structure Cell (R : Spectrum ι) (d k : ℝ) (f : Age R.G) : Prop where
  nonneg : 0 ≤ f
  depth (z) : f z ≠ 0 → 1 ≤ d * rt z
  test : R.M.Test f
  cost (z) : |R.M.K f z| ≤ k

namespace Cell
variable {f : Age R.G} {d k : ℝ}

lemma zero : Cell R d 0 0 where
  nonneg := le_refl _
  depth _ h := (h rfl).elim
  test := .zero
  cost z := by
    rw [R.M.null_zero.K R.valid.toSound, Pi.zero_apply, abs_zero]

lemma add (h : Cell R d k f) {g q} (h' : Cell R d q g) : Cell R d (k+q) (f+g) where
  nonneg := add_nonneg h.nonneg h'.nonneg
  depth z hz := by
    by_cases a : f z = 0
    · rw [Age.add_apply, a, zero_add] at hz
      exact h'.depth z hz
    · exact h.depth z a
  test := h.test.add h'.test
  cost z := by
    rw [h.test.K_add h'.test R.valid.toSound, Pi.add_apply]
    exact (abs_add_le ..).trans (add_le_add (h.cost z) (h'.cost z))

lemma mono (h : Cell R d k f) {q} (le : k ≤ q) : Cell R d q f :=
  { h with cost := fun z => (h.cost z).trans le }

lemma sum {I : Type} {f : I → Age R.G} {k : I → ℝ}
    (h : ∀ i, Cell R d (k i) (f i)) (s : Finset I) :
    Cell R d (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (R := R) (d := d)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

lemma pack {I : Type} [Fintype I] {f : I → Age R.G} (h : ∀ i, Cell R d k (f i))
    {K} (hk : 0 ≤ k) (bd : Fintype.card I * k ≤ K) (s : Finset I) :
    Cell R d K (∑ i ∈ s, f i) := by
  apply (sum h s).mono
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_univ s)) hk) bd

variable (h : Cell R d k f)
include h

lemma cost_nonneg : 0 ≤ k := (abs_nonneg _).trans (h.cost 1)

lemma mass : H f ≤ d^2 * V f := by
  rw [H_def, V_def, ← integral_const_mul]
  apply integral_mono f.integrable (f.integrable_u.const_mul _)
  intro z
  change f z ≤ d ^ 2 * (u z * f z)
  by_cases hz : f z = 0
  · simp [hz]
  have e : 1 ≤ d ^ 2 * u z := by
    rw [← rt_mul_rt, ← sq, ← mul_pow]
    exact one_le_pow₀ (h.depth z hz)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (h.nonneg z) e

lemma energy : ‖R.M.vec f‖^2 ≤ d*k * V f := by
  rw [← real_inner_self_eq_norm_sq, h.test.inner, V_def, ← integral_const_mul]
  apply integral_mono (h.test.integrable_K _) (f.integrable_u.const_mul _)
  intro z
  change f.sig z * R.M.K f z ≤ d*k * (u z * f z)
  by_cases hz : f z = 0
  · rw [sig_apply, hz]; simp
  rw [← rt_mul_sig]
  have nn : 0 ≤ f.sig z := sig_nonneg.mpr h.nonneg z
  have p := (le_abs_self _).trans (h.cost z)
  have q := le_mul_of_one_le_left h.cost_nonneg (h.depth z hz)
  exact le_trans (mul_le_mul_of_nonneg_left (p.trans q) nn) (le_of_eq (by ring))

lemma tax {m z r} (vm : V f ≤ m) (hz : rt z ≤ r) :
    |R.M.r f z| ≤ m + (r*d)^2*m + r*k := by
  have hv := V_nonneg h.nonneg
  have hv' := H_nonneg h.nonneg
  have := h.cost_nonneg
  have rt := rt_pos z
  unfold Age.Score.r
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (add_nonneg hv (mul_nonneg (u_pos _).le hv')),
    abs_mul, abs_of_pos rt, ← rt_mul_rt, ← pow_two, mul_pow, mul_assoc]
  refine add_le_add (add_le_add vm ?_) ?_
  · apply mul_le_mul (pow_le_pow_left₀ rt.le hz _) _ hv' (sq_nonneg _)
    exact h.mass.trans (mul_le_mul_of_nonneg_left vm (sq_nonneg _))
  · exact mul_le_mul hz (h.cost z) (abs_nonneg _) (rt.le.trans hz)

end Cell
end OAI.NumberTheory.Langlands.BlochKato.SR
