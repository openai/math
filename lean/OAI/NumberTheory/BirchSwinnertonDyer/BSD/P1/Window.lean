module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonStep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

/-!
# Smooth cutoff estimates

Multiplication by a plateau and the complementary tail. The symmetric cutoff
has transition width 1 on each side. For general widths we track the polynomial
cost (also if the two transitions overlap).
-/

open Real

def stepCost (k : ℕ) (r : ℝ) : ℝ :=
  max 1 |r| ^ k * (∑ i ∈ Finset.range (k+1), trStep.bound i)

lemma stepCost_nonneg (k : ℕ) (r : ℝ) : 0 ≤ stepCost k r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (trStep.bound_pos _).le)

variable {J : Type*}

lemma decay_trStep (a b : ℝ) :
    HasDecay 0 (fun _ : J => trStep a b) ∧
    ∀ k, decayNorm 0 k (fun _ : J => trStep a b) ≤ stepCost k (b-a)⁻¹ := by
  refine hasDecay_and_norm_le _ (fun k => stepCost_nonneg ..)
    (fun _ => trStep.contDiff a b) (fun k l hl _ x => ?_)
  rw [zero_mul, exp_zero, one_mul, Real.norm_eq_abs]
  refine (trStep.deriv_le' a b l x).trans ?_
  refine mul_le_mul ?_ ?_ (trStep.bound_pos _).le (by positivity)
  · exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) l).trans
      (pow_le_pow_right₀ (le_max_left ..) hl)
  · exact Finset.single_le_sum (f := trStep.bound)
      (fun _ _ => (trStep.bound_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl))

def plateauCost (k : ℕ) (r s : ℝ) : ℝ :=
  2 ^ k * stepCost k r * stepCost k s

lemma plateauCost_nonneg (k : ℕ) (r s : ℝ) : 0 ≤ plateauCost k r s :=
  mul_nonneg (mul_nonneg (by positivity) (stepCost_nonneg ..)) (stepCost_nonneg ..)

lemma decay_trPlateau (a b c d : ℝ) :
    HasDecay 0 (fun _ : J => trPlateau a b c d) ∧
    ∀ k, decayNorm 0 k (fun _ : J => trPlateau a b c d) ≤
      plateauCost k (b-a)⁻¹ (d-c)⁻¹ := by
  obtain ⟨h, h'⟩ := decay_trStep (J := J) a b
  obtain ⟨g, g'⟩ := decay_trStep (J := J) (-d) (-c)
  rw [show -c - -d = d - c by ring] at g'
  constructor
  · have := h.mul g.reflect
    rw [add_zero] at this
    exact this
  intro k
  have := h.norm_mul g.reflect k
  rw [add_zero] at this
  exact this.trans (mul_le_mul (mul_le_mul_of_nonneg_left (h' k) (by positivity))
    ((g.norm_reflect k).trans (g' k)) (decayNorm_nonneg ..)
    (mul_nonneg (by positivity) (stepCost_nonneg ..)))

def cutoff (T : ℝ) : ℝ → ℝ :=
  trPlateau (-(T+1)) (-T) T (T+1)

namespace cutoff

variable (T x : ℝ)

lemma nonneg : 0 ≤ cutoff T x := trPlateau.nonneg ..
lemma le_one : cutoff T x ≤ 1 := trPlateau.le_one ..

@[simp] lemma neg : cutoff T (-x) = cutoff T x := by
  simpa only [neg_neg] using! trPlateau.flip (-(T+1)) (-T) T (T+1) x

variable {T x}

lemma one (h : |x| ≤ T) : cutoff T x = 1 :=
  trPlateau.one (by linarith) (by linarith) (abs_le.mp h)

lemma support (h : cutoff T x ≠ 0) : |x| < T+1 :=
  abs_lt.mpr (trPlateau.support_subset h)

private lemma shift (T y : ℝ) : trStep (-(T+1)) (-T) y = trStep (-1) 0 (y + T) := by
  have := trStep.shift (-(T+1)) (-T) y T
  rw [neg_add_cancel, show -(T+1) + T = -1 by ring] at this
  exact this.symm

lemma mono {T T' : ℝ} (h : T ≤ T') (x : ℝ) : cutoff T x ≤ cutoff T' x := by
  simp only [cutoff, trPlateau, shift]
  exact mul_le_mul (trStep.mono _ _ (add_le_add le_rfl h))
    (trStep.mono _ _ (add_le_add le_rfl h)) (trStep.nonneg ..) (trStep.nonneg ..)

lemma decay (T : ℝ) : HasDecay 0 (fun _ : J => cutoff T) :=
  (decay_trPlateau ..).1

lemma norm_le (T : ℝ) (k : ℕ) :
    decayNorm 0 k (fun _ : J => cutoff T) ≤ plateauCost k 1 1 := by
  simpa only [show -T - -(T+1) = 1 by ring, show T+1 - T = 1 by ring, inv_one] using!
    (decay_trPlateau (J := J) (-(T+1)) (-T) T (T+1)).2 k

end cutoff

/-- Cost for multiplying by cutoff; also bounds the complementary operation. -/
def cutCost (k : ℕ) : ℝ := 1 + 2 ^ k * plateauCost k 1 1

lemma cutCost_pos (k : ℕ) : 0 < cutCost k :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (plateauCost_nonneg ..))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutSignal (f : J → ℝ → E) (T : ℝ) (j : J) (x : ℝ) : E :=
  cutoff T x • f j x

namespace HasDecay

variable {a b : ℝ} {f : J → ℝ → E}

lemma cut (hf : HasDecay a f) (T : ℝ) : HasDecay a (cutSignal f T) := by
  simpa only [zero_add] using! (cutoff.decay T).smul hf

private lemma norm_cut' (hf : HasDecay a f) (T : ℝ) (k : ℕ) :
    decayNorm a k (cutSignal f T) ≤
      2 ^ k * plateauCost k 1 1 * decayNorm a k f := by
  have := (cutoff.decay T).norm_smul hf k
  rw [zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cutoff.norm_le T k) (by positivity)) (decayNorm_nonneg ..))

lemma norm_cut (hf : HasDecay a f) (T : ℝ) (k : ℕ) :
    decayNorm a k (cutSignal f T) ≤ cutCost k * decayNorm a k f :=
  (hf.norm_cut' T k).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (decayNorm_nonneg ..))

lemma norm_tail (hf : HasDecay a f) (h : b ≤ a) (T : ℝ) (k : ℕ) :
    decayNorm b k (f - cutSignal f T) ≤
      exp ((b-a)*T) * (cutCost k * decayNorm a k f) := by
  refine ((hf.sub (hf.cut T)).norm_weight (exp_nonneg ((b-a)*T)) ?_ k).trans ?_
  · intro j x hx
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left ?_ (sub_nonpos.mpr h)
    by_contra! he
    exact hx (by simp [cutSignal, cutoff.one he.le])
  · refine mul_le_mul_of_nonneg_left ((hf.norm_sub (hf.cut T) k).trans ?_) (exp_nonneg _)
    rw [cutCost, add_mul, one_mul]
    exact add_le_add le_rfl (hf.norm_cut' T k)

open Filter Topology

lemma tendsto_tail (hf : HasDecay a f) (h : b < a) (k : ℕ) :
    Tendsto (fun T => decayNorm b k (f - cutSignal f T)) atTop (𝓝 0) := by
  refine squeeze_zero (fun T => decayNorm_nonneg ..) (fun T => hf.norm_tail h.le T k) ?_
  have he := tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h))
  simpa only [zero_mul] using! he.mul_const (cutCost k * decayNorm a k f)

end HasDecay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
