module

public import OAI.NumberTheory.BSD.C11.D.Surface.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration on a finite schedule of steps
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.D.Surface

open MeasureTheory Filter
open scoped Topology

/-- The step at strike t (intended on [-B,B)). -/
def idx (B n : ℕ) (t : ℝ) : ℕ :=
  ⌊(t + B) * n⌋₊

lemma idx_lt {B n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ico (-(B : ℝ)) B) :
    idx B n t < 2 * B * n := by
  have ha : 0 ≤ t + B := by linarith [ht.1]
  apply (Nat.floor_lt (by positivity : 0 ≤ (t+B)*n)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right (by linarith [ht.2]) (by positivity)

lemma tendsto_idx (B : ℕ) (t : ℝ) (ht : -(B : ℝ) ≤ t) :
    Tendsto (fun n => (idx B n t : ℝ) / n) atTop (𝓝 (t + B)) := by
  have ha : 0 ≤ t + B := by linarith
  exact (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

private lemma rect_int (a b c : ℝ) :
    Integrable ((Set.Ico a b).indicator (fun _ => c)) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp [Real.volume_Ico]))

/-- Integral of the step function on [-B,B), extended by zero. -/
lemma plate_integral (B n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    let F := (Set.Ico (-(B : ℝ)) B).indicator (fun t => f (idx B n t))
    Integrable F ∧ (∫ t, F t) = (∑ k ∈ Finset.range (2 * B * n), f k) / n := by
  have hp : (0:ℝ) < n := by positivity
  let low (k : ℕ) : ℝ := k / (n : ℝ) - B
  let R k := (Set.Ico (-(B : ℝ)) (low k)).indicator (fun t => f (idx B n t))
  suffices ∀ k, Integrable (R k) ∧ (∫ t, R k t) = (∑ i ∈ Finset.range k, f i) / n by
    have e : low (2 * B * n) = B := by
      simp [low, hp.ne']; ring
    simpa only [R,e] using this (2 * B * n)
  intro k
  induction k with
  | zero =>
    have : R 0 = 0 := by funext; simp [R,low]
    simp [this]
  | succ k ih =>
    have h1 : -(B : ℝ) ≤ low k := by
      unfold low
      linarith [show (0:ℝ) ≤ k / (n : ℝ) by positivity]
    have dif : low (k+1) - low k = 1 / (n : ℝ) := by
      simp [low]; ring
    have h2 : low k ≤ low (k+1) := sub_nonneg.mp (by rw [dif]; positivity)
    have e : R (k+1) = R k + (Set.Ico (low k) (low (k+1))).indicator (fun _ => f k) := by
      unfold R
      rw [← Set.Ico_union_Ico_eq_Ico h1 h2,
        Set.indicator_union_of_disjoint Set.Ico_disjoint_Ico_same]
      suffices hh : (Set.Ico (low k) (low (k+1))).indicator (fun t => f (idx B n t)) =
          (Set.Ico (low k) (low (k+1))).indicator (fun _ => f k) by
        rw [hh]; rfl
      apply Set.indicator_congr
      intro t ht
      have : idx B n t = k := by
        rcases ht with ⟨hl,hr⟩
        unfold low at hl hr
        rw [sub_le_iff_le_add, div_le_iff₀ hp] at hl
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hp, Nat.cast_add_one] at hr
        exact Nat.floor_eq_iff (by linarith : 0 ≤ (t+B) * n) |>.mpr ⟨hl,hr⟩
      exact congrArg f this
    rw [e]
    refine ⟨ih.1.add (rect_int ..), ?_⟩
    rw [integral_add' ih.1 (rect_int ..), ih.2,
      integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h2), dif,
      smul_eq_mul, Finset.sum_range_succ]
    ring

/-- If list sums are asymptotically bounded below and step values are bounded
above a.e. by a layer profile (writing the profile specifically in the
layer normalization), compare the two estimates. -/
lemma sum_limit_le_integral
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (B : ℕ) (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (f : ι → ℕ → ℝ) (C : ℝ)
    (hf : ∀ᶠ i in l, ∀ k < 2 * B * n i, f i k ≤ C)
    (L : ℝ) (hL : ∀ r < L, ∀ᶠ i in l,
      r ≤ (∑ k ∈ Finset.range (2 * B * n i), f i k) / n i)
    (g : ℝ → ℝ) (u : ℝ) (hg : Integrable g)
    (hout : ∀ᵐ t : ℝ, t ∉ Set.Ico (-(B : ℝ)) B → 0 ≤ g t)
    (hin : ∀ᵐ t : ℝ, t ∈ Set.Ico (-(B : ℝ)) B →
      ∀ r, g t + (if t ≤ 0 then u else 0) < r →
        ∀ᶠ i in l, f i (idx B (n i) t) ≤ r) :
    L ≤ (∫ t, g t) + B * u := by
  let P := (Set.Ico (-(B : ℝ)) 0).indicator (fun _ => u)
  have hp : Integrable P := rect_int ..
  let I := Set.Ico (-(B : ℝ)) (B : ℝ)
  let F i := I.indicator (fun t => f i (idx B (n i) t))
  have hF i := plate_integral B (n i) (hn i) (f i)
  suffices L ≤ ∫ t, g t + P t by
    simpa only [integral_add hg hp, P, integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico, sub_neg_eq_add, zero_add, max_eq_left (Nat.cast_nonneg _),
      smul_eq_mul] using this
  refine integral_ge_of_upper (l := l) F (Eventually.of_forall fun i => (hF i).1)
    (hg.add hp) ?_ (I.indicator (fun _ => C)) (rect_int ..) ?_ ?_
  · filter_upwards [hout, hin, show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t h₀ h₁ ht0 r hr
    change g t + P t < r at hr
    by_cases ht : t ∈ I
    · have pt : P t = if t ≤ 0 then u else 0 := by
        simp [P, Set.indicator, ht.1, show t < 0 ↔ t ≤ 0 from
          ⟨le_of_lt, fun h => lt_of_le_of_ne h ht0⟩]
      filter_upwards [h₁ ht r (pt ▸ hr)] with i hi
      simpa [F, ht] using hi
    · have : P t = 0 := Set.indicator_of_notMem (fun e => ht
        ⟨e.1, e.2.trans_le (Nat.cast_nonneg _)⟩) _
      rw [this, add_zero] at hr
      exact Eventually.of_forall fun i => by simpa [F,ht] using (h₀ ht).trans hr.le
  · filter_upwards [hf] with i hi
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ I
      · simpa [F,ht] using hi _ (idx_lt (hn i) ht)
      · simp [F,ht]
  · intro r hr
    exact (hL r hr).mono fun i hi => hi.trans_eq (hF i).2.symm

end OAI.NumberTheory.BSD.C11.D.Surface
