module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Common noise pool and offset selection (Ri6.2 / Ip1.3)

We close the echo-cylinder equations before deciding where to trace to equip
the two decks. The cylinder solution, which depends on the noise, determines
a good-trace condition on the seam offset. However, later high-probability
events may depend on a *fixed* offset. The selection lemma here exploits
that good traces are abundant on a fine enough finite grid (`Majority`).
As in Ip1.3 there is no need to control the grid cardinality or require any
measurability of constructions. The precondition ("ticket") under which we
use offset-dependent events should nonetheless be internal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter MeasureTheory

section

variable [Freq]

/-- Labels for independent real standard normals. First tag `false` for cylinder,
`true` for fresh waves. -/
abbrev NoiseSlot : Hy Type := Bool × Fin (⌈Freq.N ^ 12⌉₊ + 1)

abbrev Dice : Hy Type := NoiseSlot → ℝ

/-- High probability for the render (assembly doesn't need tail rates). -/
abbrev odds : Filter (Family Dice) := gauss NoiseSlot 1

theorem noise_card :
    Ev ((Fintype.card NoiseSlot : ℝ) ≤ 3 * Freq.N ^ 12) := by
  filter_upwards [Freq.huge.const_lt 4] with i hi
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have h : 4 ≤ Freq.N ^ 12 :=
    hi.le.trans (le_self_pow₀ (by linarith only [hi]) (by decide))
  linarith only [h, Nat.ceil_lt_add_one (show 0 ≤ Freq.N ^ 12 by positivity)]

end

/-- At least half of a finite set. -/
def Majority {I : Type*} (s : Finset I) (p : I → Prop) : Prop :=
  s.card / (2 : ℝ) ≤ ∑ i ∈ s, ({j | p j} : Set I).indicator 1 i

section

variable {I : Type*} {s : Finset I} {p : I → Prop}

theorem majority_iff [DecidablePred p] :
    Majority s p ↔ s.card ≤ 2 * (s.filter p).card := by
  have h (i) : (({j | p j} : Set I).indicator 1 i : ℝ) = if p i then 1 else 0 := by
    split
    · exact Set.indicator_of_mem (Set.mem_ofPred.mpr ‹_›) _
    · exact Set.indicator_of_notMem (mt Set.mem_ofPred.mp ‹_›) _
  simp only [Majority, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [div_le_iff₀ zero_lt_two, mul_comm]
  norm_cast

theorem Majority.bound (hp : Majority s p) {f : I → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, p i → 1 ≤ f i) :
    s.card / (2 : ℝ) ≤ ∑ i ∈ s, f i := by
  refine hp.trans (Finset.sum_le_sum fun i hi => ?_)
  by_cases he : i ∈ {j | p j}
  · rw [Set.indicator_of_mem he]; exact h i hi he
  · rw [Set.indicator_of_notMem he]; exact hn i hi

theorem Majority.mono (hp : Majority s p) {q : I → Prop}
    (h : ∀ i ∈ s, p i → q i) : Majority s q :=
  hp.bound (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    fun i hi e => (Set.indicator_of_mem (Set.mem_ofPred.mpr (h i hi e)) (fun _ => (1 : ℝ))).ge

/-- Easy ticket check using a nonnegative control function on the offsets. -/
theorem majority_of_sum_le (f : I → ℝ) (hn : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i < 1 → p i)
    (hsmall : ∑ i ∈ s, f i ≤ s.card / (2 : ℝ)) :
    Majority s p := by
  have hle i (hi : i ∈ s) :
      1 - f i ≤ ({j | p j} : Set I).indicator 1 i := by
    by_cases he : i ∈ ({j | p j} : Set I)
    · rw [Set.indicator_of_mem he]
      exact sub_le_self _ (hn _ hi)
    rw [Set.indicator_of_notMem he]
    exact sub_nonpos.mpr (not_lt.mp (fun hl => he (h _ hi hl)))
  refine le_trans ?_ (Finset.sum_le_sum hle)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith only [hsmall]

private theorem exists_half {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hs : s.Nonempty) (B : I → Set X)
    (h : ∀ x, Majority s (fun i => x ∈ B i)) :
    ∃ i ∈ s, 1 / 2 ≤ μ.real (B i) := by
  let f (i : I) : X → ℝ := (toMeasurable μ (B i)).indicator 1
  have hf i (_ : i ∈ s) : Integrable (f i) μ :=
    (integrable_const _).indicator (measurableSet_toMeasurable ..)
  have hi i : ∫ x, f i x ∂μ = μ.real (B i) := by
    dsimp only [f]
    rw [integral_indicator_one (measurableSet_toMeasurable ..)]
    exact congrArg ENNReal.toReal (measure_toMeasurable _)
  have hpoint (x : X) : s.card / (2 : ℝ) ≤ ∑ i ∈ s, f i x :=
    (h x).bound (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun i _ e => (Set.indicator_of_mem (subset_toMeasurable μ (B i) e) (fun _ => (1 : ℝ))).ge
  have av := integral_mono (integrable_const _) (integrable_finsetSum s hf) hpoint
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ hf] at av
  apply s.exists_le_of_sum_le hs
  simpa only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, hi] using av

theorem majority_of_forall (h : ∀ i ∈ s, p i) : Majority s p := by
  classical
  rw [majority_iff, Finset.filter_true_of_mem h]
  exact Nat.le_mul_of_pos_left _ (by decide)

private theorem majority_occurs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hs : s.Nonempty) (B : I → Set X) {G : Set X}
    (hg : μ.real Gᶜ < 1 / 4)
    (h : ∀ x ∈ G, Majority s (fun i => x ∈ B i)) :
    ∃ i ∈ s, 1 / 4 < μ.real (B i) := by
  classical
  have h' (x : X) : Majority s (fun i => x ∈ B i ∪ Gᶜ) :=
    if hx : x ∈ G then (h x hx).mono fun _ _ => Or.inl
    else majority_of_forall fun _ _ => Or.inr hx
  obtain ⟨i, hi, hB⟩ := exists_half μ hs _ h'
  refine ⟨i, hi, ?_⟩
  have hb : 1 / 2 ≤ μ.real (B i) + μ.real Gᶜ := hB.trans (measureReal_union_le _ _)
  linarith only [hg, hb]

private theorem failure_lt {K : Type} [Fintype K] {D : ℝ} {G : Set (K → ℝ)}
    (h : GaussGood D 4 G) :
    (gaussLaw K).real Gᶜ < 1 / 4 := by
  refine h.trans_lt ?_
  rw [Real.exp_neg, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  norm_num
  linarith only [le_max_left 1 D]

end

/-- Offset selection. If the internal ticket is valid on at least half
of some grid with high probability, there's a *fixed* offset where it is
valid frequently. Thus one can also impose any high-probability event
tailored to that offset. -/
theorem exists_frequently_of_majority {I : Type*} {s : Hy (Finset I)}
    {K : Hy Type} [∀ [UIdx], Fintype K] {D : Hy ℝ}
    (hs : Ev s.Nonempty) (ticket : Family (I → (K → ℝ) → Prop))
    (h : ∀ᶠ (ω : Family (K → ℝ)) in gauss K D, Ev (Majority s fun i => ticket i ω)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ ∃ᶠ (ω : Family (K → ℝ)) in gauss K D, Ev (ticket i ω) := by
  obtain ⟨G, hG, good⟩ := h 4
  have enough : Ev (∀ ω ∈ G, Majority s fun i => ticket i ω) :=
    ev_forall'.mpr fun ω => ev_imp.mpr (good ω)
  have hi : Ev (∃ i ∈ s, 1 / 4 < (gaussLaw K).real {ω | ticket i ω}) := by
    filter_upwards [enough, hG, hs] with _ he hg hn
    exact majority_occurs _ hn _ (failure_lt hg) he
  obtain ⟨i, hi⟩ := ev_exists.mp hi
  refine ⟨i, hi.mono And.left, ?_⟩
  intro hf
  obtain ⟨S, hS, bad⟩ := hf 4
  have hoff : Ev (∀ ω ∈ S, ¬ ticket i ω) :=
    ev_forall'.mpr fun ω => ev_imp.mpr fun hw => ev_not.mpr (bad ω hw)
  have he : Ev False := by
    filter_upwards [hS, hi, hoff] with _ hS hi hoff
    have inc : {ω | ticket i ω} ⊆ Sᶜ :=
      fun ω he him => hoff ω him he
    exact lt_asymm hi.2 ((measureReal_mono inc).trans_lt (failure_lt hS))
  exact ev_const.mp he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
