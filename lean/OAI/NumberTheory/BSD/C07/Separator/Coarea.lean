module

public import OAI.NumberTheory.BSD.C07.Separator.Bill
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OAI.NumberTheory.BSD.Separator
open MeasureTheory Filter Set
open scoped ENNReal

variable {Ω : Type*} {c : Set Ω → ℝ≥0∞}

private theorem telescope (a b d : ℕ → ℝ≥0∞)
    (h : ∀ k, a k + d (k+1) ≤ b k + d k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k + d n ≤ ∑ k ∈ Finset.range n, b k + d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    grw [h n, add_left_comm, ih]
    exact le_of_eq (by ac_rfl)

private theorem insert_event (hs : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (S : Set Ω) (f : Ω → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, c {x | k < S.indicator 1 x + f x} ≤
      ∑ k ∈ Finset.range n, c {x | k < f x} + c S := by
  let t k := {x | k < f x}
  let d k := {x | k ≤ f x} ∩ S
  have d0 : d 0 = S := by simp [d]
  conv_rhs => rw [← d0]
  refine (le_self_add.trans (telescope _ (c ∘ t) (c ∘ d) ?_ n))
  intro k
  have u : {x | k < S.indicator 1 x + f x} = t k ∪ d k := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, t, d]
    omega
  have i : t k ∩ d k = d (k+1) := by
    ext x
    simp only [t, d, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, (show k < _ from h.1).le, h.2⟩⟩
  simpa only [u, Function.comp_apply, i] using hs (t k) (d k)

variable {ι : Type*}

public theorem sort (hz : c ∅ = 0)
    (hs : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (s : Finset ι) (S : ι → Set Ω) :
    ∑' k : ℕ, c {x | k < ∑ i ∈ s, (S i).indicator 1 x} ≤ ∑ i ∈ s, c (S i) := by
  classical
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    refine (insert_event hs _ _ _).trans ?_
    exact (add_le_add ih le_rfl).trans_eq (add_comm ..)

/-- A discrete coarea bound. -/
public theorem coarea_bill (hz : c ∅ = 0)
    (hs : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (s : Finset ι) (S : ι → Set Ω) {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    Bill (volume.restrict (Ioo a b))
      (fun t => c {x | t < (∑ i ∈ s, (S i).indicator 1 x : ℝ) * d})
      (ENNReal.ofReal d * ∑ i ∈ s, c (S i)) := by
  let f (x : Ω) : ℕ := ∑ i ∈ s, (S i).indicator 1 x
  have hf x : (f x : ℝ) = ∑ i ∈ s, (S i).indicator 1 x := by
    unfold f
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ S i <;> simp [h]
  let g (k : ℕ) := (Ico (k * d) ((k+1)*d)).indicator (fun _ => c {x | k < f x})
  have gm k : AEMeasurable (g k) (volume.restrict (Ioo a b)) :=
    (measurable_const.indicator measurableSet_Ico).aemeasurable
  refine ⟨fun t => ∑' k, g k t, ?_, AEMeasurable.tsum gm, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine le_trans ?_ (ENNReal.le_tsum ⌊t/d⌋₊)
    have htd : 0 ≤ t/d := div_nonneg (ha.trans ht.1.le) hd.le
    have ht' : t ∈ Ico (⌊t/d⌋₊ * d) ((⌊t/d⌋₊+1)*d) :=
      ⟨(le_div_iff₀ hd).mp (Nat.floor_le htd),
        (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
    simp [g, ht', Nat.floor_lt htd, div_lt_iff₀ hd, hf]
  · rw [lintegral_tsum gm]
    suffices (∑' k, ∫⁻ t in Ioo a b, g k t) ≤
        ENNReal.ofReal d * ∑' k, c {x | k < f x} from
      this.trans (mul_le_mul_right (sort hz hs s S) _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, mul_comm]
    grw [Measure.restrict_apply_le, Real.volume_Ico]
    simp [add_mul]

end OAI.NumberTheory.BSD.Separator
