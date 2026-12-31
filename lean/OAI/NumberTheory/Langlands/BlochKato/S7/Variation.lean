module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.BlochKato.S7.Repacks
import OAI.NumberTheory.Langlands.FlagChain.FuelReward

/-!
# Raw fuel is supremum of quadratic rewards, even when infinite
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d : L → ℝ} {X Y : Score2 L}

private def pulse (d : L → ℝ) (X : Score2 L) (t : ℝ) : ℝ :=
  d (X.ge t) - t * rk (X.ge t) - if t ≤ 0 then d ⊤ - t * rk (⊤ : L) else 0

variable (h : GoodRaw p d)
include h

private theorem pulse_data (hx : Test p X) (hb : Retains d X ⊥) (ht : Retains d X ⊤) :
    Measurable (pulse d X) ∧
      ((2 * ∫⁻ t, ENNReal.ofReal (pulse d X t) : ℝ≥0∞) : EReal) =
      ↑(2 * wage d X - dist X 0 ^ 2 : ℝ) := by
  have nn (t : ℝ) : 0 ≤ pulse d X t := by
    rw [pulse,sub_nonneg]
    split
    · exact ht t
    · simpa [h.zero] using hb t
  obtain ⟨n,C,s,_,hs,rfl⟩ := hx.exists_chain
  have eq : pulse d (C.point s) = C.pulses d s := by
    funext t
    obtain ⟨k,hk⟩ := FlagChain.exists_cross hs.antitone t
    rw [pulse, C.pulses_cross d hk, C.ge_point, FlagChain.index_eq hk]
    simp [h.zero]
  rw [eq] at nn ⊢
  refine ⟨C.measurable_pulses d s, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (C.integrable_pulses d s) (Eventually.of_forall nn),
    EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg nn),
    wage_point _ _ hs.antitone, ← normSq_eq _ hs.antitone]
  change _ = (C.reward d s : EReal)
  rw [← C.integral_pulses, EReal.coe_mul]
  simp [← one_add_one_eq_two, EReal.coe_ennreal_add,EReal.coe_add]

omit [CutOK L] in
private theorem dense_cuts :
    ∃ x : ℕ → L, (∀ n, p (x n)) ∧ ∀ t z : ℝ,
      (∀ n, d (x n) - t * rk (x n) ≤ z) → rawProfit p d t ≤ z := by
  let f (x : Subtype p) := (d x, rk x.val)
  have : Nonempty (range f) := ⟨⟨_,mem_range_self (⟨⊥, h.bot⟩ : Subtype p)⟩⟩
  let v := TopologicalSpace.denseSeq (range f)
  choose x eq using (fun n => (v n).property)
  refine ⟨fun n => x n, fun n => (x n).property, fun t z up =>
    h.toIsRaw.profit_le fun a ha => ?_⟩
  suffices ∀ w : range f, w.val.1 - t * w.val.2 ≤ z from
    this ⟨_,mem_range_self (⟨a,ha⟩ : Subtype p)⟩
  intro w
  have hd : DenseRange v := TopologicalSpace.denseRange_denseSeq _
  induction w using hd.induction_on with
  | hp => exact isClosed_le (by fun_prop) continuous_const
  | ih n => rw [← eq n]; exact up n

private theorem stairs :
    ∃ X : ℕ → Score2 L,
      (∀ n, Test p (X n) ∧ Retains d (X n) ⊥ ∧ Retains d (X n) ⊤) ∧
      (∀ n t, pulse d (X n) t ≤ pulse d (X (n+1)) t) ∧
      ∀ t z, (∀ n, pulse d (X n) t ≤ z) → fuelKernel p d t ≤ z := by
  obtain ⟨x,hx,dense⟩ := dense_cuts h
  choose Z pZ bZ tZ hit carry using fun n (Y : {Y // Test p Y}) =>
    repack h Y.property (hx n)
  let Y : ℕ → {Y // Test p Y} := Nat.rec ⟨_,test_ind h h.bot⟩ (fun n Y => ⟨_,pZ n Y⟩)
  let X n := (Y (n+1)).val
  refine ⟨X, fun n => ⟨pZ n (Y n),bZ n (Y n),tZ n (Y n)⟩, ?_, ?_⟩
  · intro n t
    exact sub_le_sub (carry (n+1) (Y (n+1)) t t) le_rfl
  · intro t z up
    apply sub_le_iff_le_add.mpr
    exact dense t _ (fun n => (hit n (Y n) t).trans (sub_le_iff_le_add.mp (up n)))

theorem fuel_le {c : EReal}
    (hc : ∀ X, Test p X → ↑(2 * wage d X - dist X 0 ^ 2 : ℝ) ≤ c) :
    (fuel p d : EReal) ≤ c := by
  obtain ⟨X,hx,mono,cov⟩ := stairs h
  let f n t := ENNReal.ofReal (pulse d (X n) t)
  have data n := pulse_data h (hx n).1 (hx n).2.1 (hx n).2.2
  have lt n : ((2 * ∫⁻ t, f n t : ℝ≥0∞) : EReal) ≤ c :=
    (data n).2.le.trans (hc _ (hx n).1)
  have nn := le_trans (EReal.coe_ennreal_nonneg _) (lt 0)
  rw [← EReal.coe_toENNReal nn,EReal.coe_ennreal_le_coe_ennreal_iff]
  calc
    _ ≤ 2 * ∫⁻ t, ⨆ n, f n t := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro t
      dsimp only
      by_cases h : (⨆ n, f n t) = ⊤
      · rw [h]; exact le_top
      rw [ENNReal.ofReal_le_iff_le_toReal h]
      exact cov _ _ (fun n => (ENNReal.ofReal_le_iff_le_toReal h).mp (le_iSup (fun i => f i t) n))
    _ ≤ _ := by
      rw [lintegral_iSup (fun n => (data n).1.ennreal_ofReal)
        (monotone_nat_of_le_succ (fun n t => ENNReal.ofReal_le_ofReal (mono n t))),
        ENNReal.mul_iSup]
      apply iSup_le
      intro n
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff,EReal.coe_toENNReal nn]
      exact lt n

theorem variational :
    (fuel p d : EReal) = ⨆ X, ⨆ (_ : Test p X), ↑(2 * wage d X - dist X 0 ^ 2 : ℝ) :=
  le_antisymm (fuel_le h fun X hx => le_iSup₂_of_le X hx le_rfl)
    (iSup₂_le fun _ => reward_le h.toIsRaw)

end OAI.NumberTheory.Langlands.BlochKato.S7
