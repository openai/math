module

public import OAI.NumberTheory.Langlands.Bose.Tray
public import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Langlands.Bose.Stage.LocalLabel
import OAI.NumberTheory.Langlands.Bose.Single.Row
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Zero-carry face gives truncated Bose lower bound -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

namespace Tray


variable {K : Type} [Field K] [Fintype K]

def dual (n : ℕ) (z : K) : K :=
  if n < Fintype.card K then -z^(Fintype.card K-1-n) else 0

theorem cutOK : CutOK K (Fintype.card K) := by
  obtain ⟨n, h, e⟩ := FiniteField.card K (ringChar K)
  exact CutOK.of_char ⟨_, _, h, inferInstance, e⟩

theorem dual_sum (n k : ℕ) (h : k ≤ n) :
    ∑ z : K, dual n z * z^k = if n < Fintype.card K ∧ n = k then 1 else 0 := by
  classical
  by_cases l : n < Fintype.card K
  · simp only [dual, ite_eq_left l, neg_mul, ← pow_add, Finset.sum_neg_distrib]
    rcases h.eq_or_lt with rfl|h
    · rw [Nat.sub_add_cancel (by omega), ite_eq_left ⟨l, rfl⟩]
      have eq (z : K) : z^(Fintype.card K-1) = 1 - if z = 0 then 1 else 0 := by
        split
        · have pos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
          subst z; simp [pos.ne']
        · rw [FiniteField.pow_card_sub_one_eq_one z ‹_›, sub_zero]
      simp [eq, Finset.sum_sub_distrib]
    · rw [FiniteField.sum_pow_lt_card_sub_one K _ (by omega), ite_eq_right (by omega), neg_zero]
  · simp [dual, l]

theorem finite_unit (τ : Tariff K) (z : K) : τ.abs z ≤ 1 := by
  by_contra! h
  have le := pow_lt_pow_right₀ h (show 1 < Fintype.card K from Fintype.one_lt_card)
  have pow (n : ℕ) : τ.abs (z^n) = τ.abs z ^ n := by cases τ <;> simp [Tariff.abs]
  rw [pow_one, ← pow, FiniteField.pow_card] at le
  exact lt_irrefl _ le

variable (σ : Stage Space K)

def root : Sheet Space (K → K) :=
  .mk (.single 0 (fun n : ℕ => -(n*(0/σ.b)))) dual

theorem root_under :
    Under σ.p (back K K) (root σ) (label 0 id) := by
  rw [← Sheet.map_id (label ..)]
  exact σ.from_label _ (AlgHom.id _ _) _ _ _ rfl dual
    (fun _ a b h => by rw [show a = b from h]) (by
      intro j z
      simpa [Tariff.charge_le_iff] using finite_unit σ.τ (dual j z))

open Single

private theorem root_sale (F : Fan Space) :
    sale σ (root σ * F.sheet σ.b id) =
      σ.p.total (format σ.b 0 F.e)
        (fun i => ∑ z : K, dual i.1 z * z^(∑ j, i.2 j)) := by
  simp only [sale_eq, root, Fan.sheet, tap, Sheet.prod_mk, Sheet.mk_mul, Sheet.map_mk, σ.sheet.cost_mk]
  congr 1
  ext
  simp [Finset.prod_pow_eq_pow_sum]

private theorem row_le (F : Fan Space) :
    σ.p.cost (row (Fintype.card K) σ.b 0 F.e) ≤
      sale σ (root σ * F.sheet σ.b id) := by
  let ψ (i : ℕ × (F.I → ℕ)) := ((∑ j, i.2 j : ℕ) : ℝ) - i.1
  have loc : (format σ.b 0 F.e).fmt.LocalSum ψ := by
    open Format.LocalSum in
    refine ((single _ (fun n : ℕ => -(n : ℝ))).prod
      (pi (fun i => single _ (fun n : ℕ => (n : ℝ))))).congr ?_
    intro; simp [ψ, finsum_eq_sum_of_fintype, sub_eq_add_neg, add_comm]
  rw [root_sale, row, σ.sheet.cost_mk]
  refine le_trans ?_ (σ.sheet.face_le _ _ loc 0 ?_)
  · apply le_of_eq; congr 1
    ext ⟨n, j⟩
    simp only [entry, Set.indicator, Set.mem_ofPred_eq, ψ, sub_eq_zero, Nat.cast_inj]
    by_cases h : ∑ i, j i = n
    · rw [ite_eq_left h, dual_sum _ _ h.le]
      simp [Fintype.card_ne_zero]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.2.symm)]
  · rintro ⟨n, j⟩ h
    simp only [ψ, sub_nonneg, Nat.cast_le]
    by_contra! l
    exact h ((dual_sum _ _ l.le).trans (ite_eq_right (fun e => l.ne e.2.symm)))

theorem digit_lower (hd : σ.Euclidean) {t} (ht : 0 ∈ t) {F : Fan Space}
    (h : F.prof 0 ≤ 0) (nn : 0 ≤ F.prof)
    (hi : Integrable F.prof (cutNu Space σ.b (Fintype.card K))) :
    ↑(∫ z, F.prof z ∂cutNu Space σ.b (Fintype.card K)) ≤
      sale σ (labels t id * F.sheet σ.b id) := by
  let μ := cutNu Space σ.b (Fintype.card K)
  let g (r : ℝ) z := max 0 (F.prof z - r)
  have lim : Tendsto (fun r => ∫ z, g r z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, F.prof z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun _ =>
        (continuous_const.max (F.pl.continuous.sub continuous_const)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (show 0 ≤ g r z from le_max_left ..)]
        exact max_le (nn z) (sub_le_self _ hr.le)
    · refine ae_of_all _ fun z => ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have ct : Continuous (fun r => g r z) := by unfold g; fun_prop
      simpa [g, max_eq_right (show 0 ≤ F.prof z from nn z)] using ct.tendsto 0
  refine le_of_tendsto (EReal.tendsto_coe.mpr lim) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let G := F.move (0, -r)
  have eq (z) : G.prof z = F.prof z - r := by simp [G, aff, sub_eq_add_neg]
  have low (i) : (G.e i).2 < (0 : AffineEnd Space).2 :=
    (Fan.fee_le (G.mem i)).trans_lt (by rw [eq]; change _ < 0; linarith)
  have plusEq : (plus 0 G.e).prof = g r := by
    ext z
    rw [Fan.prof_eq]
    unfold g
    rw [← eq, Fan.prof_eq]
    apply eq_of_forall_ge_iff
    intro
    rw [ciSup_le_iff (Set.finite_range _).bddAbove, max_le_iff,
      ciSup_le_iff (Set.finite_range _).bddAbove, show (0:ℝ) = aff 0 z by simp [aff]]
    exact Option.forall
  have price := row_formula _ 0 G.e σ cutOK hd low
  rw [plusEq] at price
  have az : aff (0 : AffineEnd Space) = 0 := by ext; simp [aff]
  simp only [az, Pi.zero_apply, sub_zero] at price
  change (↑(∫ z, g r z ∂μ) : EReal) ≤ _
  refine (price.symm.trans_le (row_le σ G)).trans ?_
  let H := Stage.readLaw hd (back K K)
  have le : Under σ.p (back K K) (label 0 id) (labels t id) :=
    (H.label_mem ht id).under (H.labels_del t id)
  have cv : Covers σ (back K K) (F.sheet σ.b id) id G :=
    Covers.self.mono (fun z => by rw [eq]; exact sub_le_self _ hr.le)
  exact (((root_under σ).trans le).mul (cv.free.under (F.del σ _ id))).le

end Tray
end OAI.NumberTheory.Langlands.Bose
