module

public import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
public import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Pair sum criterion for splitting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore
open Score MeasureTheory Filter RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

variable (P : Biscore L)

theorem splits_iff_slice (x : L) :
    P.Splits x ↔ P.pos.slice (bot_le (a := x)) + P.neg.slice bot_le = 0 := by
  constructor
  · intro h
    apply opp_of_cuts
    intro t
    rw [ge_slice, gt_slice]
    constructor
    · rw [disjoint_iff]
      ext
      simp only [RankIcc.val_inf, RankIcc.val_cut, sup_bot_eq, RankIcc.val_bot]
      rw [inf_inf_inf_comm, (P.isCompl t).inf_eq_bot, bot_inf_eq]
    · rw [codisjoint_iff]
      ext
      simp only [RankIcc.val_sup, RankIcc.val_cut, sup_bot_eq, RankIcc.val_top]
      simpa only [inf_comm x] using h t
  · intro he t
    have c := (isCompl ⟨_,_,he⟩ t).sup_eq_top
    simp only [ge_slice, gt_slice] at c
    simpa [inf_comm x] using congrArg RankIcc.val c

variable {P}

theorem pair_ind_sum_nonpos (hp : P.pos.L1) (hn : P.neg.L1) (x : L) :
    P.pos.pair (ind x) + P.neg.pair (ind x) ≤ 0 := by
  simpa [P.opp] using pair_ind_add_le hp hn x

theorem splits_iff_pair_ind (hp : P.pos.L1) (hn : P.neg.L1) (x : L) :
    P.Splits x ↔ P.pos.pair (ind x) + P.neg.pair (ind x) = 0 := by
  have slice_sum : (P.pos + P.neg).slice (bot_le (a := x)) = 0 := by
    rw [P.opp, zero_def, zero_def]
    apply Score.ext
    funext t
    rw [ge_slice, ge_constant, ge_constant]
    split <;> ext <;> simp
  rw [P.splits_iff_slice, ← slice_sum, pair_ind_eq_mean, pair_ind_eq_mean,
    ← mean_add (hp.slice _) (hn.slice _)]
  constructor
  · intro h
    rw [h, slice_sum, mean_zero]
  · intro h
    apply eq_of_le_of_mean_ge ((hp.slice _).add (hn.slice _))
      ((hp.add hn).slice _) (add_slice_le_slice_add _ _ _)
    rw [slice_sum, mean_zero, h]

theorem respects_of_ae {F : Score L} (h : ∀ᵐ t, P.Splits (F.ge t)) : P.Respects F := by
  intro t
  let S := {s | s < t ∧ P.Splits (F.ge s)}
  have e : F.ge t = ⨅ s : S, F.ge s := by
    apply le_antisymm (le_iInf fun s => F.ge_antitone s.property.1.le)
    rw [F.ge_eq]
    apply le_iInf₂
    intro s hs
    have hfreq : ∃ᵐ u, s < u ∧ u < t :=
      frequently_ae_iff.mpr (show volume (Set.Ioo s t) ≠ 0 by
        rw [Real.volume_Ioo]
        positivity)
    obtain ⟨u, ⟨hu, hu'⟩, hsu⟩ := (hfreq.and_eventually h).exists
    exact iInf_le_of_le (⟨u, hu', hsu⟩ : S) (F.ge_antitone hu.le)
  rw [e]
  exact splits_iInf fun s => s.property.2

theorem sum_pair_nonpos {F : Score L} (hp : P.pos.L2) (hn : P.neg.L2) (hf : F.L2) :
    P.pos.pair F + P.neg.pair F ≤ 0 := by
  simpa [P.opp] using pair_add_le hp hn hf

/-- Equality in the opposition inequality is equivalent to splitting. -/
theorem respects_iff_pair {F : Score L} (hp : P.pos.L2) (hn : P.neg.L2) (hf : F.L2) :
    P.Respects F ↔ P.pos.pair F + P.neg.pair F = 0 := by
  obtain ⟨ip, ep⟩ := hp.pair_by_layer hf
  obtain ⟨ineg, en⟩ := hn.pair_by_layer hf
  let g := fun t => -(P.pos.pairLayer F t + P.neg.pairLayer F t)
  have gi : Integrable g := (ip.add ineg).neg

  have ge (t) : g t = -(P.pos.pair (ind (F.ge t)) + P.neg.pair (ind (F.ge t))) := by
    unfold g pairLayer
    rw [sub_add_sub_comm, ite_add_ite, ← mean_add hp.l1 hn.l1, P.opp, mean_zero]
    simp
  have gp (t) : 0 ≤ g t := by
    rw [ge]
    exact neg_nonneg.mpr (pair_ind_sum_nonpos hp.l1 hn.l1 _)
  have ge0 (t) : g t = 0 ↔ P.Splits (F.ge t) := by
    rw [ge, neg_eq_zero]
    exact (splits_iff_pair_ind hp.l1 hn.l1 _).symm
  rw [ep, en, ← integral_add ip ineg, ← neg_eq_zero, ← integral_neg,
    integral_eq_zero_iff_of_nonneg_ae (.of_forall gp) gi]
  constructor
  · intro h
    exact .of_forall fun t => (ge0 t).mpr (h t)
  · intro h
    exact respects_of_ae (h.mono fun t => (ge0 t).mp)

end Biscore

end OAI.NumberTheory.Langlands
