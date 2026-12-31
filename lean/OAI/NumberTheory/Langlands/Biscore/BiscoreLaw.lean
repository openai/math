module

public import OAI.NumberTheory.Langlands.Biscore.BiscoreOps
public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Law of an opposite
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore
open MeasureTheory Filter

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (P : Biscore L)
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

theorem neg_ae {G : Grid Ω L} {f g : Ω → ℝ}
    (p : G.Realizes P.pos f) (n : G.Realizes P.neg g) :
    g =ᵐ[G.law] (fun x => -f x) := by
  filter_upwards [((p.add n).eq_iff G.realizes_zero).mp P.opp] with _ h
  exact (neg_eq_of_add_eq_zero_right h).symm

theorem neg_law : P.neg.law = P.pos.law.map (fun x => -x) := by
  have p := P.pos.realizes_fst P.neg
  have n := P.pos.realizes_snd P.neg
  rw [p.law, n.law, Measure.map_map measurable_neg measurable_fst]
  exact Measure.map_congr (P.neg_ae p n)

theorem neg_L1 (h : P.pos.L1) : P.neg.L1 :=
  have p := P.pos.realizes_fst P.neg
  have n := P.pos.realizes_snd P.neg
  n.l1_iff.mpr (((p.l1_iff).mp h).neg.congr (P.neg_ae p n).symm)

theorem neg_L2 (h : P.pos.L2) : P.neg.L2 := by
  have p := P.pos.realizes_fst P.neg
  have n := P.pos.realizes_snd P.neg
  refine n.l2_iff.mpr (((p.l2_iff).mp h).congr ?_)
  filter_upwards [P.neg_ae p n] with x he
  rw [show x.2 = -x.1 from he, neg_sq]

end Biscore

end OAI.NumberTheory.Langlands
