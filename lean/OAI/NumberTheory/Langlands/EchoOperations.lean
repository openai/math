module

public import OAI.NumberTheory.Langlands.EchoScore

/-! Exact realization of sums of scores. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

variable {I L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M] {l : Filter I} [CountableInterFilter l]

theorem Score.gt_add_from_Q (F G : Score L) (t : ℝ) :
    (F + G).gt t = ⨆ p : {p : ℚ × ℚ // t < (p.1 : ℝ) + p.2},
      F.ge p.1.1 ⊓ G.ge p.1.2 := by
  rw [Score.gt_add]
  refine le_antisymm (iSup₂_le (fun p hp => ?_)) (iSup_le (fun p => ?_))
  · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hp)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn
      (sub_lt_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp ha))
    exact le_iSup_of_le ⟨(a,b), sub_lt_iff_lt_add'.mp hb⟩
      (inf_le_inf (F.ge_antitone ha'.le) (G.ge_antitone hb'.le))
  · exact le_iSup₂_of_le (p.val.1,p.val.2) p.2 le_rfl

namespace RankEcho
variable (e : RankEcho l L M)

theorem score_add (F G : Score L) :
    ∀ᶠ i in l, e.score (F + G) i = e.score F i + e.score G i := by
  apply e.score_eq_gt (F + G) (fun i => e.score F i + e.score G i)
  intro t

  filter_upwards [eventually_countable_forall.mpr (fun q : ℚ => e.score_ge F q),
    eventually_countable_forall.mpr (fun q : ℚ => e.score_ge G q),
    eventually_countable_forall.mpr (fun p : ℚ × ℚ => e.inf (F.ge p.1) (G.ge p.2)),
    e.iSup (fun p : {p : ℚ × ℚ // t < (p.1 : ℝ) + p.2} =>
      F.ge p.val.1 ⊓ G.ge p.val.2)]
    with i hf hg meet eq
  rw [Score.gt_add_from_Q, Score.gt_add_from_Q, eq]
  refine iSup_congr (fun p => ?_)
  rw [hf, hg, meet]

theorem score_sup (F G : Score L) :
    ∀ᶠ i in l, e.score (F ⊔ G) i = e.score F i ⊔ e.score G i := by
  apply e.score_eq (F ⊔ G) (fun i => e.score F i ⊔ e.score G i)
  intro t
  filter_upwards [e.score_ge F t, e.score_ge G t, e.sup (F.ge t) (G.ge t)] with i hf hg hj
  rw [Score.ge_sup, Score.ge_sup, hf, hg, hj]

theorem score_inf (F G : Score L) :
    ∀ᶠ i in l, e.score (F ⊓ G) i = e.score F i ⊓ e.score G i := by
  apply e.score_eq (F ⊓ G) (fun i => e.score F i ⊓ e.score G i)
  intro t
  filter_upwards [e.score_ge F t, e.score_ge G t, e.inf (F.ge t) (G.ge t)] with i hf hg hj
  rw [Score.ge_inf, Score.ge_inf, hf, hg, hj]

end RankEcho
end OAI.NumberTheory.Langlands
