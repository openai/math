module

public import OAI.NumberTheory.Langlands.EchoScore
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-! Eventual-exact realization of score pair laws. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology
variable {I L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M] {l : Filter I} [CountableInterFilter l]

namespace Score

private abbrev lo (s : ℝ) := {q : ℚ // (q : ℝ) < s}

private theorem nonemptyLo (s : ℝ) : Nonempty (lo s) := by
  obtain ⟨r,h⟩ := exists_rat_lt s
  exact ⟨⟨r,h⟩⟩

open scoped RankMetric in
private theorem lim_pair (F G : Score L) (s t : ℝ) :
    Tendsto (fun x : lo s × lo t => rk (F.ge x.1.1 ⊓ G.ge x.2.1))
      (atTop ×ˢ atTop) (𝓝 (rk (F.ge s ⊓ G.ge t))) := by
  let := Ranked.metricSpace L
  have aux (F : Score L) (s : ℝ) :
      Tendsto (fun x : lo s => F.ge x.1) atTop (𝓝 (F.ge s)) := by
    rw [← F.ge_from_Q s]
    refine tendsto_atTop_iInf (fun a b h => F.ge_antitone ?_)
    exact_mod_cast (show (a : ℚ) ≤ b from h)
  have p : Tendsto (fun x : lo s × lo t => (F.ge x.1.1, G.ge x.2.1))
      (atTop ×ˢ atTop) (𝓝 (F.ge s, G.ge t)) :=
    ((aux F s).comp tendsto_fst).prodMk_nhds ((aux G t).comp tendsto_snd)
  exact ((continuous_rk.comp continuous_inf).tendsto (F.ge s, G.ge t)).comp p

theorem agree_pair_ranks (F G : Score L) (F' G' : Score M)
    (h : ∀ a b : ℚ, rk (F.ge a ⊓ G.ge b) = rk (F'.ge a ⊓ G'.ge b)) (s t : ℝ) :
    rk (F.ge s ⊓ G.ge t) = rk (F'.ge s ⊓ G'.ge t) := by
  have := nonemptyLo s
  have := nonemptyLo t
  have hp := lim_pair F G s t
  simp_rw [h] at hp
  exact tendsto_nhds_unique hp (lim_pair F' G' s t)

end Score

namespace RankEcho
variable (e : RankEcho l L M)

theorem score_pair_ranks (F G : Score L) :
    ∀ᶠ i in l, ∀ s t, rk ((e.score F i).ge s ⊓ (e.score G i).ge t) =
      rk (F.ge s ⊓ G.ge t) := by
  have h (s t : ℝ) : ∀ᶠ i in l, rk ((e.score F i).ge s ⊓ (e.score G i).ge t) =
      rk (F.ge s ⊓ G.ge t) := by
    filter_upwards [e.score_ge F s, e.score_ge G t, e.inf (F.ge s) (G.ge t),
      e.rank (F.ge s ⊓ G.ge t)] with i h₁ h₂ h₃ h₄
    rw [h₁,h₂, ← h₃, h₄]
  filter_upwards [eventually_countable_forall.mpr (fun a : ℚ =>
    eventually_countable_forall.mpr (fun b : ℚ => h a b))] with i hi
  exact Score.agree_pair_ranks _ _ _ _ hi

theorem score_law (F : Score L) :
    ∀ᶠ i in l, (e.score F i).law = F.law := by
  filter_upwards [e.score_pair_ranks F F] with i hi
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [F.isLaw.2]
  simpa using (hi t t).symm

theorem score_pairLaw (F G : Score L) :
    ∀ᶠ i in l, (e.score F i).pairLaw (e.score G i) = F.pairLaw G := by
  filter_upwards [e.score_pair_ranks F G] with i hi
  exact Score.pairLaw_unique _ _ ⟨inferInstance, fun s t =>
    ((F.isPairLaw G).2 s t).trans (hi s t).symm⟩

end RankEcho
end OAI.NumberTheory.Langlands
