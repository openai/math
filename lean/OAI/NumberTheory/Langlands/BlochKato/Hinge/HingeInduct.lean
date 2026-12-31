module

public import OAI.NumberTheory.Langlands.BinStep
public import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Generation by hinges

To recognize properties of rays with scored flags, one can start
with indicator rays and paste the negative and positive parts of
a step flag at a breakpoint, then take closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Hinge

open Set Filter Score2
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

omit [CutOK L] in
private theorem last {x : Score2 L} {a : L} (ha : a ≠ ⊥) (hx : ∃ t, a ≤ x.ge t) :
    ∃ b : ℝ, ∀ t, a ≤ x.ge t ↔ t ≤ b := by
  let s := {t | a ≤ x.ge t}
  have h : BddAbove s := by
    have : ∃ u, ¬a ≤ x.ge u := by
      by_contra! h
      have z := le_iInf h
      simp [ha] at z
    obtain ⟨u,h⟩ := this
    exact ⟨u, fun _ k => not_lt.mp fun lt => h (le_trans k (x.ge_antitone lt.le))⟩
  refine ⟨sSup s, fun t => ⟨fun p => le_csSup h p, fun ht => ?_⟩⟩
  rw [x.ge_eq t]
  refine le_iInf fun u => le_iInf fun hu => ?_
  obtain ⟨v,hv,lt⟩ := exists_lt_of_lt_csSup (s := s) hx (lt_of_lt_of_le hu ht)
  exact le_trans hv (x.ge_antitone lt.le)

private theorem peel {x : Score2 L} (hx : x.FiniteStep)
    (h : ¬∃ t, x = constant t) :
    ∃ d s : ℝ, 0 < s ∧
      (∃ a, x.addConst (-d) ⊓ 0 = ((ind a).scale s).addConst (-s)) ∧
      range (((x.addConst (-d) ⊔ 0).scale 2).ge) ⊂ range x.ge := by
  rcases subsingleton_or_nontrivial L with l|l
  · exact False.elim (h ⟨0,Score2.ext (funext fun _ => Subsingleton.elim _ _)⟩)
  obtain ⟨u,_,hu,_⟩ := hx.bounded
  obtain ⟨b,hb⟩ := last (x := x) top_ne_bot ⟨u, by simpa [x.ge_eq_top]⟩
  simp only [top_le_iff] at hb
  have has : ∃ t, x.ge t ≠ ⊤ ∧ x.ge t ≠ ⊥ := by
    by_contra! hh
    refine h ⟨b, Score2.ext (funext fun t => ?_)⟩
    rw [toScore_constant, Score.ge_constant]
    split
    · exact (hb _).mpr ‹_›
    · exact hh _ (mt (hb _).mp ‹_›)
  let S := {a | a ∈ range x.ge ∧ a ≠ ⊤ ∧ a ≠ ⊥}
  have fin : S.Finite := Set.Finite.subset hx (fun _ k => k.1)
  have sne : S.Nonempty := by
    obtain ⟨t,h⟩ := has
    exact ⟨_,mem_range_self t,h⟩
  obtain ⟨a,⟨⟨t,ht⟩,top,bot⟩,ma⟩ := fin.exists_maximalFor id S sne
  obtain ⟨d,hd⟩ := last (x := x) bot ⟨t,ht.ge⟩
  have lt : b < t := lt_of_not_ge fun e => top (ht ▸ (hb _).mpr e)
  have pos := sub_pos.mpr (lt.trans_le ((hd _).mp ht.ge))
  refine ⟨d,d-b,pos,⟨a,Score2.ext (funext fun z => ?_)⟩,?_,?_⟩
  · simp only [toScore_inf, Score.ge_inf, toScore_addConst, Score.ge_addConst, toScore_zero,
      Score.zero_def, Score.ge_constant, toScore_scale, Score.ge_scale _ pos, toScore_ind,
      Score.ge_ind, div_le_iff₀ pos]
    split
    · rw [inf_top_eq]
      split
      · exact (hb _).mpr (by linarith)
      rw [ite_eq_left (by linarith)]
      have le := (hd (z - -d)).mpr (by linarith)
      exact le_antisymm (ma ⟨mem_range_self _,mt (hb _).mp (by linarith),
        ne_bot_of_le_ne_bot bot le⟩ le) le
    · rw [inf_bot_eq, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rintro _ ⟨z,rfl⟩
    simp [Score.ge_scale _ (by norm_num : (0:ℝ)<2), Score.zero_def]
    split
    · rw [sup_top_eq]; exact ⟨b,(hb _).mpr le_rfl⟩
    · rw [sup_bot_eq]; exact ⟨_,rfl⟩
  · intro hsub
    obtain ⟨z,hz⟩ := hsub ⟨t,ht⟩
    simp [Score.ge_scale _ (by norm_num : (0:ℝ)<2), Score.zero_def] at hz
    split at hz
    · rw [sup_top_eq] at hz; exact top hz.symm
    · rw [sup_bot_eq] at hz
      have := (hd _).mp hz.ge
      linarith

theorem induction (P : Score2 L → Prop)
    (const : ∀ t, P (constant t))
    (indicate : ∀ a t, 0 < t → P ((ind a).scale t))
    (shift : ∀ x, P x → ∀ t, P (x.addConst t))
    (hinge : ∀ x : Score2 L, P ((x ⊓ 0).scale 2) → P ((x ⊔ 0).scale 2) → P x)
    (closed : IsClosed {x | P x})
    (x : Score2 L) : P x := by
  suffices step : ∀ y : Score2 L, y.FiniteStep → P y from
    closed.mem_of_tendsto x.tendsto_binApprox (Eventually.of_forall
      fun n => step _ (x.finiteStep_binStep n))
  intro y
  induction n : (range y.ge).ncard using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    intro fin
    by_cases c : ∃ t, y = constant t
    · obtain ⟨_,rfl⟩ := c; exact const _
    obtain ⟨d,s,hs,⟨a,e⟩,sub⟩ := peel fin c
    have low : P ((y.addConst (-d) ⊓ 0).scale 2) := by
      rw [e]
      have eq : (((ind a).scale s).addConst (-s)).scale 2 =
          ((ind a).scale (2*s)).addConst (-(2*s)) := by
        apply Score2.ext
        funext t
        simp only [toScore_scale, toScore_addConst, Score.ge_scale _ hs,
          Score.ge_scale _ (show (0:ℝ)<2 by norm_num), Score.ge_addConst,
          Score.ge_scale _ (show 0 < 2*s by positivity)]
        congr 1; field_simp
      rw [eq]
      exact shift _ (indicate _ _ (by positivity)) _
    have high : P ((y.addConst (-d) ⊔ 0).scale 2) :=
      ih _ (by simpa only [n] using ncard_lt_ncard sub fin) _ rfl (Set.Finite.subset fin sub.1)
    have eq : (y.addConst (-d)).addConst d = y :=
      Score2.ext (funext fun t => by simp)
    exact eq ▸ shift _ (hinge _ low high) d

end Hinge
end OAI.NumberTheory.Langlands.BlochKato
