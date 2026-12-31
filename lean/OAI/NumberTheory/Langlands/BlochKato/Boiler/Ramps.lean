module

public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Batten
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.Ramp.RampUncross

/-!
# Reaching the midpoint by uncrossing

Unconditional-predicate wrapper around the private lemma of
`../../LovaszConcave.lean`; lemma repeated here while that file
is frozen to avoid a big rebuild.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open Filter MeasureTheory Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private theorem uncross_left {x y a b : Score2 L} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) : x ⊓ y.addConst t ∈ Set.Icc a b := by
  refine ⟨le_inf hx.1 (hy.1.trans ?_), inf_le_left.trans hx.2⟩
  intro s
  rw [Score2.toScore_addConst, Score.ge_addConst]
  exact y.ge_antitone (sub_le_self _ ht)

private theorem uncross_right {x y a b : Score2 L} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) : y ⊔ x.addConst (-t) ∈ Set.Icc a b := by
  refine ⟨hy.1.trans le_sup_left, sup_le hy.2 (le_trans ?_ hx.2)⟩
  intro s
  rw [Score2.toScore_addConst, Score.ge_addConst, sub_neg_eq_add]
  exact x.ge_antitone (le_add_of_nonneg_right ht)

private theorem midpoint_approach (P : Score2 L → Score2 L → Prop)
    (x y : Score2 L) (h : P x y)
    (hs : ∀ u v, P u v → P v u) :
    let I := Set.Icc (x ⊓ y) (x ⊔ y)
    let m := (x+y).scale (1/2)
    (∀ u ∈ I, ∀ v ∈ I, P u v → ∀ t ≥ 0,
        P (u ⊓ v.addConst t) (v ⊔ u.addConst (-t))) →
    m ∈ I ∧ ∃ a b : ℕ → Score2 L,
      Tendsto a atTop (𝓝 m) ∧ Tendsto b atTop (𝓝 m) ∧
      (∀ n, a n ∈ I) ∧ (∀ n, b n ∈ I) ∧ ∀ n, P (a n) (b n) := by
  intro I m hstep
  let G := x.pairGrid y
  let f (c : Ramp) (p : ℝ × ℝ) := p.1 + c (p.2 - p.1)
  have rx := x.realizes_fst y
  have ry := x.realizes_snd y
  let Q (c d : Ramp) := ∃ a b : Score2 L, G.Realizes a (f c) ∧ G.Realizes b (f d) ∧
    a ∈ I ∧ b ∈ I ∧ P a b
  have init : Q 0 .id :=
    ⟨x, y, by simpa [f], by simpa [f], ⟨inf_le_left, le_sup_left⟩,
      ⟨inf_le_right, le_sup_right⟩, h⟩
  have symm : ∀ c d, Q c d → Q d c := by
    rintro _ _ ⟨u, v, ru, rv, hu, hv, p⟩
    exact ⟨v, u, rv, ru, hv, hu, hs _ _ p⟩
  have step : ∀ c d, Q c d → ∀ t ≥ 0,
      Q (c ⊓ d.add t) (d ⊔ c.add (-t)) := by
    rintro _ _ ⟨u, v, ru, rv, hu, hv, p⟩ t ht
    refine ⟨_, _, ?_, ?_, uncross_left hu hv ht, uncross_right hu hv ht, hstep _ hu _ hv p _ ht⟩
    · simpa only [f, Ramp.inf_apply, Ramp.add_apply, add_min, ← add_assoc]
        using! ru.inf (rv.addConst t)
    · simpa only [f, Ramp.sup_apply, Ramp.add_apply, add_max, ← add_assoc]
        using! rv.sup (ru.addConst (-t))
  obtain ⟨c, d, q, hc, hd⟩ := Ramp.tendsto_midpoint_of_uncross Q step symm init
  choose a b ra rb ha hb p using q
  have rm : G.Realizes m (f ((0 : Ramp).mix .id (1/2))) := by
    convert! (rx.add ry).scale (by norm_num : (0 : ℝ) ≤ 1/2) using 1
    funext w
    unfold f
    rw [Ramp.mix_apply _ _ (by norm_num) (by norm_num), Ramp.zero_apply, Ramp.id_apply]
    ring
  have lc : ∀ᵐ p ∂G.law, Tendsto (fun n => f (c n) p) atTop
      (𝓝 (f ((0 : Ramp).mix .id (1/2)) p)) := ae_of_all _ fun _ => (hc _).const_add _
  refine ⟨rm.mem_Icc_of_tendsto (rx.inf ry) (rx.sup ry) ra lc ha, a, b, ?_, ?_, ha, hb, p⟩
  · exact rm.tendsto_of_mem_Icc (rx.inf ry) (rx.sup ry) ra lc ha
  · exact rm.tendsto_of_mem_Icc (rx.inf ry) (rx.sup ry) rb
      (ae_of_all _ fun _ => (hd _).const_add _) hb


/-- Uncross a pair while maintaining a predicate. -/
theorem approach (P : Score2 L → Score2 L → Prop)
    (x y : Score2 L) (h : P x y)
    (hs : ∀ u v, P u v → P v u)
    (step : ∀ u v, P u v → ∀ t, P (low u v t) (high u v t)) :
    ∃ a b : ℕ → Score2 L,
      Tendsto a atTop (𝓝 (half x y)) ∧ Tendsto b atTop (𝓝 (half x y)) ∧
      ∀ n, P (a n) (b n) := by
  obtain ⟨_, a,b, ha,hb, _,_, hp⟩ := midpoint_approach P x y h hs
    (fun u _ v _ p t _ => step u v p t)
  rw [half_eq]
  exact ⟨_, _, ha,hb,hp⟩

end OAI.NumberTheory.Langlands.BlochKato.Boiler
