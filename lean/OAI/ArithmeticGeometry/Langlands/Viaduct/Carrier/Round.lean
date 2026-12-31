module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Stair.StairCross
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Sandwiching by stairs
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open Filter hiding map_top map_bot
open scoped _root_.Topology

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  {k l : ℕ}

def Stair.map (j : RankHom L M) (f : Stair L k) : Stair M k where
  rung n := j (f.rung n)
  anti := j.monotone.comp_antitone f.anti
  zero := by rw [f.zero, map_top]
  tail h := by rw [f.tail h, map_bot]

lemma Stair.score_map (j : RankHom L M) (f : Stair L k) :
    (f.map j).score = j.mapScore f.score := by
  ext t
  rw [ge_score, RankHom.ge_mapScore, ge_score]
  rfl

/-- A downward rounding at scale `a`, with error at most `r`. -/
structure Stows (a r : ℝ) (f : Stair L k) (F : Score L) (t : ℝ) : Prop where
  pos : 0 < a
  bounded : F.Bounded
  above : f.score ≤ (F.scale a).addConst (k/2 - a*t)
  below : (F.scale a).addConst (k/2 - a*t - r) ≤ f.score

namespace Stows
variable {a r t : ℝ} {f : Stair L k} {F : Score L}

lemma map (h : Stows a r f F t) (j : RankHom L M) :
    Stows a r (f.map j) (j.mapScore F) t where
  pos := h.pos
  bounded := h.bounded.mapScore j
  above := by
    rw [Stair.score_map, ← j.mapScore_scale, ← j.mapScore_addConst]
    exact j.mapScore_mono h.above
  below := by
    rw [Stair.score_map, ← j.mapScore_scale, ← j.mapScore_addConst]
    exact j.mapScore_mono h.below

lemma tensor (P : IndepPair L M N) (h : Stows a r f F t)
    {q u : ℝ} {g : Stair M l} {G : Score M} (hg : Stows a q g G u) :
    Stows a (r+q) (f.tensor P g) (P.tensor F G) (t+u) where
  pos := h.pos
  bounded := h.bounded.tensor P hg.bounded
  above := by
    rw [Stair.score_tensor]
    apply le_of_le_of_eq (P.tensor_mono h.above hg.above)
    rw [P.tensor_addConst_left, P.tensor_addConst_right, P.tensor_scale,
      Score.addConst_addConst, Nat.cast_add]
    congr 1
    ring
  below := by
    rw [Stair.score_tensor]
    apply le_of_eq_of_le _ (P.tensor_mono h.below hg.below)
    rw [P.tensor_addConst_left, P.tensor_addConst_right, P.tensor_scale,
      Score.addConst_addConst, Nat.cast_add]
    congr 1
    ring

omit [Ranked L] [CutOK L] in
lemma eventually_exists (ha : 0 < a) (hb : F.Bounded) (t : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ f : Stair L k, Stows a 1 f F t := by
  obtain ⟨b, -, bound⟩ := (hb.scale a).exists_inRange
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * (b + |a*t|)))] with k hk
  let G := (F.scale a).addConst (k/2 - a*t)
  have hG : G.InRange 0 k :=
    (bound.addConst _).mono (by linarith [le_abs_self (a*t)])
      (by linarith [neg_abs_le (a*t)])
  let f : Stair L k := {
    rung := fun n => G.ge n
    anti := fun _ _ h => G.ge_antitone (Nat.cast_le.mpr h)
    zero := hG.ge_eq_top (by simp)
    tail := fun h => hG.ge_eq_bot (Nat.cast_lt.mpr h)
  }
  refine ⟨f, ha, hb, fun s => G.ge_antitone (Nat.le_ceil s), fun s => ?_⟩
  change _ ≤ G.ge (⌈s⌉₊ : ℝ)
  rcases le_or_gt s 0 with hs | hs
  · rw [hG.ge_eq_top (by simpa)]
    exact le_top
  dsimp only [G]
  rw [Score.ge_addConst, Score.ge_addConst]
  exact (F.scale a).ge_antitone (by linarith [Nat.ceil_lt_add_one hs.le])

omit [Ranked L] [CutOK L] in
lemma dyadic (ha : 0 < a) (hb : F.Bounded) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Stair L (2^n), Stows a 1 f F t :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (eventually_exists ha hb t)

end Stows

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
