module

import OAI.NumberTheory.Langlands.ScoreCAT

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Plain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.PortFlag
public import OAI.NumberTheory.Langlands.EN.Clear

/-!
# Arithmetic weather

Given an arithmetic sky lift, interpret the zero-height part of
the generic entropy geometry in a canonical passive rack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open GaloisReciprocity EN Arith

variable {R : Arith} [Coherent R] {A B : Alphabet}

namespace Regs

variable (r : Regs finiteKit.groupoid R)

private def ι (A : Alphabet) : RankHom (r.plain.Cut A) (r.tile A).Cut :=
  (r.neutral A).isRankSub_clear.emb

private theorem ι_scale : (r.ι A).scale = 1 := rfl

private theorem injective_ι : Function.Injective ((r.ι A).mapScore2) := by
  intro X Y h
  apply Score2.toScore_injective
  refine Score.ext <| funext fun t => (r.neutral A).isRankSub_clear.emb_injective ?_
  exact congrArg (fun F => F.ge t) h

private theorem ι_run (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (F : r.plain.Flag A) :
    (r.ι B).mapScore2 (r.plain.run p F) = (r.passHom p).mapScore2 ((r.ι A).mapScore2 F) :=
  Score2.toScore_injective (Score.ext <| funext fun _ => rfl)

private theorem ι_add (F G : r.plain.Flag A) :
    (r.ι A).mapScore2 (F + G) = (r.ι A).mapScore2 F + (r.ι A).mapScore2 G :=
  Score2.toScore_injective ((r.ι A).mapScore_add _ _)

end Regs

namespace GLift

variable [HaveSys] {N : Sky finiteKit R} (G : GLift N) [G.Sound]

theorem weather_flag (t) (x : State N.gen A) (hx : N.height x = 0) (s : ℝ) :
    ((G.regs t).tile A).Clear ((G.flag t x).ge s) := by
  by_cases hx0 : x = 0
  · rw [hx0, flag_zero, Score2.toScore_zero, Score.zero_def, Score.ge_constant]
    have h := (G.neutral t A).isRankSub_clear
    split
    · exact h.top_mem
    · exact h.bot_mem
  · have h := G.level t x hx0 s
    rw [hx, mul_zero, mul_zero] at h
    have q := congrArg Neg.neg h
    rw [neg_neg, neg_zero] at q
    exact q

/-- The passive thermal climate supplied by the sky lift at unit scale. -/
def weather : Climate (G.regs 1).plain :=
  haveI := G.blue
  let W := N.world Empty.elim
  { G := W.clear.geo
    embed := fun {A} x =>
      (G.neutral 1 A).isRankSub_clear.descScore2 (G.flag 1 (W.clear.incl x))
        (G.weather_flag 1 _ (W.height_clear x)) }

def into (x : State G.weather.G A) : State N.gen A :=
  haveI := G.blue
  (N.world Empty.elim).clear.incl x

theorem into_zero (A : Alphabet) : G.into (0 : State _ A) = 0 := rfl

theorem into_anchor (A : Alphabet) (t : ℝ) :
    G.into (anchor _ A t) = anchor N.gen A t := rfl

theorem into_push (e : A.Gate B) (x : State G.weather.G A) :
    G.into (push e x) = push e (G.into x) := rfl

theorem into_tens (x : State G.weather.G A) (y : State G.weather.G B) :
    G.into (x ⊗ₑ y) = G.into x ⊗ₑ G.into y := rfl

theorem weather_ge (x : State G.weather.G A) (t : ℝ) :
    (G.regs 1).mount.trait ((G.weather.embed x).ge t) = (G.flag 1 (G.into x)).ge t := rfl

private theorem ι_weather (x : State G.weather.G A) :
    ((G.regs 1).ι A).mapScore2 (G.weather.embed x) = G.flag 1 (G.into x) :=
  Score2.toScore_injective (Score.ext <| funext (G.weather_ge x))

theorem weather_gt (x : State G.weather.G A) (t : ℝ) :
    (G.regs 1).mount.trait ((G.weather.embed x).gt t) = (G.flag 1 (G.into x)).gt t := by
  rw [← G.ι_weather, RankHom.toScore_mapScore2, RankHom.gt_mapScore]
  rfl

private theorem pair_weather (x y : State G.weather.G A) :
    (G.weather.embed x).pair (G.weather.embed y) = pairing x y := by
  have h := G.pairing_flag 1 (G.into x) (G.into y)
  rw [← G.ι_weather, ← G.ι_weather, Score2.pairing_eq, RankHom.toScore_mapScore2,
    RankHom.toScore_mapScore2, RankHom.pair_mapScore, Regs.ι_scale, one_mul,
    show (1 : PosReal).val = 1 from rfl, one_mul] at h
  exact h

theorem valid_weather (h : HasRate N.gen 1) : G.weather.Valid where
  cone := by
    have := G.blue
    exact inferInstanceAs (IsCone (N.world Empty.elim).clear.geo)
  controlled := by
    have := G.blue
    exact inferInstanceAs (Control (N.world Empty.elim).clear.geo)
  hasSplit := by
    have := G.blue
    exact inferInstanceAs (EN.Split (N.world Empty.elim).clear.geo)
  hasRate := h
  embed_zero A := by
    apply Regs.injective_ι
    rw [G.ι_weather, into_zero, flag_zero]
    exact Score2.toScore_injective (RankHom.mapScore_zero _).symm
  dist_embed x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_eq, dist_sq_eq x y, ← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq,
      Score2.pairing_eq, pair_weather, pair_weather, pair_weather, pairing_self, pairing_self]
  embed_push g x := by
    apply Regs.injective_ι
    rw [Regs.ι_run, G.ι_weather, G.ι_weather, into_push, flag_push]
  embed_tens x y := by
    apply Regs.injective_ι
    rw [Regs.ι_add, Regs.ι_run, Regs.ι_run, G.ι_weather, G.ι_weather, G.ι_weather,
      into_tens, flag_tens]
  gaussianPair x y := by
    rw [pair_weather, pair_weather, pair_weather, pairing_self, pairing_self]
    have hg := G.pairLaw 1 (G.into x) (G.into y)
    rw [← G.ι_weather, ← G.ι_weather, RankHom.toScore_mapScore2, RankHom.toScore_mapScore2,
      RankHom.pairLaw_mapScore, Regs.ι_scale, ENNReal.ofReal_one, one_smul,
      show (1 : PosReal).val = 1 from rfl, one_mul, one_mul, one_mul] at hg
    exact hg

end GLift
end OAI.NumberTheory.Langlands.ArithmeticIntersections
