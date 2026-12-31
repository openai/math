module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Round
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Bid
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Stair.StairPair
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Reading a rounding against tests
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open Filter
open scoped _root_.Topology

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  {k l : ℕ}

variable {F G : Score L}

private lemma mono (hf : F.Bounded) (hg : G.Bounded) (h : F ≤ G) (x : L) :
    F.pair (.ind x) ≤ G.pair (.ind x) := by
  rw [Score.pair_ind_eq_mean, Score.pair_ind_eq_mean]
  apply Score.mean_monotone (hf.l2.l1.slice _) (hg.l2.l1.slice _)
  intro t
  simp only [Score.ge_slice]
  exact RankIcc.cut_mono _ (h t)

private lemma shift (hf : F.Bounded) (a : ℝ) (x : L) :
    (F.addConst a).pair (.ind x) = F.pair (.ind x) + a * rk x := by
  have s : (F.addConst a).slice (bot_le (a := x)) = (F.slice _).addConst a := by
    ext t
    simp
  rw [Score.pair_ind_eq_mean, Score.pair_ind_eq_mean, s, Score.addConst_eq_add,
    Score.mean_add (hf.l2.l1.slice _), Score.mean_constant,
    RankIcc.rk_eq, RankIcc.val_top, rk_bot, sub_zero, mul_comm (rk x)]
  exact (Score.bounded_constant _).l2.l1

lemma Stair.test_eq (f : Stair L k) (x : L) :
    f.test x = f.score.pair (.ind x) - k/2 * rk x := by
  rw [Stair.test, Stair.pair_ind]

variable {a r t : ℝ} {f : Stair L k}

lemma Stows.upper (h : Stows a r f F t) (x : L) :
    f.test x ≤ a * (F.pair (.ind x) - t * rk x) := by
  have e := mono f.bounded ((h.bounded.scale _).addConst _) h.above x
  rw [shift (h.bounded.scale _), Score.scale_pair _ _ h.pos.le] at e
  rw [Stair.test_eq]
  linarith

lemma Stows.nonpos (h : Stows a r f F t) {x : L} (hx : F.pair (.ind x) ≤ t * rk x) :
    f.test x ≤ 0 :=
  (h.upper x).trans (mul_nonpos_of_nonneg_of_nonpos h.pos.le (sub_nonpos.mpr hx))

lemma Stows.lower (h : Stows a r f F t) (x : L) :
    a * (F.pair (.ind x) - t * rk x) ≤ f.test x + r * rk x := by
  have e := mono ((h.bounded.scale _).addConst _) f.bounded h.below x
  rw [shift (h.bounded.scale _), Score.scale_pair _ _ h.pos.le] at e
  rw [Stair.test_eq]
  linarith

lemma sandwich {x y z : ℝ} (h : ∀ a : ℝ, 0 < a → a * (x - y) ≤ z) : x ≤ y := by
  by_contra! hy
  obtain ⟨a,ha,h'⟩ : ∃ a > (0:ℝ), z/(x-y) < a := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (z/(x-y)))
    rw [max_lt_iff] at ha
    exact ⟨a,ha⟩
  exact (h a ha).not_gt ((div_lt_iff₀ (sub_pos.mpr hy)).mp h')

lemma bill_tensor (P : IndepPair L M N) {F : Score L} {G : Score M} {t u : ℝ} (x : N)
    (hf : F.Bounded) (hg : G.Bounded)
    (h : ∀ n : ℕ, ∀ (f : Stair L (2^n)) (g : Stair M (2^n)) (a : ℝ),
      Stows a 1 f F t → Stows a 1 g G u → (f.tensor P g).test x ≤ 0) :
    (P.tensor F G).pair (.ind x) ≤ (t+u) * rk x := by
  apply sandwich (z := (1+1)*rk x)
  intro a ha
  obtain ⟨n, ⟨f,hf⟩, g,hg⟩ := ((Stows.dyadic ha hf t).and (Stows.dyadic ha hg u)).exists
  exact ((hf.tensor P hg).lower x).trans (add_le_of_nonpos_left (h n f g a hf hg))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
