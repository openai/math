module

public import OAI.NumberTheory.Langlands.BlochKato.World.Echo
public import OAI.NumberTheory.Langlands.Score2Dual

/-!
# Inverting scores via a rank homomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

section
variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankHom L M)

/-- Invert at complements of the strict cuts of the negative argument. -/
def reverseScore (x : Score2 Lᵒᵈ) : Score2 M :=
  f.mapScore2 x.undual

theorem reverseScore_ge (x : Score2 Lᵒᵈ) (t) :
    (reverseScore f x).ge t = f (OrderDual.ofDual (x.gt (-t))) :=
  RankHom.ge_mapScore ..

theorem reverseScore_iso (k : f.scale = 1) :
    Isometry (reverseScore f) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [reverseScore, reverseScore, RankHom.dist_mapScore2, k, Real.sqrt_one, one_mul,
    ← Score2.dist_dual, Score2.dual_undual, Score2.dual_undual]

theorem reverseScore_anti : Antitone (reverseScore f) := by
  intro x y d
  apply f.mapScore2_mono
  rw [← Score2.dual_le_dual, Score2.dual_undual, Score2.dual_undual]
  exact d

theorem reverseScore_zero : reverseScore f 0 = 0 := by
  ext t
  rw [reverseScore_ge]
  change f (OrderDual.ofDual ((Score.constant 0).gt (-t))) = (Score.constant 0).ge t
  simp only [Score.gt_constant, Score.ge_constant, show (-t < 0) = (¬ t ≤ 0) by simp, ite_not]
  split <;> simp

theorem reverseScore_const (x : Score2 Lᵒᵈ) (t) :
    reverseScore f (x.addConst t) = (reverseScore f x).addConst (-t) := by
  ext s
  rw [reverseScore_ge, Score2.toScore_addConst, Score.gt_addConst,
      Score2.toScore_addConst, Score.ge_addConst, reverseScore_ge]
  rw [show -(s - -t) = -s - t by ring]

theorem reverseScore_ind (u : Lᵒᵈ) (t) (ht : 0 ≤ t) :
    reverseScore f ((Score2.ind u).scale t) =
      ((Score2.ind (f (OrderDual.ofDual u))).scale t).addConst (-t) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [← Score2.dilate_eq, ← Score2.dilate_eq, zero_dilate, zero_dilate, neg_zero,
        Score2.addConst_zero, reverseScore_zero]
  ext s
  rw [reverseScore_ge]
  simp only [Score2.toScore_scale, Score2.toScore_ind, Score2.toScore_addConst,
    Score.ge_addConst, Score.gt_scale _ ht, Score.ge_scale _ ht,
    Score.gt_ind, Score.ge_ind, div_lt_iff₀ ht, div_le_iff₀ ht]
  split_ifs <;> solve | simp | linarith

end

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

def smokeInk :
    RankHom (W.fresh.space.pred Mat.one) W.mega.hub.Cut where
  toFun u := W.mega.repCut (W.fresh.emb u)
  map_top' := by simp
  map_bot' := by simp
  map_sup' x y := W.mega.repCut_sup (W.fresh.emb x) (W.fresh.emb y)
  map_inf' x y := W.mega.repCut_inf (W.fresh.emb x) (W.fresh.emb y)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [one_mul]
    exact W.full.rank_repCut (W.fresh.emb x)

def smokeMirror : W.SmokeMirror where
  read := reverseScore W.smokeInk
  inverts := reverseScore_ge _
  iso := reverseScore_iso _ rfl
  anti := reverseScore_anti _
  zero := reverseScore_zero _
  const := reverseScore_const _
  ind := reverseScore_ind _

end OAI.NumberTheory.Langlands.BlochKato.World
