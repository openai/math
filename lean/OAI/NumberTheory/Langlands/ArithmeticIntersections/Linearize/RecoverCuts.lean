module

public import OAI.NumberTheory.Langlands.RecognitionLevel
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PairInd

/-!
# Recovering maps of cuts from maps of scores
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

private theorem slab (p : L) :
    (Score2.constant 0 ≤ Score2.ind p) ∧
    (Score2.ind p ≤ Score2.constant 1) := by
  change (Score.constant 0 ≤ Score.ind p) ∧ (Score.ind p ≤ Score.constant 1)
  constructor <;> intro t <;> simp only [Score.ge_constant, Score.ge_ind]
  all_goals split_ifs <;> first | linarith | simp

private theorem stretch (p : L) {s : ℝ} (hs : 1 ≤ s) :
    (Score2.ind p).scale s ⊓ Score2.constant 1 = Score2.ind p := by
  apply Score2.toScore_injective
  change (Score.ind p).scale s ⊓ Score.constant 1 = Score.ind p
  have hs' := zero_lt_one.trans_le hs
  apply Score.ext
  funext t
  rw [Score.ge_inf, Score.ge_scale _ hs', Score.ge_constant, Score.ge_ind, Score.ge_ind]
  simp only [div_le_iff₀ hs', zero_mul, one_mul]
  split_ifs <;> first | linarith | simp

private theorem of_stretch (x : Score2 L) (h₀ : .constant 0 ≤ x)
    (h₁ : x ≤ Score2.constant 1) (h : ∀ s, 1 ≤ s → x.scale s ⊓ .constant 1 = x) :
    x = Score2.ind (x.ge 1) := by
  change Score.constant 0 ≤ x.toScore at h₀
  change x.toScore ≤ Score.constant 1 at h₁
  apply Score2.toScore_injective
  change x.toScore = Score.ind _
  apply Score.ext
  funext t
  rw [Score.ge_ind]
  split_ifs with ht ht'
  · exact top_unique (by simpa [ht] using h₀ t)
  · have ht0 := lt_of_not_ge ht
    replace h := congrArg Score2.toScore (h t⁻¹ ((one_le_inv₀ ht0).mpr ht'))
    change x.toScore.scale _ ⊓ Score.constant 1 = x.toScore at h
    have h' := congrArg (fun z => z.ge 1) h
    simpa [Score.ge_scale _ (inv_pos.mpr ht0)] using h'
  · exact bot_unique (by simpa [ht'] using h₁ t)

structure ByScores (L M : Type*) [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] where
  f : Score2 L → Score2 M
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  scale (x s) : f (x.scale s) = (f x).scale s
  add (x t) : f (x.addConst t) = (f x).addConst t
  mean (x) : (f x).mean = x.mean

namespace ByScores

variable (g : ByScores L M)

def cut (p : L) : M := (g.f (.ind p)).ge 1

theorem mono : Monotone g.f :=
  fun _ _ h => inf_eq_left.mp (by rw [← g.inf, inf_eq_left.mpr h])

theorem const (t) : g.f (.constant t) = .constant t := by
  rw [← Score2.zero_addConst_eq, g.add, g.zero, Score2.zero_addConst_eq]

theorem ind (p : L) : g.f (.ind p) = .ind (g.cut p) := by
  apply of_stretch
  · rw [← g.const]; exact g.mono (slab p).1
  · rw [← g.const]; exact g.mono (slab p).2
  · intro s hs
    rw [← g.const, ← g.scale, ← g.inf, stretch p hs]

theorem rank (p : L) : rk (g.cut p) = rk p := by
  simpa [g.ind] using g.mean (.ind p)

theorem inf_cut (p q : L) : g.cut (p ⊓ q) = g.cut p ⊓ g.cut q := by
  have e : Score2.ind (p ⊓ q) = Score2.ind p ⊓ Score2.ind q := by
    apply Score2.toScore_injective
    change Score.ind _ = Score.ind _ ⊓ Score.ind _
    apply Score.ext; funext t
    simp only [Score.ge_inf, Score.ge_ind]
    split_ifs <;> simp
  rw [cut, e, g.inf]
  exact Score.ge_inf ..

theorem sup_cut (p q : L) : g.cut (p ⊔ q) = g.cut p ⊔ g.cut q := by
  have e : Score2.ind (p ⊔ q) = Score2.ind p ⊔ Score2.ind q := by
    apply Score2.toScore_injective
    change Score.ind _ = Score.ind _ ⊔ Score.ind _
    apply Score.ext; funext t
    simp only [Score.ge_sup, Score.ge_ind]
    split_ifs <;> simp
  rw [cut, e, g.sup]
  exact Score.ge_sup ..

theorem bot : g.cut ⊥ = ⊥ := by
  have e : Score2.ind (⊥ : L) = .constant 0 := by
    apply Score2.toScore_injective
    change Score.ind _ = Score.constant _
    apply Score.ext; funext t
    simp
  rw [cut, e, g.const]
  change (Score.constant _).ge _ = _
  simp

theorem top : g.cut ⊤ = ⊤ := by
  have e : Score2.ind (⊤ : L) = .constant 1 := by
    apply Score2.toScore_injective
    change Score.ind _ = Score.constant _
    apply Score.ext; funext t
    simp only [Score.ge_constant, Score.ge_ind]
    split_ifs <;> first | rfl | linarith
  rw [cut, e, g.const]
  change (Score.constant _).ge _ = _
  simp

def hom : RankHom L M where
  toFun := g.cut
  map_top' := g.top
  map_bot' := g.bot
  map_inf' := g.inf_cut
  map_sup' := g.sup_cut
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := by rw [g.rank, one_mul]

theorem score (x : Score2 L) : (g.f x).toScore = g.hom.mapScore x := by
  apply le_antisymm
  · rw [Score.le_iff_gt]
    intro t
    rw [RankHom.gt_mapScore, Score.gt_le_iff_ind]
    change g.f x ⊓ .constant _ ≤ (Score2.ind (g.cut _)).addConst _
    rw [← g.const, ← g.inf, ← g.ind, ← g.add]
    exact g.mono ((x.toScore.gt_le_iff_ind ..).mp le_rfl)
  · intro t
    rw [RankHom.ge_mapScore, Score.le_ge_iff_ind]
    change (Score2.ind (g.cut _)).addConst _ ≤ g.f x ⊔ .constant _
    rw [← g.const, ← g.sup, ← g.ind, ← g.add]
    exact g.mono ((x.toScore.le_ge_iff_ind ..).mp le_rfl)

theorem cut_ge (x : Score2 L) (t : ℝ) : g.cut (x.ge t) = (g.f x).ge t := by
  rw [g.score, RankHom.ge_mapScore]
  rfl

end ByScores
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
