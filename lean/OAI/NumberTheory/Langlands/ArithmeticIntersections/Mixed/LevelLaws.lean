module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Level
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.Layer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper

/-!
# Ranks and levels in motion plans
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith} {A : Palettes R} {K : Set GField} {m w : ℝ}
  {F : GField} {u : Taper} {r : Request F} {p : Nat.Primes}

theorem Node.Valid.L_zero {x : Node R} (hx : x.Valid m w) : x.L 0 = ⊥ := by
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [Sb.rk_bot]
  change R.rank _ ≤ _
  rw [hx.rank_L (le_refl _), map_zero, min_eq_right hx.width_nonneg, mul_zero]

namespace Taper

theorem index_nonneg (u : Taper) (p s) : 0 ≤ u.index p s :=
  Finsupp.single_nonneg.mpr (indexAt_nonneg u s)

@[simp] theorem degree_index (s) : (u.index p s).degree = u.indexAt s :=
  Finsupp.degree_single _ _

theorem Fits.index_antitone (hu : u.Fits r p.val w) : Antitone (u.index p) :=
  fun _ _ h => Finsupp.single_le_single.mpr (hu.indexAt_antitone h)

@[simp] theorem zero_index (s) : (0 : Taper).index p s = 0 := by simp [index]

end Taper

namespace Hub

theorem zero_level {x : Hub R} (hx : x.toNode.Valid m w) (r : Request F) (p k h s) :
    x.level 0 r p k h s = x.slot F (r.level p.val k h s) := by
  simp [level, hx.L_zero]

namespace Rich

variable {x : Hub R} (hx : x.Rich A K m w) (hF : F ∈ K) (hu : u.Fits r p.val w)
  (k : ℤ) (h : F.G)

include hx hF hu

theorem level_antitone : Antitone (x.level u r p k h) :=
  fun _ _ hst => sup_le_sup
    (hx.works.toValid.mono (u.index_nonneg _ _) (hu.index_antitone hst))
    ((hx.works.active hF).toIsSlots.mono (hu.piece_antitone k h hst))

theorem rk_level {s} (hs : 0 ≤ s) : rk (x.level u r p k h s) = m * u.mass r s := by
  have hw : (u.index p s).degree + (u.piece r p.val k h s).mass = u.mass r s := by
    rw [Taper.degree_index, ← hu.mass_eq]
  rw [← hw]
  exact hx.rank_joint (u.index_nonneg _ _) hF _ (hw.trans_le (hu.mass_lt hs).le)

variable [LengthComplete R.G]

theorem levels : Score.UnitLevels (x.level u r p k h) where
  anti := (hx.level_antitone hF hu k h).antitoneOn _
  cont := (continuous_const.mul (u.continuous_mass r)).continuousOn.congr
    fun _ hs => hx.rk_level hF hu k h hs.1

theorem ge_clipped {s} (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    (x.clipped u r p k h).ge s = x.level u r p k h s :=
  (hx.levels hF hu k h).ge hs

theorem gt_clipped {s} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    (x.clipped u r p k h).gt s = x.level u r p k h s :=
  (hx.levels hF hu k h).gt hs

theorem mean_clipped : (x.clipped u r p k h).mean = m * u.mass r (1/2) := by
  have hs : 1/2 ∈ Set.Ioc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [Score.mean_linear_unit (x.clipped_range ..) (m * u.mass r 0)
      (m * (u.b + u.c*r.A.mass + r.b*r.area)),
    hx.ge_clipped hF hu k h hs, hx.rk_level hF hu k h hs.1.le]
  intro t ht
  rw [hx.ge_clipped hF hu k h ht, hx.rk_level hF hu k h ht.1.le,
    hu.mass_of_le_one ht.2, hu.mass_of_le_one zero_le_one]
  ring

theorem clipped_le_filled :
    x.clipped u r p k h ≤ x.clipped u.filled r p k h :=
  Score.ofUnit_mono fun _ hs => sup_le_sup le_rfl
    ((hx.works.active hF).toIsSlots.mono (hu.piece_le_filled k h hs.1.le))

omit hF hu in theorem zero_clipped_le_filled (u : Taper) (r : Request F) (p k h) :
    x.clipped 0 r p k h ≤ x.clipped u.filled r p k h := by
  refine Score.ofUnit_mono fun _ _ => ?_
  rw [zero_level hx.works.toValid]
  simp only [level, Taper.filled_piece]
  exact le_sup_right

end Rich

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
