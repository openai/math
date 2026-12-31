module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Specialization: basic properties

`s.spMono` bundles specialization as a monotone rank-scaling map from
generic cuts to window cuts (ranking the latter by degree).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]

theorem len_sp (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    v.len (s.sp a b A X).obj = width a b * R.rank X.obj :=
  Good.len_sp' ..

theorem push_sp_le (a b : ℝ) (A B : R.Bundle) {X : A.Cut} {Y : B.Cut}
    (f : Mor A.obj B.obj) (h : (A.map B f).push X ≤ Y) :
    ((v.reduce a b).map f).push (s.sp a b A X) ≤ s.sp a b B Y :=
  Good.push_sp_le' _ _ _ _ _ h

theorem pull_star {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (v.trans b c A.obj).pull (s.star a c A X) = s.star a b A X :=
  Good.pull_star' hab hbc A X

theorem star_sup_range {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    s.star a c A X ⊔ (v.trans b c A.obj).range = s.star b c A X :=
  Good.star_sup_range' hab hbc A X

theorem star_tensor (b d : ℝ) {h : ℝ} (hh : 0 ≤ h) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)
    (i : Mor ((v.shift b A.obj) ⊗ₒ (v.shift d B.obj)) (v.shift (b + d) (A.obj ⊗ₒ B.obj)))
    (hi : ((A.shift v b).tensor (B.shift v d)).map ((A.tensor B).shift v (b + d)) i = aid _) :
    i.push ((s.star (b - h) b A X).incl ⊗ₐ (s.star (d - h) d B Y).incl).range ≤
      s.star (b + d - h) (b + d) (A.tensor B) (X.incl ⊗ₐ Y.incl).range :=
  Good.star_tensor' b d hh A B X Y i hi

variable (a b : ℝ) (A : R.Bundle)

theorem sp_mono : Monotone (s.sp a b A) := by
  intro X Y h
  have h' : (A.map A (aid _)).push X ≤ Y := by rwa [Bundle.map_aid, Mor.aid_push]
  simpa only [AF.map_aid, Mor.aid_push] using s.push_sp_le a b A A _ h'

theorem deg_sp (X : A.Cut) :
    R.deg (s.sp a b A X).obj = v.weight * width a b * R.rank X.obj := by
  rw [mul_assoc, ← len_sp s, Place.len, mul_div_cancel₀ _ v.weight_pos.ne']

theorem rk_sp (X : A.Cut) :
    Ranked.rk (s.sp a b A X) = v.weight * width a b * Ranked.rk X :=
  deg_sp ..

@[simp] theorem sp_bot : s.sp a b A ⊥ = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_sp, Sb.rk_bot, mul_zero, rk_sb_bot]

@[simp] theorem sp_top : s.sp a b A ⊤ = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [rk_sp, Sb.rk_top, rk_sb_top, v.deg_reduce, ← R.rank_eq_len,
    Arith.rk, R.rank_iso A.iso]

/-- Bundled rank-scaling map. -/
def spMono : RankMono A.Cut (Sb (v.reduce a b A.obj)) where
  toFun := s.sp a b A
  monotone := s.sp_mono a b A
  map_top := sp_top ..
  map_bot := sp_bot ..
  scale := v.weight * width a b
  scale_nonneg := mul_nonneg v.weight_pos.le (le_max_right _ _)
  rk_apply := rk_sp s a b A

@[simp] theorem spMono_scale : (s.spMono a b A).scale = v.weight * width a b := rfl

theorem coe_spMono : (s.spMono a b A : _ → _) = s.sp a b A := rfl

theorem gap_sp_le (X Y : A.Cut) :
    gap (s.sp a b A X) (s.sp a b A Y) ≤ v.weight * width a b * gap X Y :=
  (s.spMono a b A).gap_le ..

theorem rdist_sp_le (X Y : A.Cut) :
    rdist (s.sp a b A X) (s.sp a b A Y) ≤ v.weight * width a b * rdist X Y :=
  (s.spMono a b A).rdist_le ..

theorem dist_sp_le (X Y : A.Cut) :
    dist (s.sp a b A X) (s.sp a b A Y) ≤ v.weight * width a b * dist X Y :=
  rdist_sp_le ..

theorem continuous_sp : Continuous (s.sp a b A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, (s.spMono a b A).scale_nonneg⟩)
    (s.dist_sp_le a b A)).continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
