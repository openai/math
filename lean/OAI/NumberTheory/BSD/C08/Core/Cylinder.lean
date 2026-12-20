module

public import OAI.NumberTheory.BSD.C08.Core.CylinderBase
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

namespace BarePlace.Eval

variable {v : A.BarePlace} (e : v.Eval)

section
variable (t : ℝ) (B : A.Bundle)

theorem wt_quot_R (X : (v.R t B).Cut) :
    e.slice.wt X.quot = max t 0 * B.rank - e.slice.len X := by
  rw [e.slice.wt_quot (v.isLocal_R t B), wt_R]

theorem gap_quot_R (X Y : (v.R t B).Cut) :
    e.slice.gap X Y = e.slice.wt Y.quot - e.slice.wt (X ⊔ Y).quot := by
  rw [e.slice.gap_eq_sup (v.isLocal_R t B), wt_quot_R, wt_quot_R]
  ring

theorem wt_quot_of_nonpos (ht : t ≤ 0) (X : (v.R t B).Cut) : e.slice.wt X.quot = 0 := by
  apply le_antisymm _ (e.slice.wt_nonneg (e.slice.ok_quot (v.isLocal_R t B) X))
  rw [wt_quot_R, max_eq_right ht, zero_mul]
  exact sub_nonpos.mpr (e.slice.len_nonneg (v.isLocal_R t B) X)

/-- Given normalized colength and linearly scaling colength at half duration. -/
def ProdFlat (X : (v.R t B).Cut) (r : ℝ) : Prop :=
  ∀ ht : 0 < t, e.slice.wt X.quot = t * r ∧
    e.slice.wt ((v.shorter (half_le_self ht.le) B.obj).map X).quot = t / 2 * r

theorem prodFlat_bot : e.ProdFlat t B ⊥ B.rank := by
  intro ht
  rw [Hom.map_bot]
  constructor
  · rw [wt_quot_R, Slice.len_bot, sub_zero, max_eq_left ht.le]
  · rw [wt_quot_R, Slice.len_bot, sub_zero, max_eq_left (half_pos ht).le]

end

variable [v.IsMonoidal]

theorem wt_cross_comm (t : ℝ) (B D : A.Bundle) (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    e.slice.wt (v.cross t B D X Y).quot = e.slice.wt (v.cross t D B Y X).quot := by
  rw [e.wt_iso (v.cylQuotIso ..), e.wt_iso (v.cylQuotIso ..)]
  exact e.wt_iso (braid ..)

variable [EvalGap]

theorem wt_cross_midpoint {t : ℝ} (ht : 0 < t) (B D : A.Bundle)
    (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    |t * e.slice.wt (v.cross t B D X Y).quot - e.slice.wt X.quot * e.slice.wt Y.quot| ≤
      3 * t * D.rank * (2 * e.slice.wt ((v.shorter (half_le_self ht.le) B.obj).map X).quot -
        e.slice.wt X.quot) := by
  rw [e.wt_iso (v.cylQuotIso ..), ← e.wt_red_quot]
  exact e.midpoint ht ((v.killed_R t B).quot X) ((v.killed_R t D).quot Y)
    D Y.proj Y.proj_surjective

variable (t : ℝ) (B D : A.Bundle)
  (X X' : (v.R t B).Cut) (Y Y' : (v.R t D).Cut) {r : ℝ}

theorem wt_cross_flat_left (h : e.ProdFlat t B X r) :
    e.slice.wt (v.cross t B D X Y).quot = r * e.slice.wt Y.quot := by
  rcases le_or_gt t 0 with ht|ht
  · rw [e.wt_quot_of_nonpos _ _ ht, e.wt_quot_of_nonpos _ _ ht, mul_zero]
  rcases h ht with ⟨hX, hX'⟩
  have hm := e.wt_cross_midpoint ht B D X Y
  rw [hX, hX', show 2 * (t / 2 * r) = t * r by ring, sub_self, mul_zero,
    abs_nonpos_iff, sub_eq_zero, mul_assoc] at hm
  exact mul_left_cancel₀ ht.ne' hm

theorem wt_cross_flat_right (h : e.ProdFlat t D Y r) :
    e.slice.wt (v.cross t B D X Y).quot = e.slice.wt X.quot * r := by
  rw [wt_cross_comm, wt_cross_flat_left _ _ _ _ _ _ h, mul_comm]

theorem gap_cross_flat_left (h : e.ProdFlat t B X r) :
    e.slice.gap (v.cross t B D X Y) (v.cross t B D X Y') = r * e.slice.gap Y Y' := by
  simp only [gap_quot_R, ← cross_sup, e.wt_cross_flat_left t B D X _ h, mul_sub]

theorem gap_cross_flat_right (h : e.ProdFlat t D Y r) :
    e.slice.gap (v.cross t B D X Y) (v.cross t B D X' Y) = e.slice.gap X X' * r := by
  simp only [gap_quot_R, ← sup_cross, e.wt_cross_flat_right t B D _ Y h, sub_mul]

theorem len_cyl :
    e.slice.len (v.cyl t B D X) = D.rank * e.slice.len X := by
  have h := e.wt_cross_flat_right t B D X _ (e.prodFlat_bot t _)
  rw [cross_bot, wt_quot_R, wt_quot_R, Bundle.rank_tens] at h
  linear_combination -h

theorem len_cyl' :
    e.slice.len (v.cyl' t B D Y) = B.rank * e.slice.len Y := by
  have h := e.wt_cross_flat_left t B D _ Y (e.prodFlat_bot t _)
  rw [bot_cross, wt_quot_R, wt_quot_R, Bundle.rank_tens] at h
  linear_combination -h

theorem gap_cyl :
    e.slice.gap (v.cyl t B D X) (v.cyl t B D X') = D.rank * e.slice.gap X X' := by
  rw [← cross_bot, ← cross_bot, mul_comm]
  exact e.gap_cross_flat_right t B D X X' ⊥ (e.prodFlat_bot t _)

theorem gap_cyl' :
    e.slice.gap (v.cyl' t B D Y) (v.cyl' t B D Y') = B.rank * e.slice.gap Y Y' := by
  rw [← bot_cross, ← bot_cross]
  exact e.gap_cross_flat_left t B D ⊥ Y Y' (e.prodFlat_bot t _)

theorem d1_cyl :
    e.slice.d1 (v.cyl t B D X) (v.cyl t B D X') = D.rank * e.slice.d1 X X' := by
  simp only [Slice.d1_eq, gap_cyl, mul_add]

theorem d1_cyl' :
    e.slice.d1 (v.cyl' t B D Y) (v.cyl' t B D Y') = B.rank * e.slice.d1 Y Y' := by
  simp only [Slice.d1_eq, gap_cyl', mul_add]

end BarePlace.Eval

namespace Place

variable (v : A.Place) (e : v.Eval) (t : ℝ) (B D : A.Bundle)

theorem prodFlat_spec (X : B.Cut) :
    e.ProdFlat t B (v.spec t B X) (B.rank - len X) := by
  intro ht
  rw [shorter_spec, eval_wt_spec_quot, eval_wt_spec_quot,
    max_eq_left ht.le, max_eq_left (half_pos ht).le]
  exact ⟨rfl, rfl⟩

variable [BarePlace.EvalGap]

section
variable (X : B.Cut) (Y Y' : (v.R t D).Cut)

theorem eval_wt_cross_spec_left :
    e.slice.wt (v.cross t B D (v.spec t B X) Y).quot =
      (B.rank - len X) * e.slice.wt Y.quot :=
  e.wt_cross_flat_left t B D _ Y (v.prodFlat_spec e t B X)

theorem eval_gap_cross_spec_left :
    e.slice.gap (v.cross t B D (v.spec t B X) Y) (v.cross t B D (v.spec t B X) Y') =
      (B.rank - len X) * e.slice.gap Y Y' :=
  e.gap_cross_flat_left t B D _ Y Y' (v.prodFlat_spec e t B X)
end

variable (X X' : (v.R t B).Cut) (Y : D.Cut)

theorem eval_wt_cross_spec_right :
    e.slice.wt (v.cross t B D X (v.spec t D Y)).quot =
      e.slice.wt X.quot * (D.rank - len Y) :=
  e.wt_cross_flat_right t B D X _ (v.prodFlat_spec e t D Y)

theorem eval_gap_cross_spec_right :
    e.slice.gap (v.cross t B D X (v.spec t D Y)) (v.cross t B D X' (v.spec t D Y)) =
      e.slice.gap X X' * (D.rank - len Y) :=
  e.gap_cross_flat_right t B D X X' _ (v.prodFlat_spec e t D Y)

end Place
end OAI.NumberTheory.BSD.AC
