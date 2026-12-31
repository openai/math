module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Tint
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Consequences of the tangent upper bound for a pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R] {S : WireSys R}

structure Drift (p : ℝ → WinRead S) (H : S.Sub) (r : ∀ {U}, S.pred U → S.pred U) : Prop where
  tan : WinRead.Tangent p H r
  upper {d} (hd : 0 < d) {U} (x y : S.pred U) :
    d * rk (r x ⊔ r y) ≤ rk ((p d).sp x ⊔ (p d).sp y)

namespace Drift

variable {p : ℝ → WinRead S} {H : S.Sub} {r : ∀ {U}, S.pred U → S.pred U}
    (h : Drift p H r) {U V : R} {d : ℝ} (hd : 0 < d)
include h

lemma lcyl (V : R) (x : S.pred U) :
    r (S.ten.lcyl V x) = S.ten.lcyl V (r x) :=
  (h.tan.obs.sp_map_iso (tBraid ..) _).trans (congrArg _ (h.tan.cyl V x))

include hd

lemma upper_rev (x y : S.pred U) :
    rk (rev ((p d).sp x ⊔ (p d).sp y)) ≤ rk (rev (r x ⊔ r y)) := by
  rw [rk_rev,rk_rev,S.rk_top,tint_read_size (h.tan.good d) hd,
    ← mul_div_mul_left (S.mass U - _) (S.mass U) hd.ne',mul_sub]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (h.upper hd ..) _)
    (mul_nonneg hd.le (S.mass_nonneg _))

lemma lower_inf (x y : S.pred U) :
    rk ((p d).sp x ⊓ (p d).sp y) ≤ d * rk (r x ⊓ r y) := by
  have a := rk_sup_add_rk_inf ((p d).sp x) ((p d).sp y)
  have b := congrArg (d * ·) (rk_sup_add_rk_inf (r x) (r y))
  rw [(h.tan.good d).rk_sp, (h.tan.good d).rk_sp, max_eq_left hd.le] at a
  rw [h.tan.rank,h.tan.rank] at b
  linarith [h.upper hd x y]

lemma compl {x y : S.pred U} (c : IsCompl (r x) (r y)) :
    IsCompl ((p d).sp x) ((p d).sp y) := by
  refine ⟨disjoint_iff.mpr (eq_of_le_of_rk_ge bot_le ?_).symm,
    codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top ?_)⟩
  · refine (h.lower_inf hd ..).trans ?_
    simp [c.inf_eq_bot]
  · rw [tint_read_size (h.tan.good d) hd,← S.rk_top,← c.sup_eq_top]
    exact h.upper hd ..

variable [S.Independent]

lemma rect_inf (x : S.pred U) (y : S.pred V) :
    (p d).sp (S.ten.cyl V x ⊓ S.ten.lcyl U y) =
      (p d).sp (S.ten.cyl V x) ⊓ (p d).sp (S.ten.lcyl U y) := by
  have g := h.tan.good d
  refine eq_of_le_of_rk_ge (le_inf (g.obs.mono inf_le_left) (g.obs.mono inf_le_right))
    ((h.lower_inf hd ..).trans ?_)
  have rect (x' y') : rk (S.ten.cyl V x' ⊓ S.ten.lcyl U y') = _ := S.rk_rect x' y'
  rw [h.tan.cyl, h.lcyl, g.rk_sp,max_eq_left hd.le,rect,rect,h.tan.rank,h.tan.rank]

lemma rect_sup (x : S.pred U) (y : S.pred V) :
    (p d).sp (S.ten.cyl V x ⊔ S.ten.lcyl U y) =
      (p d).sp (S.ten.cyl V x) ⊔ (p d).sp (S.ten.lcyl U y) := by
  have g := h.tan.good d
  symm
  refine eq_of_le_of_rk_ge (g.obs.le_sp_sup ..) ?_
  have a := rk_sup_add_rk_inf ((p d).sp (S.ten.cyl V x)) ((p d).sp (S.ten.lcyl U y))
  rw [← h.rect_inf hd] at a
  simp only [g.rk_sp] at a ⊢
  linarith [congrArg (max d 0 * ·) (rk_sup_add_rk_inf (S.ten.cyl V x) (S.ten.lcyl U y))]

end Drift

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
