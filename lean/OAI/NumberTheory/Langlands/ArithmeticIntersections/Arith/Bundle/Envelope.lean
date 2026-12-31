module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor

/-!
# Envelope capacity increment estimate

Suppose `Q` neutral, `Y` a saturated cut of `Q`, `u,v` negative lines, with
`w + v.deg ≥ 0`. Suppose `N` a neutral cut transverse to `Y`, with
`v.N ⊆ Y ∨ u.Q`. We bound the capacity increase at `w` in passing
from `Y` to `Y ∨ u.Q`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [R.Coherent]
  (Q : R.Bundle) {Y N : Sb Q.obj} {u v : R.UnitForm} {w : ℝ}

private theorem deg_sub_envelope (hq : NeutralObj Q.obj) (hy : IsBundle Y.quot)
    (hu : u ≤ 0) {W : Sb Q.obj} (h : Y ≤ W) (h' : W ≤ Y ⊔ Q.dark u) :
    R.deg W.obj ≤ u.deg * (R.rk W.obj - R.rk Y.obj) := by
  let t := -u.deg
  have ht : t + u.deg = 0 := neg_add_cancel _
  have he : W ⊔ Q.dark u = Y ⊔ Q.dark u :=
    le_antisymm (sup_le h' le_sup_right) (sup_le_sup_right h _)

  have hw : R.chi t W.obj ≤ R.chi t Y.obj - R.chi 0 Y.obj := by
    have hn : R.chi t (W ⊓ Q.dark u).obj ≤ 0 := by
      apply le_trans (R.chi_le_capacity_obj t inf_le_right)
      rw [Q.capacity_dark hu, ht, hq.capacity, max_self, zero_mul]
    have h₁ := R.chi_sup_add_chi_inf t W (Q.dark u)
    have h₂ := R.chi_sup_add_chi_inf t Y (Q.dark u)
    rw [he] at h₁
    rw [inf_comm, ← Q.eclipse_sat hu Y hy, Form.chi_eclipse hu, ht] at h₂
    linarith only [hn, h₁, h₂]
  dsimp only [chi, t] at hw
  linarith only [hw]

private theorem chi_sup_eclipse (hn : NeutralObj N.obj) (hv : v ≤ 0)
    (h : 0 ≤ w + v.deg) (W : Sb Q.obj) :
    R.chi w W.obj ≤ R.chi w (W ⊔ v.eclipse N).obj := by
  have h' : R.chi w (W ⊓ v.eclipse N).obj ≤ R.chi w (v.eclipse N).obj := by
    apply le_trans (R.chi_le_capacity_obj w inf_le_right)
    rw [Form.capacity_eclipse hv, hn.capacity, max_eq_left h, Form.chi_eclipse hv, hn.chi]
  linarith only [h', R.chi_sup_add_chi_inf w W (v.eclipse N)]

theorem capacity_envelope (hq : NeutralObj Q.obj) (hy : IsBundle Y.quot)
    (hn : NeutralObj N.obj) (hyn : Y ⊓ N = ⊥)
    (hu : u ≤ 0) (hv : v ≤ 0) (hw : 0 ≤ w + v.deg)
    (h : v.eclipse N ≤ Y ⊔ Q.dark u) :
    R.capacity w (Y ⊔ Q.dark u).obj - R.capacity w Y.obj ≤
      -R.deg Y.obj + w * (R.rk Q.obj - R.rk Y.obj) + u.deg * R.rk N.obj := by
  have nonpos {u : R.UnitForm} (hu : u ≤ 0) : u.deg ≤ 0 := by
    apply le_trans (Form.deg_mono (show u ≤ R.unit.form from hu))
    rw [deg_form]
    exact R.deg_unit.le
  have hw0 : 0 ≤ w := hw.trans (add_le_of_nonpos_right (nonpos hv))
  refine sub_le_iff_le_add.mpr (R.capacity_obj_le fun V hV => ?_)
  let W := V ⊔ Y ⊔ v.eclipse N
  have hv' : R.chi w V.obj - R.capacity w Y.obj ≤ R.chi w W.obj - R.chi w Y.obj := by
    suffices R.chi w V.obj - R.capacity w Y.obj ≤ R.chi w (V ⊔ Y).obj - R.chi w Y.obj from
      this.trans (sub_le_sub_right (Q.chi_sup_eclipse hn hv hw _) _)
    linarith only [R.chi_sup_add_chi_inf w V Y, R.chi_le_capacity_obj w
      (inf_le_right (a := V) (b := Y))]
  refine sub_le_iff_le_add.mp (hv'.trans ?_)
  have hyw : Y ≤ W := le_sup_right.trans le_sup_left
  have hr : R.rk N.obj ≤ R.rk W.obj - R.rk Y.obj := by

    have h' : Y ⊓ v.eclipse N = ⊥ :=
      bot_unique ((inf_le_inf le_rfl (v.eclipse_le N)).trans_eq hyn)
    rw [← Form.rk_eclipse hv N, le_sub_iff_add_le', ← R.rk_sup_add_rk_inf, h', R.rk_bot, add_zero]
    exact R.rk_mono (sup_le hyw le_sup_right)
  have hd : R.deg W.obj ≤ u.deg * R.rk N.obj :=
    (Q.deg_sub_envelope hq hy hu hyw (sup_le (sup_le hV le_sup_left) h)).trans
      (mul_le_mul_of_nonpos_left hr (nonpos hu))
  unfold chi
  linarith only [hd, mul_le_mul_of_nonneg_left (R.rk_le W) hw0]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
