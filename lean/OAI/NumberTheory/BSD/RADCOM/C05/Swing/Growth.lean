module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Stock
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic

/-! Growth and lane conclusions for the best degree. -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull.Best
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory OAI.NumberTheory.ShaFiniteness

variable {B : Energy.Blocks} {v : Dims B} {O : Orchard v} {P : O.Path} {H : P.Hull}
variable (g : H.Best) {f : F H.L}
include g

lemma ceil (hf : H.data.FinReg f) (t : ℝ) :
    O.Ceil (len (Flags.cut f t)) (H.data.deg (Flags.cut f t)) :=
  (g.limits (hf.reg t)).ceil g.toBasic

lemma slab_le (hf : H.data.FinReg f) (t : ℝ) :
    H.data.slab f t ≤ dist (Flags.cut f t) (Flags.cut (0 : F H.L) t) • O.ceiling := by
  have hc := g.ceil hf t
  rw [Deg.slab, cut_zero]
  split
  · rw [dist_eq_d1, d1_of_le le_top, H.len_top g.toBasic,
      show H.data.deg ⊤ = _ from g.top]
    exact hc.relative
  · rw [dist_eq_d1, d1_of_ge bot_le, len_bot, sub_zero, sub_zero]
    exact hc.upper

lemma growth : H.data.Growth := by
  refine ⟨O.cost, ?_⟩
  intro f hf
  have h := integral_mono (g.ebase.adm hf).integrable
    ((integrable_dist_cut f 0).smul_const O.ceiling) (g.slab_le hf)
  rw [integral_smul_const, integral_dist_cut] at h
  have hs : d1 f 0 ≤ size f := by
    have := d1_le f 0
    rw [rate_F, total, H.len_top g.toBasic, Real.sqrt_one, one_mul] at this
    exact this
  rw [mul_comm, mul_smul]
  exact h.trans (smul_le_smul_of_nonneg_right hs O.ceiling_nonneg)

public theorem system : H.data.ESystem where
  toEBase := g.ebase
  growth := g.growth
  closed := g.closed

lemma nonpos (hf : H.data.FinReg f) {X : Form v} (hx : 0 ≤ X)
    (hp : ∀ a, X.dot (O.g a) = 0) : X.dot (H.data.fd f) ≤ 0 := by
  let L := X.dot.toContinuousLinearMap
  change L (∫ t, H.data.slab f t) ≤ 0
  rw [← L.integral_comp_comm (g.ebase.adm hf).integrable]
  apply integral_nonpos
  intro t
  change X.dot (H.data.slab f t) ≤ 0
  have h := (g.ceil hf t).perp X hx hp
  rw [Deg.slab]
  split
  · rw [map_sub, show H.data.deg ⊤ = _ from g.top, O.whole_perp hp, sub_zero]
    exact h
  · rwa [sub_zero]

public theorem lanes : (H.band g.toBasic).Lanes where
  total := H.len_top g.toBasic
  len_block := H.len_piece g.toBasic
  block_reg a := H.regular_cut (P.named_piece {a})
  block_deg a := (g.piece {a}).trans (g.path_d_piece P a)
  top_deg := g.top
  fd_nonpos hx hp _ hf := g.nonpos hf hx hp

end OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull.Best
