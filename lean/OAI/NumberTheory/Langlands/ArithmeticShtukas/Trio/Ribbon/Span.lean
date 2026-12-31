module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Pivot
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.TightLink

/-!
# Ribbon radix, crossing and depth estimates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

namespace Ribbon
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio}
  (r : c.Ribbon) (V : c.A.N) {a b s : ℝ}

/-- Radix indexed in thickness units. -/
abbrev rad (a s : ℝ) := r.needle V a (c.d.P * s)

variable [HavePrior]

omit [HavePrior] in
lemma panel_mass (ha : 0 ≤ a) : (r.panel a).f.mass = a * r.b.mass :=
  (r.b.layer_mass a).trans (by rw [max_eq_right ha])

lemma slot_rank (h : c.A.W.rank V = r.b.mass⁻¹) (ha : 0 ≤ a) :
    c.A.W.rank (r.slot V a) = a := by
  unfold slot Plate.slot
  rw [c.A.R.rank_tensor, h, Plate.rank, panel_mass r ha,mul_inv_cancel_right₀ r.b.mass_pos.ne']

lemma catches (ha : 0 < a) (hb : a < b) (z y : c.Pt) {q}
    (h : c.D.Close z y q) {t} (ht : 0 < t) (hl : t < q*(b-a)) :
    (r.panel b).Catch (r.panel a) z y t := by
  apply Plate.catch_of_ker ht (r.le hb.le)
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (c.d.P*b).toNNReal,
    eventually_ge_atTop (r.panel b).size] with w hw hw'
  have e (a) (ha : 0 < a) (hw : (r.panel a).size ≤ w) :
      c.lvl.D.sub.incl (c.J.incl (c.lift ((r.panel a).kernel w))) =
        c.atlas.label.kernel w ((r.b.box ha).bar r.b.meas) := by
    rw [c.incl ((r.panel a).ker_cover hw)]
    exact c.tape.onWires.incl_kernel ..
  refine (c.L.link ht).e.mono (c.rhythm z.property y.property h
    (i := r.b.box (ha.trans hb)) (j := r.b.box ha) rfl hb r.b.meas r.stable
    ((Real.le_coe_toNNReal _).trans_lt (show _ < (w : ℝ) from hw))
    (c.atlas.tapeValid.neutral w.2) _ _
    (e b _ hw') (e a _ ((Plate.size_le (r.le hb.le)).trans hw')) ht ?_)
  change _ < (b-a)*r.b.band.lower*q
  rwa [r.b.lower,mul_one,mul_comm]

lemma rad_lower (ha : 0 < a) (hs : a ≤ s) (z) {t} (ht : 0 < t) :
    ((c.EV t).map (r.rad V a s z)).range ≤ (tau (c.val z * (s-a)) _).range := by
  have h := c.A.R.cyl_mono V ((r.panel a).shift_lower z ht _ (r.b.layer_le_profile ha)
    (mul_nonneg c.d.P_pos.le (ha.le.trans hs)))
  have e : (r.b.box ha).lowerDepth c.d.p (c.d.P * s) * c.rate z = c.val z * (s-a) := by
    change max (c.d.P*s - a*c.d.P) 0 * r.b.band.lower * (c.val z / c.d.P) = _
    rw [mul_comm a,← mul_sub, max_eq_left (mul_nonneg c.d.P_pos.le (sub_nonneg.mpr hs)),
      r.b.lower,mul_one]
    have := c.d.P_pos.ne'
    field_simp
  rw [e,c.A.R.cyl_range,c.A.R.cyl_range,Active.wr_passive,Cloud.Central.wr'] at h
  exact h

lemma rad_upper (ha : 0 < a) (hs : 0 ≤ s) (z) {t} (ht : 0 < t) :
    (tau (c.val z * (s+a) * r.b.band.upper) _).range ≤
      ((c.EV t).map (r.rad V a s z)).range := by
  have h := c.A.R.cyl_mono V ((r.panel a).shift_upper z ht _ (r.b.layer_le_profile ha)
    (mul_nonneg c.d.P_pos.le hs))
  have e : (r.b.box ha).upperDepth c.d.p (c.d.P * s) * c.rate z =
      c.val z * (s+a) * r.b.band.upper := by
    change (c.d.P*s + a*c.d.P) * r.b.band.upper * (c.val z / c.d.P) = _
    rw [mul_comm a, ← mul_add]
    have := c.d.P_pos.ne'
    field_simp
  rw [e,c.A.R.cyl_range,c.A.R.cyl_range,Active.wr_passive,Cloud.Central.wr'] at h
  exact h

lemma rad_cost (h : r.Whole) (hV : c.A.W.rank V = r.b.mass⁻¹)
    (hs : 0 ≤ s) (ha : s ≤ a) (z) {t} (ht : 0 < t) :
    c.cost t (r.rad V a s z) ≤ t*s := by
  obtain ⟨d,hd,rfl⟩ : ∃ d, 0 ≤ d ∧ a = d+s :=
    ⟨a-s, sub_nonneg.mpr ha, (sub_add_cancel ..).symm⟩
  unfold rad needle Plate.needle
  let P := r.panel (d+s)
  let Q := r.panel s
  let R := c.residue (P.operator (c.d.P*s))
  let J := c.residue (Q.projection P.size)
  have k := mul_nonneg c.d.P_pos.le hs
  rw [c.cost_tensor,hV, ← div_eq_mul_inv,div_le_iff₀ r.b.mass_pos, mul_assoc]
  refine ((P.tracks_shift k).cost z ht).trans (mul_le_mul_of_nonneg_left ?_ ht.le)
  have e : c.S.ran R = c.S.ker J :=
    (c.tightLaws.origin (c.uses _) (c.uses _) c.travel c.label h).ran hd hs
  have eq : rk R = rk J :=
    (Slot.arrow_len (c.residueLaw.endom_arrow (c.uses _) _ k)).trans
      (Slot.arrow_len (c.residueLaw.proj_arrow (Plate.size_le (r.le ha)))).symm
  calc
    rk (c.S.ker R) = rk (c.S.ran J) := by
      apply add_right_cancel (b := rk (c.S.ran R))
      exact (c.S.len.ker_add_ran R).trans (eq.trans
        (by rw [e,add_comm]; exact (c.S.len.ker_add_ran J).symm))
    _ ≤ c.S.mass (c.tape.tight Q.f) := rk_mono le_top
    _ = _ := (c.rank_G _).symm.trans (Q.rank.trans (r.panel_mass hs))

end Ribbon

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
