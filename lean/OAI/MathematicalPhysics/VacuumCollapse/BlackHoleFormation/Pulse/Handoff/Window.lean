module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Dilation windows in the far regions

`GoodSize.futureWindow`, `GoodSize.pastWindow` collect the coordinate bounds in
the zoomed chart used by `skyErr`. Here we also record a few shared facts about
the domains and about pullbacks between the charts of the handoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {A T c : ℝ} {z : V 4}

lemma adv_cont (hx : 0 < x z) : ContinuousAt advanced z :=
  (continuous_apply _).continuousAt.add
    ((contDiffAt_vShift hx).continuousAt.comp continuous_x.continuousAt)

lemma zone_mem_nhds (hz : z ∈ zone T) : zone T ∈ 𝓝 z :=
  inter_mem ((continuous_apply _).continuousAt (gt_mem_nhds hz.1)) (inter_mem
    (continuous_x.continuousAt (isOpen_Ioo.mem_nhds hz.2.1))
    (adv_cont hz.2.1.1 (lt_mem_nhds hz.2.2)))

lemma past_mem_nhds (hz : z ∈ pastZone A T) : pastZone A T ∈ 𝓝 z := by
  have ht := (continuous_apply 0).continuousAt (x := z)
  have hx := continuous_x.continuousAt (x := z)
  exact inter_mem (ht (lt_mem_nhds hz.1)) (inter_mem (hx (lt_mem_nhds hz.2.1)) (inter_mem
    (((ht.sub continuousAt_const).mul hx) (gt_mem_nhds hz.2.2.1))
    ((ht.sub ((contDiffAt_vShift hz.2.1).continuousAt.comp hx)) (gt_mem_nhds hz.2.2.2))))

lemma sky_mem_nhds {D : ℝ} (hz : z ∈ skyZone D T) : skyZone D T ∈ 𝓝 z := by
  have ht := (continuous_apply 0).continuousAt (x := z)
  have hx := continuous_x.continuousAt (x := z)
  exact inter_mem (ht (gt_mem_nhds hz.1)) (inter_mem (hx (lt_mem_nhds hz.2.1))
    (((continuousAt_const.sub ht).mul hx) (gt_mem_nhds hz.2.2)))

lemma slab_subset_zone : InSlab ⊆ zone 0.02 := by
  rintro z ⟨ht, hx⟩
  refine ⟨ht.2.trans (by norm_num), ⟨hx.1, hx.2.trans (by norm_num)⟩, ?_⟩
  unfold advanced
  linarith only [ht.1, hx.2, vShift_ge hx.1]

/-- Geometry of a zoomed point. -/
structure Window (A c : ℝ) (z : V 4) : Prop where
  large : A < c
  depth : x z ∈ Ioo 0 2
  zoomed : x (zoom c⁻¹ z) ∈ Ioo 0 1.3
  scale : x (zoom c⁻¹ z) = c * x z
  bound : ‖zoom c⁻¹ z‖ ≤ 10
  inv : zoom c (zoom c⁻¹ z) = z

private lemma window (h : GoodSize A) {d : ℝ}
    (hx : x z ∈ Ioo 0 2)
    (hd : 1.1 * A < d)
    (hb : d * x z < 1.2)
    (ht₁ : -d ≤ z 0)
    (ht₂ : z 0 ≤ 4 * A + d)
    (hc : d ∈ Ioo (0.99 * c) (1.01 * c)) :
    Window A c z := by
  have hlarge : A < c := by linarith only [hd, hc.2, h.pos]
  have hp := h.pos.trans hlarge
  have hs : c * x z < 1.3 := by linarith only [mul_lt_mul_of_pos_right hc.1 hx.1, hb]
  have hs' : c⁻¹⁻¹ * x z < 2 := by rw [inv_inv]; linarith only [hs]
  have he : x (zoom c⁻¹ z) = c * x z := by rw [x_zoom hx.2 hs', inv_inv]
  have hz : x (zoom c⁻¹ z) ∈ Ioo 0 1.3 := by rw [he]; exact ⟨mul_pos hp hx.1, hs⟩
  refine ⟨hlarge, hx, hz, he, ?_, ?_⟩
  · rw [← tx_sp (zoom c⁻¹ z), norm_tx, zoom_time]
    apply max_le
    · rw [Real.norm_eq_abs, inv_mul_eq_div, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
      exact ⟨by linarith only [ht₁, hc.2, hp], by linarith only [ht₂, hc.2, hlarge, hp]⟩
    · refine (norm_le_rad _).trans ?_
      rw [← two_sub_x]; linarith only [hz.1]
  · simpa only [inv_inv] using zoom_inv hx.2 hs' (inv_ne_zero hp.ne')

lemma GoodSize.futureWindow (h : GoodSize A) (ht : T ≤ 0.02)
    (hz : z ∈ skyZone (4 * A) T) (hc : 4 * A - z 0 ∈ Ioo (0.99 * c) (1.01 * c)) :
    Window A c z := by
  have hx := (h.future_props ht hz).1
  refine window h ⟨hz.2.1, hx.trans (by norm_num)⟩ ?_ hz.2.2 ?_ ?_ hc <;>
    linarith only [h.large, hz.1, ht]

lemma GoodSize.pastWindow (h : GoodSize A)
    (hz : z ∈ pastZone A T) (hc : z 0 - 4 * A ∈ Ioo (0.99 * c) (1.01 * c)) :
    Window A c z := by
  refine window h ⟨hz.2.1, (h.past_small hz).trans (by norm_num)⟩ ?_
    (hz.2.2.1.trans (by norm_num)) ?_ ?_ hc <;>
    linarith only [h.pos, hz.1]

lemma undo_pullback {f g : V 4 → V 4}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (he : ∀ᶠ y in 𝓝 z, g (f y) = y) (m : V 4 → Mat 4 4) :
    Coord.pullback f (Coord.pullback g m) z = m z := by
  rw [← Coord.pullback_comp (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact ((Coord.pullback_congr (f := g ∘ f) (f' := id) he m).eq_of_nhds).trans
    (congrFun (Coord.pullback_id m) z)

lemma radial_back (a : V 3) (m) (hx : x z ∈ Ioo 0 2) :
    Coord.pullback (radial a) (back a m) z = m z :=
  undo_pullback (contDiffAt_radial a hx)
    (contDiffAt_radInv a ((transition a).map_source hx))
    ((transition a).eventually_left_inverse hx) _

lemma back_radial (a : V 3) (m) (hx : x z ∈ Ioo 0 2) :
    back a (Coord.pullback (radial a) m) z = m z :=
  undo_pullback (contDiffAt_radInv a hx)
    (contDiffAt_radial a ((transition a).map_target hx))
    ((transition a).eventually_right_inverse hx) _

private lemma at_past (T : ℝ) {b : ℝ} (hb : 0 < b)
    (ht : 5.2 * A < z 0) (hx : x z = 0) :
    ∀ᶠ y in 𝓝 z, 5.2 * A < y 0 ∧ (y 0 - 4 * A) * x y < b ∧
      (0 < x y → y ∈ pastZone A T) := by
  have ct := (continuous_apply 0).continuousAt (x := z)
  have cx := continuous_x.continuousAt (x := z)
  have hm : (z 0 - 4 * A) * x z < min 1.005 b := by rw [hx, mul_zero]; exact lt_min (by norm_num) hb
  have hv : ∀ᶠ w in 𝓝 (x z), 0 < w → z 0 + 1 - T < vShift w := by
    rw [hx]
    exact eventually_nhdsWithin_iff.mp
      (tendsto_vShift.eventually (eventually_gt_atTop _))
  filter_upwards [ct (Ioi_mem_nhds ht),
    ((ct.sub continuousAt_const).mul cx) (Iio_mem_nhds hm),
    ct (Iio_mem_nhds (lt_add_one _)), cx.eventually hv] with y ht hm ht' hv
  exact ⟨ht, (lt_min_iff.mp hm).2, fun hw => ⟨ht, hw, (lt_min_iff.mp hm).1,
    sub_lt_comm.mp ((sub_lt_sub_right ht' T).trans (hv hw))⟩⟩

/-- A thin past collar near any fixed point of past null infinity. -/
lemma past_collar {b : ℝ} (T : ℝ) (hb : 0 < b)
    (hz : 5.2 * A < z 0) (hx : x z = 0) :
    ∀ᶠ y in 𝓝 z, 0 < x y → y ∈ pastZone A T ∧ (y 0 - 4 * A) * x y < b := by
  exact (at_past T hb hz hx).mono fun _ h h' => ⟨h.2.2 h', h.2.1⟩

lemma past_nhds (ht : 5.2 * A < z 0) (hx : x z = 0) :
    ∀ᶠ y in 𝓝 z, 5.2 * A < y 0 ∧ (y 0 - 4 * A) * x y < 1.005 ∧
      (0 < x y → y ∈ pastZone A 0.02) :=
  at_past _ (by norm_num) ht hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
