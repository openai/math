module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import Mathlib.Analysis.Convex.PathConnected -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Star-shapedness of the negative-gap region

Both strict sides approach the zero set in each fixed slice.
All follows from just the axis value and radial homogeneity (so
holds even for times outside the specified interval).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon

set_option autoImplicit false

open Set Filter Topology

variable {k : ℕ∞} {s : Side} {g : GField} {I : Set ℝ} {h : Horizon}
variable (hh : IsHorizon k s g I h)
variable {t : ℝ} {v : X 3} {c : ℝ} {x : X 4}

include hh

lemma gap_axis (t : ℝ) : gap h (X.cons t 0) < 0 := /-impl-/ by
  rw [gap, rad_cons, len_zero, hh.axis]
  norm_num

lemma gap_shrink (hc : c ∈ Ico 0 1) (hx : gap h (X.cons t v) ≤ 0) :
    gap h (X.cons t (c • v)) < 0 := /-impl-/ by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]; exact hh.gap_axis t
  rcases hc.1.eq_or_lt with rfl | hp
  · rw [zero_smul]; exact hh.gap_axis t
  rw [gap, rad_cons, sub_nonpos] at hx
  rw [gap, rad_cons, len_smul, abs_of_pos hp, hh.radial_smul _ _ hp, sub_neg]
  exact (mul_lt_of_lt_one_left (len_pos.mpr hv) hc.2).trans_le hx

lemma gap_scale (hc : c ∈ Icc 0 1) (hx : gap h (X.cons t v) < 0) :
    gap h (X.cons t (c • v)) < 0 := /-impl-/ by
  rcases hc.2.eq_or_lt with rfl | hl
  · rwa [one_smul]
  exact hh.gap_shrink ⟨hc.1, hl⟩ hx.le

lemma connected_gap (t : ℝ) :
    IsConnected {v | gap h (X.cons t v) < 0} := /-impl-/ by
  have hs : StarConvex ℝ 0 {v | gap h (X.cons t v) < 0} :=
    starConvex_zero_iff.mpr fun _ hx _ hp hl => hh.gap_scale ⟨hp, hl⟩ hx
  exact (hs.isPathConnected (hh.gap_axis t)).isConnected

lemma connected_gap_spacetime :
    IsConnected {x | gap h x < 0} := /-impl-/ by
  let axis (t : ℝ) : X 4 := X.cons t 0
  refine ⟨⟨_, hh.gap_axis 0⟩, isPreconnected_of_forall (axis 0) ?_⟩
  intro x hx
  let t := x 0
  refine ⟨Set.range axis ∪ X.cons t '' {v | gap h (X.cons t v) < 0},
    union_subset (range_subset_iff.mpr hh.gap_axis) (image_subset_iff.mpr Subset.rfl),
    Or.inl (mem_range_self _), Or.inr ⟨x.tail, by simpa [t], X.cons_tail x⟩, ?_⟩
  exact IsPreconnected.union (axis t) (mem_range_self _) ⟨0, hh.gap_axis _, rfl⟩
    (isPreconnected_range (by unfold axis; fun_prop))
    ((hh.connected_gap t).2.image _ (by fun_prop))

-- begin internal

omit hh in
private lemma tends (x : X 4) :
    Tendsto (fun c : ℝ => X.cons (x 0) (c • X.tail x)) (𝓝 1) (𝓝 x) := by
  have h : Continuous (fun c : ℝ => X.cons (x 0) (c • X.tail x)) := by fun_prop
  simpa using h.tendsto 1

-- end internal

lemma frequently_gap_neg (hx : gap h x ≤ 0) :
    ∃ᶠ y in 𝓝 x, y 0 = x 0 ∧ gap h y < 0 := /-impl-/ by
  refine (tends x).frequently (((frequently_lt_nhds 1).and_eventually
    (le_mem_nhds zero_lt_one)).mono ?_)
  exact fun c hc => ⟨rfl, hh.gap_shrink ⟨hc.2, hc.1⟩ (by simpa)⟩

lemma frequently_gap_pos (hx : 0 ≤ gap h x) :
    ∃ᶠ y in 𝓝 x, y 0 = x 0 ∧ 0 < gap h y := /-impl-/ by
  refine (tends x).frequently ((frequently_gt_nhds 1).mono fun c hc => ⟨rfl, ?_⟩)
  by_contra! hyp
  have hp := zero_lt_one.trans hc
  apply hx.not_gt
  simpa [hp.ne'] using hh.gap_shrink ⟨inv_nonneg.mpr hp.le, inv_lt_one_of_one_lt₀ hc⟩ hyp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon
