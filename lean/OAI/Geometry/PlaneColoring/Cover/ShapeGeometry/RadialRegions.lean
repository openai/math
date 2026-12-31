module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircleSides

/-!
# Radial XOR regions

For a base circle and two "leg" circles centered nearby, use the base
center as origin. On each ray a closed XOR region forms an interval
from the point of radius 1 (or is empty).
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

open AffineMap

structure Frame where
  x : ℂ
  u : Bool → ℂ
  ne (b) : x ≠ u b
  lt (b) : dist x (u b) < 1

namespace Frame

variable (F : Frame) {y z : ℂ} {i : Bool}

/-- Closed XOR region; its strict version is `xorPattern`. -/
def region (i : Bool) : Set ℂ :=
  {z | z ∈ closedSide F.x (!i) ∧ ∀ b, z ∈ closedSide (F.u b) i}

abbrev core (i : Bool) := xorPattern F.x F.u i

lemma mem_core :
    z ∈ F.core i ↔ z ∈ side F.x (!i) ∧ ∀ b, z ∈ side (F.u b) i := by
  cases i <;> rfl

lemma core_region : F.core i ⊆ F.region i :=
  fun _ h => ⟨side_sub (F.mem_core.mp h).1, fun b => side_sub ((F.mem_core.mp h).2 b)⟩

lemma interior_region : interior (F.region i) = F.core i := by
  have e : F.region i = closedSide F.x (!i) ∩ ⋂ b, closedSide (F.u b) i := by
    ext; simp only [region, mem_ofPred, mem_inter_iff, mem_iInter]
  rw [e, interior_inter, interior_iInter_of_finite]
  ext z
  simp only [mem_inter_iff, mem_iInter, interior_side, mem_core]

lemma ne_base (hz : z ∈ F.region i) : z ≠ F.x := by
  rintro rfl
  cases i
  · exact (F.lt false).not_ge (hz.2 false)
  · have h : 1 ≤ dist F.x F.x := hz.1
    exact zero_lt_one.not_ge (h.trans_eq (dist_self _))

/-- Projection on the unit circle about x. -/
abbrev baseProj (z : ℂ) : ℂ := footPoint z F.x

lemma continuous_proj (hz : z ∈ F.region i) : ContinuousAt F.baseProj z :=
  continuousAt_const.add (((continuousAt_id.dist continuousAt_const).inv₀
    (dist_ne_zero.mpr (F.ne_base hz))).smul (continuousAt_id.sub continuousAt_const))

lemma fix_proj (hz : dist z F.x = 1) : F.baseProj z = z := by
  simp [baseProj, footPoint, hz]

/-- Ray to z at given radius. -/
abbrev radial (z : ℂ) : ℝ →ᵃ[ℝ] ℂ := lineMap F.x (F.baseProj z)

lemma radial_dist (hz : z ∈ F.region i) : F.radial z (dist z F.x) = z := by
  change dist z F.x • ((F.x + _) - F.x) + F.x = z
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr (F.ne_base hz)),
    one_smul, sub_add_cancel]

lemma dist_proj (hz : z ∈ F.region i) : dist (F.baseProj z) F.x = 1 := by
  have h := dist_pos.mpr (F.ne_base hz)
  rw [baseProj, footPoint, dist_eq_norm, add_sub_cancel_left, norm_smul,
    ← dist_eq_norm, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

lemma radial_at (hz : z ∈ F.region i) (r : ℝ) (hr : 0 < r) :
    dist (F.radial z r) F.x = r ∧ F.baseProj (F.radial z r) = F.baseProj z := by
  have e : F.radial z r - F.x = r • (F.baseProj z - F.x) := add_sub_cancel_right _ _
  have d : dist (F.radial z r) F.x = r := by
    rw [dist_eq_norm, e, norm_smul, ← dist_eq_norm, F.dist_proj hz, mul_one,
      Real.norm_of_nonneg hr.le]
  refine ⟨d, ?_⟩
  rw [baseProj, footPoint, d, e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, add_sub_cancel]

private lemma leg_smaller {r s : ℝ} (z) (b) (hr : 0 < r) (hs : r < s)
    (h : dist (F.radial z s) (F.u b) ≤ 1) : dist (F.radial z r) (F.u b) < 1 := by
  have m : F.radial z r ∈ openSegment ℝ (F.radial z 0) (F.radial z s) := by
    rw [← image_openSegment, openSegment_eq_Ioo (hr.trans hs)]
    exact ⟨_,⟨hr,hs⟩,rfl⟩
  rw [openSegment_symm, show F.radial z 0 = F.x from lineMap_apply_zero ..] at m
  change F.radial z r ∈ Metric.ball _ 1
  rw [← interior_closedBall']
  exact (convex_closedBall (F.u b) 1).openSegment_closure_interior_subset_interior
    (subset_closure h) (by rw [interior_closedBall']; exact F.lt b) m

lemma raySegment (hz : z ∈ F.region i) :
    F.radial z '' segment ℝ (dist z F.x) 1 = segment ℝ z (F.baseProj z) := by
  rw [image_segment, F.radial_dist hz,
    show F.radial z 1 = F.baseProj z from lineMap_apply_one ..]

lemma drag (hz : z ∈ F.region i) (hy : y ∈ segment ℝ z (F.baseProj z)) :
    y ∈ F.region i ∧ F.baseProj y = F.baseProj z ∧
      (y ≠ z → ∀ b, y ∈ side (F.u b) i) := by
  by_cases e : y = z
  · subst y; exact ⟨hz, rfl, fun ne => (ne rfl).elim⟩
  suffices h : y ∈ closedSide F.x (!i) ∧ F.baseProj y = F.baseProj z ∧
      ∀ b, y ∈ side (F.u b) i from
    ⟨⟨h.1,fun b => side_sub (h.2.2 b)⟩,h.2.1,fun _ => h.2.2⟩
  have hd := dist_pos.mpr (F.ne_base hz)
  rw [← F.raySegment hz] at hy
  obtain ⟨r,hr,rfl⟩ := hy
  have ne : r ≠ dist z F.x := by rintro rfl; exact e (F.radial_dist hz)
  cases i
  · have le : dist z F.x ≤ 1 := hz.1
    rw [segment_eq_Icc le] at hr
    have g := F.radial_at hz r (hd.trans_le hr.1)
    refine ⟨g.1.trans_le hr.2,g.2,fun b => ?_⟩
    change 1 < dist (F.radial z r) (F.u b)
    refine lt_of_not_ge ?_
    intro hb
    have d := F.leg_smaller z b hd (hr.1.lt_of_ne ne.symm) hb
    rw [F.radial_dist hz] at d
    exact d.not_ge (hz.2 b)
  · have le : 1 ≤ dist z F.x := hz.1
    rw [segment_symm, segment_eq_Icc le] at hr
    have rp := zero_lt_one.trans_le hr.1
    have g := F.radial_at hz r rp
    exact ⟨hr.1.trans_eq g.1.symm,g.2,
      fun b => F.leg_smaller z b rp (hr.2.lt_of_ne ne)
        (by rw [F.radial_dist hz]; exact hz.2 b)⟩

lemma proj_region (hz : z ∈ F.region i) : F.baseProj z ∈ F.region i :=
  (F.drag hz (right_mem_segment ..)).1

lemma drag_open (hz : z ∈ F.region i) (hne : z ≠ F.baseProj z) :
    openSegment ℝ z (F.baseProj z) ⊆ F.core i := by
  intro y hy
  obtain ⟨m,e,h⟩ := F.drag hz (openSegment_subset_segment _ _ _ hy)
  have ne : y ≠ z := by rintro rfl; exact hne (left_mem_openSegment_iff.mp hy)
  refine F.mem_core.mpr ⟨side_iff.mpr ⟨m.1,fun eq => hne ?_⟩, h ne⟩
  rw [F.fix_proj eq] at e
  rw [e] at hy
  exact right_mem_openSegment_iff.mp hy

def OnLeg (z : ℂ) : Prop :=
  ∃ b, dist z (F.u b) = 1

lemma end_of_leg (hz : z ∈ F.region i) (hy : y ∈ segment ℝ z (F.baseProj z))
    (h : F.OnLeg y) : y = z := by
  obtain ⟨b,h⟩ := h
  by_contra e
  exact side_ne ((F.drag hz hy).2.2 e b) h

private lemma ray_segment (hz : z ∈ F.region i) (hy : y ∈ F.region i)
    (e : F.baseProj y = F.baseProj z)
    (d : dist y F.x ∈ segment ℝ (dist z F.x) 1) :
    y ∈ segment ℝ z (F.baseProj z) := by
  rw [← F.raySegment hz]
  exact ⟨_,d,by unfold radial; rw [← e]; exact F.radial_dist hy⟩

lemma leg_segment (hz : z ∈ F.region i) (hl : F.OnLeg z)
    (hy : y ∈ F.region i) (e : F.baseProj y = F.baseProj z) :
    y ∈ segment ℝ z (F.baseProj z) := by
  suffices h : dist y F.x ∈ segment ℝ (dist z F.x) 1 ∨
      dist z F.x ∈ segment ℝ (dist y F.x) 1 by
    rcases h with h|h
    · exact F.ray_segment hz hy e h
    · obtain rfl := F.end_of_leg hy (F.ray_segment hy hz e.symm h) hl
      exact left_mem_segment ..
  cases i
  · have dy : dist y F.x ≤ 1 := hy.1
    have dz : dist z F.x ≤ 1 := hz.1
    rw [segment_eq_Icc dz, segment_eq_Icc dy]
    exact (le_total _ _).imp (fun h => ⟨h,dy⟩) (fun h => ⟨h,dz⟩)
  · have dy : 1 ≤ dist y F.x := hy.1
    have dz : 1 ≤ dist z F.x := hz.1
    rw [segment_symm, segment_eq_Icc dz, segment_symm, segment_eq_Icc dy]
    exact (le_total _ _).imp (fun h => ⟨dy,h⟩) (fun h => ⟨dz,h⟩)

end Frame
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
