module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.CapArc
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Comparing caps

Suppose the stripe (strict symmetric difference) between two caps is
confined to one color near a cap endpoint. The color-diameter bound
forces a nearby endpoint of the second cap.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

def Split (y z w : ℂ) : Prop :=
  dist w y < 1 ∧ 1 < dist w z ∨ 1 < dist w y ∧ dist w z < 1

namespace Cap

variable {x y z : ℂ} (C : Cap x y) (D : Cap x z) (i : Bool)

private theorem between {a b : ℝ} (hab : a < b)
    (ha : 1 ≤ dist (x + ray (C.angle i a)) z)
    (hb : dist (x + ray (C.angle i b)) z ≤ 1) :
    ∃ t ∈ Icc a b, ray (C.angle i t) = D.dir i := by
  obtain ⟨u, ⟨ul,uh⟩, he⟩ := D.angle_lift i hb
  have h (t : ℝ) : ray (C.angle i t) = ray (D.angle i (u + t - b)) := by
    apply shift he.symm
    cases i <;> simp [angle] <;> ring
  have hlu : u + a - b ≤ 0 := by
    by_contra! hh
    rw [h] at ha
    exact (D.inside i hh (by linarith)).not_ge ha
  refine ⟨b-u, ⟨by linarith, by linarith⟩, ?_⟩
  rw [h, show u + (b - u) - b = 0 by ring]
  rfl

private theorem gap (H : Cover) (c : Color) {a b : ℝ}
    (hl : 1 < b-a) (hu : b-a ≤ 3) :
    ∃ t ∈ Icc a b, x + ray (C.angle i t) ∉ H c := by
  let f := fun t => x + ray (C.angle i t)
  by_contra! h
  have hf : Continuous f := by cases i <;> unfold f <;> simp only [angle, cond] <;> fun_prop
  have he : dist (f b) (f a) ≤ 1 := H.dist_le_one
    (isPreconnected_Icc.image f hf.continuousOn)
    (image_subset_iff.mpr h)
    (mem_image_of_mem _ (right_mem_Icc.mpr (by linarith)))
    (mem_image_of_mem _ (left_mem_Icc.mpr (by linarith)))
  have e : |C.angle i b - C.angle i a| = b-a := by
    rw [C.abs_angle_sub_angle, abs_of_pos (by linarith)]
  dsimp [f] at he
  rw [dist_add_left] at he
  exact ((one_lt_dist_ray (e.trans_le hu)).mpr (e.trans_gt hl)).not_ge he

theorem close (H : Cover) (c : Color) (hl : 2 < C.b - C.a)
    (stripe : ∀ s, Split y z (x + ray s) → 1 < dist (ray s) (C.dir (!i)) →
      x + ray s ∈ H c) :
    dist (C.dir i) (D.dir i) ≤ 1 := by
  by_contra! h
  obtain ⟨s, ⟨s₁,s₂⟩, he⟩ := exists_ray_eq_Ico (C.angle i 0 - 3)
    (show ‖D.dir i‖ = 1 from norm_ray _)
  have hs : |C.angle i 0 - s| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs' : 1 < |C.angle i 0 - s| := (one_lt_dist_ray hs).mp (by rwa [he])
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hs'
    (lt_min (show (1:ℝ) < 3/2 by norm_num) (show 1 < C.b - C.a - 1 by linarith)))
  rw [lt_min_iff, lt_min_iff] at hr'
  obtain ⟨a, ⟨al,au⟩, ha⟩ := C.gap i H c (a := -r) (b := -(r-1)/2) (by linarith) (by linarith)
  obtain ⟨b, ⟨bl,bu⟩, hb⟩ := C.gap i H c (a := (r-1)/2) (b := r) (by linarith) (by linarith)
  have da : 1 ≤ dist (x + ray (C.angle i a)) z := by
    by_contra! hd
    exact ha (stripe _ (.inr ⟨C.outside i (by linarith) (by linarith), hd⟩)
      (C.separate i (by linarith) (by linarith)))
  have db : dist (x + ray (C.angle i b)) z ≤ 1 := by
    by_contra! hd
    exact hb (stripe _ (.inl ⟨C.inside i (by linarith) (by linarith), hd⟩)
      (C.separate i (by linarith) (by linarith)))
  obtain ⟨t, ⟨tl,tu⟩, ht⟩ := C.between D i (by linarith) da db
  have hu : |C.angle i 0 - C.angle i t| ≤ r := by
    rw [C.abs_angle_sub_angle, abs_le]
    constructor <;> linarith
  have d := (dist_ray_lt_iff (hu.trans (by linarith)) hs).mpr (hu.trans_lt hr'.1)
  rw [he, ht] at d
  exact lt_irrefl _ d

end Cap
end OAI.Geometry.PlaneColoring.Cover.Ribbon
