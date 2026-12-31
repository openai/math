module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Cap
public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Caps and short arcs
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon
namespace Cap

variable {x y : ℂ} {s t : ℝ}

/-- Shift an equality of rays. -/
theorem shift {s' t' : ℝ} (h : ray s = ray t) (h' : s'-s = t'-t) : ray s' = ray t' := by
  calc ray s' = ray (s + (s' - s)) := by rw [add_sub_cancel]
    _ = ray (t + (t' - t)) := by rw [ray_add, ray_add, h, h']
    _ = ray t' := by rw [add_sub_cancel]

variable (C : Cap x y)

include C in
theorem trace_inside (A : ShortArc) (h : ∀ i, dist (A.tip x i) y ≤ 1)
    {w : ℂ} (hw : w ∈ A.trace x) : dist w y ≤ 1 := by
  obtain ⟨s, ⟨s₁,s₂⟩, hs⟩ := C.lift_le (s := A.start) (h false)
  obtain ⟨t, ⟨t₁,t₂⟩, ht⟩ := C.lift_le (s := A.stop) (h true)
  obtain ⟨u, ⟨u₁,u₂⟩, rfl⟩ := hw
  have hst : s + A.len = t := by
    apply ray_inj
    · rw [abs_lt]; constructor <;> linarith [C.hi,A.short,A.pos]
    · rw [ht, ShortArc.stop, ray_add, ray_add, hs]
  have eq : ray (s + (u-A.start)) = ray u := shift hs (by ring)
  dsimp
  rw [← eq]
  apply C.dist_le_of_mem
  unfold ShortArc.stop at u₂
  constructor <;> linarith

include C in
theorem antipode_outside (A : ShortArc) (h : ∀ i, dist (A.tip x i) y ≤ 1)
    {w : ℂ} (hw : w ∈ A.antipode.trace x) : 1 < dist w y := by
  by_contra! hd
  have hd' := C.trace_inside A h (w := x + (x-w)) (by simpa using A.antipode.antipode_mem hw)
  obtain ⟨u,-,rfl⟩ := hw
  obtain ⟨s, ⟨s₁,s₂⟩, hs⟩ := C.lift_le hd
  obtain ⟨t, ⟨t₁,t₂⟩, ht⟩ := C.lift_le (s := u+3) (by simpa using hd')
  have : s+3 = t := by
    apply ray_inj
    · rw [abs_lt]; constructor <;> linarith [C.hi]
    · rw [ht, ray_add_three, ray_add_three, hs]
  linarith [C.hi]

variable (i : Bool)

theorem first (A : ShortArc) (hs : s ∈ Icc A.start A.stop) (h : C.dir i = ray s)
    (hne : A.ends i ≠ s) : 1 < dist (A.tip x i) y := by
  let t := - |A.ends i - s|
  have tl : -(3/2) ≤ t := by unfold t; linarith [A.abs_lt (A.ends_mem i) hs]
  have tu : t < 0 := neg_neg_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have he : C.angle i t - C.angle i 0 = A.ends i - s := by
    rcases hs with ⟨_,_⟩
    dsimp [t]
    cases i <;> simp only [angle, ShortArc.ends, cond]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  rw [ShortArc.tip, ← shift h he]
  exact C.outside i tl tu

theorem second (A : ShortArc) (hs : s ∈ Icc A.start A.stop) (h : C.dir i = ray s)
    (hne : A.ends (!i) ≠ s) : dist (A.tip x (!i)) y < 1 := by
  let t := |A.ends (!i) - s|
  have tl : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hne)
  have tu : t < C.b - C.a := by unfold t; linarith [A.abs_lt (A.ends_mem (!i)) hs,C.lo]
  have he : C.angle i t - C.angle i 0 = A.ends (!i) - s := by
    rcases hs with ⟨_,_⟩
    dsimp [t]
    cases i <;> simp only [angle, ShortArc.ends, cond, Bool.not_false, Bool.not_true]
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  rw [ShortArc.tip, ← shift h he]
  exact C.inside i tl tu

theorem bracket (A : ShortArc) (h : x + C.dir i ∈ A.trace x) :
    1 ≤ dist (A.tip x i) y ∧ dist (A.tip x (!i)) y ≤ 1 := by
  obtain ⟨s,hs,e⟩ := h
  have he := (add_left_cancel e).symm
  constructor
  · by_cases h : A.ends i = s
    · rw [ShortArc.tip,h,← he,C.dist_dir]
    exact (C.first i A hs he h).le
  · by_cases h : A.ends (!i) = s
    · rw [ShortArc.tip,h,← he,C.dist_dir]
    exact (C.second i A hs he h).le

private theorem gt (h₁ : 1 < s-t) (h₂ : s-t < 5) : 1 < dist (ray s) (ray t) := by
  rcases le_total (s-t) 3 with h|h
  · exact (one_lt_dist_ray (abs_le.mpr (by constructor <;> linarith))).mpr
      (h₁.trans_le (le_abs_self _))
  · rw [dist_comm, ← ray_add_six t]
    exact (one_lt_dist_ray (abs_le.mpr (by constructor <;> linarith))).mpr
      (lt_of_lt_of_le (by linarith) (le_abs_self _))

/-- Near one crossing we are well away from the other. -/
theorem separate (h : -(3/2) ≤ t) (h' : t < C.b - C.a - 1) :
    1 < dist (ray (C.angle i t)) (C.dir (!i)) := by
  cases i
  · rw [dist_comm]
    apply gt <;> simp [angle] <;> linarith [C.hi]
  · apply gt <;> simp [angle] <;> linarith [C.hi]

end Cap
end OAI.Geometry.PlaneColoring.Cover.Ribbon
