module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Resize a box -/

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] {a : K} (ha : a ≠ 0)

def Disk.resize (d : Disk K) (ha : a ≠ 0) : Disk K where
  c := a * d.c
  r := ‖a‖ * d.r
  pos := mul_pos (norm_pos_iff.mpr ha) d.pos
  strict := by
    obtain ⟨b,hb⟩ := d.strict
    exact ⟨a*b, by rw [norm_mul, hb]⟩

private theorem dist_scale (a x y : K) : dist (a*x) (a*y) = ‖a‖ * dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← mul_sub, norm_mul]

def Box.resize (b : Box K) (ha : a ≠ 0) : Box K where
  outer := b.outer.resize ha
  holes := b.holes.image (fun d => d.resize ha)
  inside _ hhd := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hhd
    simp only [Disk.resize, dist_scale]
    exact ⟨mul_le_mul_of_nonneg_left (b.inside d hd).1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left (b.inside d hd).2 (norm_nonneg _)⟩
  sep _ hhd _ hhe hne := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hhd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hhe
    simp only [Disk.resize, dist_scale]
    exact mul_le_mul_of_nonneg_left (b.sep d hd e he (by rintro rfl; contradiction)) (norm_nonneg _)

namespace Box

variable (b : Box K)

def Margin (x : BLine K) :=
  x b.outer.c < b.outer.r ∧ ∀ d ∈ b.holes, d.r < x d.c

theorem mem_resize {x y : BLine K} (h : ∀ t, y (a*t) = ‖a‖ * x t) :
    y ∈ (b.resize ha).set ↔ x ∈ b.set := by
  simp only [mem_set, resize, Finset.forall_mem_image, Disk.resize, h,
    mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)]

theorem margin_resize {x y : BLine K} (h : ∀ t, y (a*t) = ‖a‖ * x t) :
    (b.resize ha).Margin y ↔ b.Margin x := by
  simp only [Margin, resize, Finset.forall_mem_image, Disk.resize, h,
    mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)]

theorem pt_resize [IsUltrametricDist K] (x : K) :
    pt (a*x) ∈ (b.resize ha).set ↔ pt x ∈ b.set :=
  b.mem_resize ha (fun _ => dist_scale ..)

end Box

end OAI.NumberTheory.Langlands.BLine
