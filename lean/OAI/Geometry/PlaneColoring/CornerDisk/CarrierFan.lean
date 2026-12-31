module

public import Mathlib.Analysis.Normed.Module.Normalize
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Four slots sweeping through an annulus

Outer angle intervals may differ completely from the standard inner
ones. Interpolate four boundary angles while maintaining cyclic order.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.CornerDisk

/-- Slots of the four colors at a corner, named after their layout near
the disk center. -/
inductive Slot where
  | south | east | north | west
  deriving DecidableEq

instance : Fintype Slot where
  elems := {.south, .east, .north, .west}
  complete x := by cases x <;> simp

open Slot

def Slot.Side (i : Slot) : Prop := i = east ∨ i = west

/-- Lifted boundaries for four consecutive angle intervals, starting at
the initial boundary for `south`. -/
@[ext] structure Fan where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
  da : d < a + 6

namespace Fan
variable (F : Fan)

def model : Fan :=
  ⟨-3,0,1,2, by norm_num, by norm_num, by norm_num, by norm_num⟩

def low : Slot → ℝ
  | south => F.a
  | east => F.b
  | north => F.c
  | west => F.d

def high : Slot → ℝ
  | south => F.b
  | east => F.c
  | north => F.d
  | west => F.a+6

lemma span_pos : ∀ i, F.low i < F.high i
  | south => F.ab
  | east => F.bc
  | north => F.cd
  | west => F.da

def span (i) := Icc (F.low i) (F.high i)

def rays (i : Slot) : Set ℂ := ray '' F.span i

lemma rays_nonempty (i) : (F.rays i).Nonempty :=
  (nonempty_Icc.mpr (F.span_pos i).le).image _

lemma norm_of_ray {i z} (h : z ∈ F.rays i) : ‖z‖ = 1 := by
  obtain ⟨_,_,rfl⟩ := h
  exact norm_ray _

lemma cover {z : ℂ} (hz : ‖z‖ = 1) : ∃ i, z ∈ F.rays i := by
  obtain ⟨t,⟨ha,h6⟩,rfl⟩ := exists_ray_eq_Ico F.a hz
  rcases le_total t F.b with hb|hb
  · exact ⟨south,t,⟨ha,hb⟩,rfl⟩
  rcases le_total t F.c with hc|hc
  · exact ⟨east,t,⟨hb,hc⟩,rfl⟩
  rcases le_total t F.d with hd|hd
  · exact ⟨north,t,⟨hc,hd⟩,rfl⟩
  · exact ⟨west,t,⟨hd,h6.le⟩,rfl⟩

lemma separated {i j} (h : F.high i < F.low j) (h' : F.high j < F.low i + 6) :
    Disjoint (F.rays i) (F.rays j) := by
  rw [disjoint_left]
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩ ⟨s,⟨hs,hs'⟩,e⟩
  have : s = t := ray_inj (abs_lt.mpr ⟨by linarith, by linarith⟩) e
  linarith

lemma vert : Disjoint (F.rays south) (F.rays north) :=
  F.separated F.bc F.da

lemma horiz : Disjoint (F.rays east) (F.rays west) :=
  F.separated F.cd (add_lt_add_left F.ab 6)

open scoped unitInterval

def blend (x y : ℝ) (s : I) : ℝ := (1-s)*x + s*y

@[simp] lemma blend_zero (x y) : blend x y 0 = x := by simp [blend]

@[simp] lemma blend_one (x y) : blend x y 1 = y := by simp [blend]

lemma blend_add (x y k) (s) : blend (x+k) (y+k) s = blend x y s + k := by
  unfold blend; ring

lemma blend_lt {x y z w} (hx : x < z) (hy : y < w) (s) :
    blend x y s < blend z w s := by
  rcases eq_or_ne s 0 with rfl|hne
  · simpa
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr s.prop.2))
      (mul_lt_mul_of_pos_left hy (s.prop.1.lt_of_ne (fun e => hne (Subtype.ext e.symm))))

lemma blend_range {x y} (h : x ≤ y) : range (blend x y) = Icc x y := by
  rw [← segment_eq_Icc h, segment_eq_image_lineMap]
  ext z
  simp only [mem_range,mem_image,AffineMap.lineMap_apply_module,smul_eq_mul]
  exact ⟨fun ⟨s,e⟩ => ⟨s,s.prop,e⟩, fun ⟨s,hs,e⟩ => ⟨⟨s,hs⟩,e⟩⟩

def anim (F : Fan) (s : I) : Fan where
  a := blend model.a F.a s
  b := blend model.b F.b s
  c := blend model.c F.c s
  d := blend model.d F.d s
  ab := blend_lt model.ab F.ab s
  bc := blend_lt model.bc F.bc s
  cd := blend_lt model.cd F.cd s
  da := by rw [← blend_add]; exact blend_lt model.da F.da s

@[simp] lemma anim_zero : F.anim 0 = model := by
  ext <;> simp [anim]

@[simp] lemma anim_one : F.anim 1 = F := by
  ext <;> simp [anim]

def angle (i : Slot) (s t : I) : ℝ :=
  blend ((F.anim s).low i) ((F.anim s).high i) t

lemma continuous_angle (i) : Continuous (fun p : I × I => F.angle i p.1 p.2) := by
  cases i <;> simp only [angle,anim,low,high,blend] <;> fun_prop

lemma angle_range (i s) : range (F.angle i s) = (F.anim s).span i :=
  blend_range ((F.anim s).span_pos i).le

end Fan

open scoped unitInterval
open NormedSpace

/-- Point at radius `d` with unit direction vector `z`. -/
def along (v : ℂ) (d : ℝ) (z : ℂ) := v + d • z

variable {v z x : ℂ} {d : ℝ}

lemma dist_along (v) (hd : 0 ≤ d) (hz : ‖z‖ = 1) :
    dist (along v d z) v = d := by
  rw [along,dist_eq_norm,add_sub_cancel_left,norm_smul,hz,mul_one,
    Real.norm_of_nonneg hd]

lemma along_inj (v) (hd : 0 < d) : Function.Injective (along v d) :=
  fun _ _ e => smul_right_injective ℂ hd.ne' (add_left_cancel e)

lemma exists_along (hd : 0 < d) (hx : dist x v = d) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ along v d z = x := by
  rw [dist_eq_norm] at hx
  refine ⟨NormedSpace.normalize (x-v), norm_normalize_eq_one_iff.mpr
    (norm_pos_iff.mp (hx.symm ▸ hd)), ?_⟩
  rw [along, ←hx, norm_smul_normalize, add_sub_cancel]

namespace Fan
variable {r : ℝ} {i : Slot}

def radius (r : ℝ) (s : I) := blend r (2*r) s

lemma radius_range (hr : 0 < r) : range (radius r) = Icc r (2*r) :=
  blend_range (by linarith)

lemma radius_mem (hr : 0 < r) (s) : radius r s ∈ Icc r (2*r) :=
  radius_range hr ▸ mem_range_self _

lemma radius_pos (hr : 0 < r) (s) : 0 < radius r s :=
  hr.trans_le (radius_mem hr s).1

lemma radius_inj (hr : 0 < r) : Function.Injective (radius r) := by
  intro s t e
  apply Subtype.ext
  apply mul_left_cancel₀ hr.ne'
  unfold radius blend at e
  linarith

variable (F : Fan)

/-- Closed annular sector, sweeping model angles to the angles of `F`. -/
def band (v : ℂ) (r : ℝ) (i : Slot) : Set ℂ :=
  {x | ∃ s : I, ∃ z ∈ (F.anim s).rays i, along v (radius r s) z = x}

lemma band_topology (v r i) :
    IsClosed (F.band v r i) ∧ IsConnected (F.band v r i) := by
  let f := fun p : I × I => along v (radius r p.1) (ray (F.angle i p.1 p.2))
  have hf : Continuous f := by
    unfold f along radius blend
    exact continuous_const.add ((by fun_prop : Continuous fun p : I × I =>
      (1-p.1.val)*r + p.1.val*(2*r)).smul (continuous_ray.comp (F.continuous_angle i)))
  have : F.band v r i = range f := by
    ext y
    constructor
    · rintro ⟨s,_,⟨_,h,rfl⟩,rfl⟩
      rw [← F.angle_range] at h
      obtain ⟨t,rfl⟩ := h
      exact ⟨(s,t),rfl⟩
    · rintro ⟨⟨s,t⟩,rfl⟩
      exact ⟨s,_,⟨_,by rw [← F.angle_range]; exact mem_range_self _,rfl⟩,rfl⟩
  rw [this]
  exact ⟨(isCompact_range hf).isClosed,isConnected_range hf⟩

lemma band_dist (hr : 0 < r) (hx : x ∈ F.band v r i) :
    dist x v ∈ Icc r (2*r) := by
  obtain ⟨s,_,hz,rfl⟩ := hx
  rw [dist_along v (radius_pos hr s).le ((F.anim s).norm_of_ray hz)]
  exact radius_mem hr s

lemma band_slice (v) (hr : 0 < r) (s) (hz : ‖z‖ = 1) :
    along v (radius r s) z ∈ F.band v r i ↔ z ∈ (F.anim s).rays i := by
  refine ⟨?_,fun h => ⟨s,z,h,rfl⟩⟩
  rintro ⟨t,w,hw,e⟩
  have : s = t := radius_inj hr (by
    rw [← dist_along v (radius_pos hr s).le hz, ←e]
    exact dist_along v (radius_pos hr t).le ((F.anim t).norm_of_ray hw))
  subst t
  exact along_inj v (radius_pos hr s) e ▸ hw

lemma band_inner (v) (hr : 0 < r) (hz : ‖z‖ = 1) :
    along v r z ∈ F.band v r i ↔ z ∈ model.rays i := by
  simpa [radius] using F.band_slice (i := i) v hr 0 hz

lemma band_outer (v) (hr : 0 < r) (hz : ‖z‖ = 1) :
    along v (2*r) z ∈ F.band v r i ↔ z ∈ F.rays i := by
  simpa [radius] using F.band_slice (i := i) v hr 1 hz

end Fan
end OAI.Geometry.PlaneColoring.CornerDisk
