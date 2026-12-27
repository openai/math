module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set

/-! # Geodesic spaces with convex distance and CAT(0) spaces

The classes assert existence of all interpolation points; metric completeness is
not included. Use `t ∈ Icc 0 1` as the interpolation fraction hypothesis.
-/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Metric interpolation point. -/
def IsMix (t : ℝ) (x y z : X) : Prop :=
  dist x z ≤ t * dist x y ∧ dist z y ≤ (1-t) * dist x y

/-- Convex metric space (Busemann space). -/
class Busemann (X : Type*) [MetricSpace X] : Prop where
  exists_mix {t : ℝ} : t ∈ Icc 0 1 → ∀ x y : X, ∃ z, IsMix t x y z
  dist_mix_mix_le {t : ℝ} : t ∈ Icc 0 1 →
    ∀ {x y z x' y' z' : X}, IsMix t x y z → IsMix t x' y' z' →
      dist z z' ≤ (1-t)*dist x x' + t*dist y y'

/-- CAT(0) space (via the squared distance inequality). -/
class CAT0 (X : Type*) [MetricSpace X] : Prop where
  exists_strong {t : ℝ} : t ∈ Icc 0 1 → ∀ x y : X, ∃ z, ∀ a,
    dist a z ^ 2 ≤ (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2

variable {x y z w : X} {s t : ℝ}

theorem IsMix.left (h : IsMix t x y z) :
    dist x z = t * dist x y := by
  exact h.1.antisymm (by linarith only [h.2, dist_triangle x z y])

theorem IsMix.right (h : IsMix t x y z) :
    dist z y = (1-t) * dist x y := by
  exact h.2.antisymm (by linarith only [h.1, dist_triangle x z y])

theorem IsMix.symm (h : IsMix t x y z) : IsMix (1-t) y x z := by
  constructor
  · rw [dist_comm y, dist_comm y, h.right]
  · rw [dist_comm z, dist_comm y, h.left, sub_sub_cancel]

@[simp] theorem isMix_self : IsMix t x x z ↔ z = x := by simp [IsMix, eq_comm]
@[simp] theorem isMix_zero : IsMix 0 x y z ↔ z = x := by
  refine ⟨fun h => ?_, by rintro rfl; simp [IsMix]⟩
  simpa [eq_comm] using h.1
@[simp] theorem isMix_one : IsMix 1 x y z ↔ z = y := by
  refine ⟨fun h => ?_, by rintro rfl; simp [IsMix]⟩
  simpa using h.2

theorem IsMix.comp (h : IsMix t x y z) (h' : IsMix s x z w) :
    IsMix (s*t) x y w := by
  constructor
  · rw [h'.left, h.left, mul_assoc]
  refine (dist_triangle w z y).trans ?_
  rw [h'.right, h.left, h.right]
  exact le_of_eq (by ring)

section

private theorem strong_mix (ht : t ∈ Icc 0 1)
    (h : ∀ a, dist a z ^ 2 ≤ (1-t)*dist a x ^ 2 + t*dist a y ^ 2 -
      t*(1-t)*dist x y ^ 2) : IsMix t x y z := by
  constructor
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
    refine (h x).trans ?_
    rw [dist_self]
    exact le_of_eq (by ring)
  · rw [dist_comm z]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)).mp
    refine (h y).trans ?_
    rw [dist_self, dist_comm y x]
    exact le_of_eq (by ring)

variable [CAT0 X]

theorem IsMix.dist_sq_le (hz : IsMix t x y z) (ht : t ∈ Icc 0 1) (a : X) :
    dist a z ^ 2 ≤ (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  obtain ⟨w,hw⟩ := CAT0.exists_strong ht x y
  have h := hw z
  rw [dist_comm z x, hz.left, hz.right] at h
  have : z = w := by
    suffices dist z w ^ 2 = 0 by simpa using this
    apply le_antisymm _ (sq_nonneg _)
    exact h.trans (le_of_eq (by ring))
  subst z; apply hw

omit [CAT0 X] in
theorem in_flip (ht : t ∈ Icc 0 1) : 1-t ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem same_start {y' z' : X} (ht : t ∈ Icc 0 1)
    (h : IsMix t x y z) (h' : IsMix t x y' z') :
    dist z z' ≤ t * dist y y' := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
  refine (h'.dist_sq_le ht z).trans ?_
  rw [dist_comm z x, h.left, dist_comm z y']
  have g := h.dist_sq_le ht y'
  rw [dist_comm y' x, dist_comm y' y] at g
  linarith only [mul_le_mul_of_nonneg_left g ht.1]

instance : Busemann X where
  exists_mix ht x y := (CAT0.exists_strong ht x y).imp fun _ => strong_mix ht
  dist_mix_mix_le ht := by
    intro x y z x' y' z' hz hz'
    obtain ⟨w, hw⟩ := CAT0.exists_strong ht x' y
    have hw := strong_mix ht hw
    exact (dist_triangle z w z').trans (add_le_add
      (same_start (in_flip ht) hz.symm hw.symm)
      (same_start ht hw hz'))

end

section
variable [Busemann X]

theorem IsMix.unique (hz : IsMix t x y z) (ht : t ∈ Icc 0 1)
    (hw : IsMix t x y w) : z = w := by
  simpa using Busemann.dist_mix_mix_le ht hz hw

end

/-- Clip a fraction to [0,1]. -/
def clip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip_mem (t : ℝ) : clip t ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem clip_eq (ht : t ∈ Icc 0 1) : clip t = t := by
  simp [clip, min_eq_right ht.2, max_eq_right ht.1]

theorem clip_flip (t : ℝ) : clip (1-t) = 1-clip t := by
  unfold clip
  rcases le_total t 1 with h|h
  · rw [min_eq_right h]
    rcases le_total t 0 with ht|ht
    · rw [max_eq_left ht, min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero]
    rw [max_eq_right ht, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [min_eq_left h, max_eq_right zero_le_one, min_eq_right (by linarith),
    max_eq_left (by linarith), sub_self]

section
variable [Busemann X]

/-- Constant-speed geodesic interpolation, clipping outside [0,1]. -/
def mix (t : ℝ) (x y : X) : X :=
  (Busemann.exists_mix (clip_mem t) x y).choose

theorem isMix_mix_clip (t : ℝ) (x y : X) :
    IsMix (clip t) x y (mix t x y) :=
  (Busemann.exists_mix (clip_mem t) x y).choose_spec

theorem isMix_mix (ht : t ∈ Icc 0 1) (x y : X) : IsMix t x y (mix t x y) :=
  by simpa only [clip_eq ht] using isMix_mix_clip t x y

theorem IsMix.eq_mix (h : IsMix t x y z) (ht : t ∈ Icc 0 1) :
    z = mix t x y :=
  h.unique ht (isMix_mix ht x y)

@[simp] theorem mix_clip (t : ℝ) (x y : X) : mix (clip t) x y = mix t x y :=
  ((isMix_mix_clip t x y).eq_mix (clip_mem t)).symm

@[simp] theorem mix_zero (x y : X) : mix 0 x y = x :=
  isMix_zero.mp (isMix_mix (left_mem_Icc.mpr zero_le_one) ..)

@[simp] theorem mix_one (x y : X) : mix 1 x y = y :=
  isMix_one.mp (isMix_mix (right_mem_Icc.mpr zero_le_one) ..)

@[simp] theorem mix_self (t : ℝ) (x : X) : mix t x x = x :=
  isMix_self.mp (isMix_mix_clip ..)

theorem mix_flip (t : ℝ) (x y : X) : mix (1-t) x y = mix t y x := by
  have h := (isMix_mix_clip (1-t) x y).symm
  rw [clip_flip, sub_sub_cancel] at h
  exact h.unique (clip_mem _) (isMix_mix_clip ..)

theorem dist_mix_mix_le (ht : t ∈ Icc 0 1) (x y x' y' : X) :
    dist (mix t x y) (mix t x' y') ≤ (1-t)*dist x x' + t*dist y y' :=
  Busemann.dist_mix_mix_le ht (isMix_mix ht ..) (isMix_mix ht ..)

theorem dist_mix_le (ht : t ∈ Icc 0 1) (a x y : X) :
    dist a (mix t x y) ≤ (1-t)*dist a x + t*dist a y :=
  by simpa using dist_mix_mix_le ht a a x y

theorem dist_mix_left (ht : t ∈ Icc 0 1) (x y : X) :
    dist x (mix t x y) = t * dist x y := (isMix_mix ht ..).left

theorem dist_mix_right (ht : t ∈ Icc 0 1) (x y : X) :
    dist (mix t x y) y = (1-t) * dist x y := (isMix_mix ht ..).right

omit [MetricSpace X] [Busemann X] in
theorem in_mul (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : s*t ∈ Icc 0 1 :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩

theorem mix_comp (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (x y : X) :
    mix s x (mix t x y) = mix (s*t) x y :=
  ((isMix_mix ht ..).comp (isMix_mix hs ..)).eq_mix (in_mul hs ht)

omit [MetricSpace X] [Busemann X] in
theorem in_combo {r : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hr : r ∈ Icc 0 1) : (1-r)*s + r*t ∈ Icc 0 1 :=
  ⟨add_nonneg (in_mul (in_flip hr) hs).1 (in_mul hr ht).1, by
    linarith only [mul_le_mul_of_nonneg_left hs.2 (in_flip hr).1,
      mul_le_mul_of_nonneg_left ht.2 hr.1]⟩

theorem mix_mix {r : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hr : r ∈ Icc 0 1) (x y : X) :
    mix r (mix s x y) (mix t x y) = mix ((1-r)*s + r*t) x y := by
  refine IsMix.eq_mix ⟨?_,?_⟩ (in_combo hs ht hr)
  · refine (dist_mix_le hr ..).trans ?_
    rw [dist_mix_left hs, dist_mix_left ht]
    exact le_of_eq (by ring)
  rw [dist_comm]
  refine (dist_mix_le hr ..).trans ?_
  rw [dist_comm y, dist_mix_right hs, dist_comm y, dist_mix_right ht]
  exact le_of_eq (by ring)

theorem dist_mix_mix_of_le (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (x y : X) :
    dist (mix s x y) (mix t x y) = (t-s) * dist x y := by
  have hm : t ∈ Icc 0 1 := ⟨hs.trans hst, ht⟩
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have ht0 := lt_of_le_of_lt hs hst
  have hd : s/t ∈ Icc 0 1 := ⟨div_nonneg hs ht0.le, (div_le_one ht0).mpr hst.le⟩
  calc
    _ = dist (mix (s/t) x (mix t x y)) (mix t x y) := by
      rw [mix_comp hd hm, div_mul_cancel₀ _ ht0.ne']
    _ = _ := by
      rw [dist_mix_right hd, dist_mix_left hm, ← mul_assoc, sub_mul, div_mul_cancel₀ _ ht0.ne',
        one_mul]

theorem dist_mix_mix (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (x y : X) :
    dist (mix s x y) (mix t x y) = |s-t| * dist x y := by
  rcases le_total s t with h|h
  · rw [dist_mix_mix_of_le hs.1 h ht.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [dist_comm, dist_mix_mix_of_le ht.1 h hs.2, abs_of_nonneg (sub_nonneg.mpr h)]

open Filter Topology in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catMix {ι : Type*} {r : ι → ℝ} {f g : ι → X}
    {l : Filter ι} (ht : Tendsto r l (𝓝 t)) (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => mix (r i) (f i) (g i)) l (𝓝 (mix t x y)) := by
  have hc : Tendsto (fun i => clip (r i)) l (𝓝 (clip t)) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min ht)
  have hlim : Tendsto (fun i =>
      (1-clip (r i)) * dist (f i) x + clip (r i) * dist (g i) y +
        |clip (r i) - clip t| * dist x y) l (𝓝 0) := by
    simpa using ((((hc.const_sub 1).mul (hf.dist tendsto_const_nhds (b:=x))).add
      (hc.mul (hg.dist tendsto_const_nhds (b:=y)))).add
        ((hc.sub_const (clip t)).abs.mul_const (dist x y)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => dist_nonneg) ?_
  intro i
  have he := (dist_triangle (mix (clip (r i)) (f i) (g i)) (mix (clip (r i)) x y)
    (mix (clip t) x y)).trans (add_le_add_left (dist_mix_mix_le (clip_mem (r i)) _ _ _ _) _)
  rw [dist_mix_mix (clip_mem _) (clip_mem _)] at he
  simpa only [mix_clip] using he

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catMix {ι : Type*} [TopologicalSpace ι]
    {r : ι → ℝ} {f g : ι → X} (ht : Continuous r) (hf : Continuous f)
    (hg : Continuous g) :
    Continuous (fun i => mix (r i) (f i) (g i)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Filter.Tendsto.catMix (ht.tendsto x) (hf.tendsto x) (hg.tendsto x)

/-- Geodesic midpoint. -/
def mid (x y : X) : X := mix (1/2) x y

omit [MetricSpace X] [Busemann X] in
theorem in_half : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num

theorem isMix_mid (x y : X) : IsMix (1/2) x y (mid x y) := isMix_mix in_half x y

@[simp] theorem mid_self (x : X) : mid x x = x := mix_self _ _

theorem mid_comm (x y : X) : mid x y = mid y x := by
  unfold mid
  rw [← mix_flip]
  norm_num

theorem dist_mid_mid_le (x y x' y' : X) :
    dist (mid x y) (mid x' y') ≤ (dist x x' + dist y y') / 2 :=
  (dist_mix_mix_le in_half ..).trans (le_of_eq (by ring))

@[simp] theorem dist_mid_left (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (isMix_mid x y).left.trans (by ring)

@[simp] theorem dist_mid_right (x y : X) : dist (mid x y) y = dist x y / 2 :=
  (isMix_mid x y).right.trans (by ring)

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catMid {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => mid (f i) (g i)) :=
  continuous_const.catMix hf hg

end

section
variable [CAT0 X]

/-- CAT(0) inequality. -/
theorem dist_mix_sq_le (ht : t ∈ Icc 0 1) (a x y : X) :
    dist a (mix t x y) ^ 2 ≤
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 :=
  (isMix_mix ht x y).dist_sq_le ht a

theorem dist_mid_sq_le (a x y : X) :
    dist a (mid x y) ^ 2 ≤
      (dist a x ^ 2 + dist a y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (dist_mix_sq_le in_half a x y).trans (le_of_eq (by ring))

theorem quad_strong (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 + 4 * dist (mid a c) (mid b d) ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := dist_mid_sq_le (mid a c) b d
  rw [dist_comm _ b, dist_comm _ d] at h
  rw [dist_comm a b, dist_comm c d]
  linarith only [h, dist_mid_sq_le b a c, dist_mid_sq_le d a c]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
