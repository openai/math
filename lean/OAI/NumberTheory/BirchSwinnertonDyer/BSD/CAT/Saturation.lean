module

public import OAI.NumberTheory.BirchSwinnertonDyer.Bus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open Set

/-! # Saturated antipodal pairs; six-point inequality -/

variable {Y : Type*} [MetricSpace Y] [CAT0 Y]

/-- Saturation of Cauchy–Schwarz on oriented intervals. -/
private def Parallel (a b c d : Y) : Prop :=
  dist a d ^ 2 - dist b d ^ 2 - dist a c ^ 2 + dist b c ^ 2 =
    2 * dist a b * dist c d

omit [CAT0 Y] in
private theorem Parallel.symm {a b c d : Y} (h : Parallel a b c d) :
    Parallel c d a b := by
  unfold Parallel at *
  rw [dist_comm c b, dist_comm d b, dist_comm c a, dist_comm d a]
  linarith only [h]

private theorem Parallel.half {a b c d : Y} (h : Parallel a b c d) :
    Parallel a (mid a b) c d := by
  unfold Parallel at *
  rw [dist_mid_left]
  have hl := quad a (mid a b) d c
  have hr := quad (mid a b) b d c
  rw [dist_comm d c, dist_mid_left] at hl
  rw [dist_comm d c, dist_mid_right] at hr
  linarith only [hl,hr,h]

private theorem Parallel.cross {a b c d : Y} (h : Parallel a b c d)
    (he : dist a b = dist c d) : dist a c = dist b d := by
  have hq := quad a c d b
  rw [dist_comm c b, dist_comm d b, he] at hq
  unfold Parallel at h
  rw [he] at h
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [hq,h,sq_nonneg (dist a c - dist b d)]

private theorem Parallel.mid_cross {a b c d : Y} (h : Parallel a b c d)
    (he : dist a b = dist c d) :
    dist a c = dist (mid a b) (mid c d) :=
  h.half.symm.half.symm.cross (by rw [dist_mid_left, dist_mid_left, he])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private theorem sq_para (x y : E) (L : ℝ) :
    (L*dist x (-x))^2 + (L*dist y (-y))^2 =
      (L*dist x y)^2 + (L*dist (-x) (-y))^2 +
        (L*dist x (-y))^2 + (L*dist (-x) y)^2 := by
  simp only [mul_pow, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right]
  ring

private theorem weak_quad (a b c d : Y) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b^2 + dist c d^2 + dist a d^2 + dist c b^2 := by
  rw [dist_comm a d, dist_comm c b]
  linarith only [quad_strong a b c d, sq_nonneg (dist (mid a c) (mid b d))]

/-- Saturated antipodal points. -/
def saturated (f : E → Y) (L : ℝ) : Set E :=
  {x | dist (f x) (f (-x)) = L * dist x (-x)}

section

variable {f : E → Y} {L : ℝ}

omit [InnerProductSpace ℝ E] [CAT0 Y] in
theorem neg_saturated {x : E} (hx : x ∈ saturated f L) : -x ∈ saturated f L := by
  unfold saturated at *
  simp only [_root_.Set.mem_ofPred] at *
  rw [neg_neg, dist_comm, hx, dist_comm x]

variable (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
include hf

theorem dist_of_saturated {x y : E} (hx : x ∈ saturated f L) (hy : y ∈ saturated f L) :
    dist (f x) (f y) = L * dist x y := by
  unfold saturated at *
  simp only [_root_.Set.mem_ofPred] at hx hy
  have h := weak_quad (f x) (f y) (f (-x)) (f (-y))
  rw [hx,hy,sq_para] at h
  have hs (a b : E) := pow_le_pow_left₀ dist_nonneg (hf a b) 2
  apply (sq_eq_sq₀ dist_nonneg (dist_nonneg.trans (hf ..))).mp
  linarith only [h,hs x y,hs (-x) (-y),hs x (-y),hs (-x) y]

private theorem mid_sat_map {x y : E} (hx : x ∈ saturated f L) (hy : y ∈ saturated f L) :
    f (mid x y) = mid (f x) (f y) := by
  refine IsMix.eq_mix ⟨(hf ..).trans ?_, (hf ..).trans ?_⟩ in_half
  · rw [dist_mid_left, dist_of_saturated hf hx hy]
    exact le_of_eq (by ring)
  · rw [dist_mid_right, dist_of_saturated hf hx hy]
    exact le_of_eq (by ring)

omit hf in
private theorem neg_mid (x y : E) : -mid x y = mid (-y) (-x) := by
  rw [mid_comm (-y)]
  simp only [mid, mix_eq_smul in_half, smul_neg, neg_add]

omit hf in
private theorem dist_mid_neg (x y : E) :
    dist (mid x y) (-mid x y) = dist x (-y) := by
  have h : mid x y = (1/2 : ℝ) • (x+y) := by
    rw [mid, mix_eq_smul in_half, smul_add]
    norm_num
  rw [h, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_neg_eq_add, ← add_smul]
  norm_num

private theorem parallel_sat {x y : E} (hx : x ∈ saturated f L) (hy : y ∈ saturated f L) :
    Parallel (f x) (f y) (f (-y)) (f (-x)) := by
  have hx' := neg_saturated hx
  have hy' := neg_saturated hy
  unfold Parallel
  rw [dist_of_saturated hf hx hx', dist_of_saturated hf hy hx', dist_of_saturated hf hx hy',
    dist_of_saturated hf hy hy', dist_of_saturated hf hx hy, dist_of_saturated hf hy' hx',
    dist_comm (-y) (-x), dist_comm y (-x), dist_neg_neg]
  have h := sq_para x y L
  rw [dist_neg_neg] at h
  linarith only [h]

private theorem mid_sat {x y : E} (hx : x ∈ saturated f L) (hy : y ∈ saturated f L) :
    mid x y ∈ saturated f L := by
  have hx' := neg_saturated hx
  have hy' := neg_saturated hy
  have he : dist (f x) (f y) = dist (f (-y)) (f (-x)) := by
    rw [dist_of_saturated hf hx hy, dist_of_saturated hf hy' hx', dist_neg_neg, dist_comm y x]
  unfold saturated
  rw [_root_.Set.mem_ofPred, dist_mid_neg, neg_mid, mid_sat_map hf hx hy, mid_sat_map hf hy' hx',
    ← (parallel_sat hf hx hy).mid_cross he, dist_of_saturated hf hx hy']

omit [CAT0 Y] [InnerProductSpace ℝ E] in
theorem isClosed_saturated : IsClosed (saturated f L) := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h := ((continuous_id'.dist (continuous_const (y:=x))).tendsto x).const_mul L
    simp only [dist_self,mul_zero] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hf _ _) h
  exact isClosed_eq (hc.dist (hc.comp continuous_id'.neg))
    (continuous_const.mul (continuous_id'.dist continuous_id'.neg))

/-- Antipodal saturation propagates to convex combinations. -/
theorem convex_saturated : Convex ℝ (saturated f L) := by
  have hc : MixClosed (saturated f L) :=
    .of_mid (isClosed_saturated hf) (fun _ hx _ hy => mid_sat hf hx hy)
  intro x hx y hy a b ha hb hab
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
  have h := hc.mem hx hy b
  rwa [mix_eq_smul hb', show 1-b = a by linarith] at h

end

private theorem six_leg (a c d m : Y) :
    2/3 * dist a (mix (1/3) c (mid c d))^2 + dist c d^2 / 2 ≤
      1/2 * dist a c^2 + 1/4 * dist a m^2 + 5/6 * dist c m^2 + dist d m^2 := by
  have ht : (1/3:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hu : dist a (mix (1/3) c (mid c d)) ≤
      dist a (mix (1/3) c m) + 1/3 * dist m (mid c d) :=
    (dist_triangle ..).trans (add_le_add le_rfl (dist_mix_right_le ht ..))
  have h := dist_mid_sq_le m c d
  rw [dist_comm m c, dist_comm m d] at h
  linarith only [pow_le_pow_left₀ dist_nonneg hu 2, h,
    sq_nonneg (dist a (mix (1/3) c m) - 8/3*dist m (mid c d)),
    sq_nonneg (dist m (mid c d)), dist_mix_sq_le ht a c m]

theorem six_point (a b c d m n : Y) :
    1/3 * dist a b^2 + dist c d^2 ≤
      (1/2 * dist a c^2 + 1/4 * dist a m^2 + 5/6 * dist c m^2 + dist d n^2) +
      (1/2 * dist b c^2 + 1/4 * dist b n^2 + 5/6 * dist c n^2 + dist d m^2) := by
  have h := dist_mid_sq_le (mix (1/3) c (mid c d)) a b
  rw [dist_comm _ a, dist_comm _ b] at h
  linarith only [h, sq_nonneg (dist (mix (1/3) c (mid c d)) (mid a b)),
    six_leg a c d m, six_leg b c d n]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
