module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Tangent pseudometric

Paper 2, `fc:M:tensor`, first part. The inputs, chiefly monotonicity of the normalized
directed gap, are separated out as `TangentAPI`. For tensor-product bounds on visible
cuts see SpCylAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable {R : Arith} {v : R.Place}
variable (e : v.Eval) (s : Specialization v) (C : R.Bundle)

structure WinGapLaws : Prop where
  duration (a b : ℝ) (Y Z : C.Cut) :
    e.gap (s.sp a b C Y) (s.sp a b C Z) =
      width a b * e.winGap s C (width a b) Y Z
  of_ge (d : ℝ) {Y Z : C.Cut} : 0 < d → Z ≤ Y → e.winGap s C d Y Z = rk Y - rk Z
  bound (d : ℝ) (Y Z : C.Cut) : e.winGap s C d Y Z ≤ gap Y Z
  mono (Y Z : C.Cut) : Monotone (fun d => e.winGap s C d Y Z)

class TangentAPI : Prop where
  winGapLaws : ∀ {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v)
    [s.Good] (C : R.Bundle), WinGapLaws e s C

namespace Place.Eval

private theorem nonneg_at_pos {d} (hd : 0 < d) (Y Z : C.Cut) :
    0 ≤ e.winGap s C d Y Z :=
  div_nonneg (e.gap_nonneg (v.isLocal_reduce ..) ..) hd.le

theorem tanGap_nonneg (Y Z : C.Cut) : 0 ≤ e.tanGap s C Y Z :=
  le_ciInf fun d => e.nonneg_at_pos s C d.property Y Z

theorem tanGap_le_win {d} (hd : 0 < d) (Y Z : C.Cut) :
    e.tanGap s C Y Z ≤ e.winGap s C d Y Z :=
  ciInf_le (f := fun d : Set.Ioi (0 : ℝ) => e.winGap s C d Y Z)
    (by use 0; rintro _ ⟨d,rfl⟩; exact e.nonneg_at_pos s C d.property Y Z) ⟨d,hd⟩

theorem tanDist_nonneg (Y Z : C.Cut) : 0 ≤ e.tanDist s C Y Z :=
  add_nonneg (e.tanGap_nonneg ..) (e.tanGap_nonneg ..)

theorem tanGap_le_tanDist (Y Z : C.Cut) : e.tanGap s C Y Z ≤ e.tanDist s C Y Z :=
  le_add_of_nonneg_right (e.tanGap_nonneg ..)

theorem tanDist_le_win {d} (hd : 0 < d) (Y Z : C.Cut) :
    e.tanDist s C Y Z ≤ e.winDist s C d Y Z :=
  add_le_add (e.tanGap_le_win s C hd ..) (e.tanGap_le_win s C hd ..)

variable [TangentAPI] [s.Good]

theorem winGap_duration (a b : ℝ) (Y Z : C.Cut) :
    e.gap (s.sp a b C Y) (s.sp a b C Z) =
      width a b * e.winGap s C (width a b) Y Z :=
  (TangentAPI.winGapLaws e s C).duration ..

theorem winGap_of_nonpos {d} (hd : d ≤ 0) (Y Z : C.Cut) : e.winGap s C d Y Z = 0 := by
  rw [winGap, e.winGap_duration]
  simp [width, max_eq_right hd]

theorem winGap_nonneg (d) (Y Z : C.Cut) : 0 ≤ e.winGap s C d Y Z := by
  rcases le_or_gt d 0 with h|h
  · exact (e.winGap_of_nonpos s C h ..).ge
  · exact e.nonneg_at_pos s C h ..

theorem winGap_triangle (d) (X Y Z : C.Cut) :
    e.winGap s C d X Z ≤ e.winGap s C d X Y + e.winGap s C d Y Z := by
  rcases le_or_gt d 0 with h|h
  · simp only [e.winGap_of_nonpos s C h, add_zero, le_refl]
  · unfold winGap
    rw [← add_div]
    exact div_le_div_of_nonneg_right (e.gap_triangle (v.isLocal_reduce ..) ..) h.le

theorem winGap_mono (Y Z : C.Cut) : Monotone (fun d => e.winGap s C d Y Z) :=
  (TangentAPI.winGapLaws e s C).mono ..

theorem winGap_bound (d) (Y Z : C.Cut) : e.winGap s C d Y Z ≤ Langlands.gap Y Z :=
  (TangentAPI.winGapLaws e s C).bound ..

theorem winGap_le_winDist (d) (Y Z : C.Cut) :
    e.winGap s C d Y Z ≤ e.winDist s C d Y Z :=
  le_add_of_nonneg_right (e.winGap_nonneg ..)

theorem winDist_nonneg (d) (Y Z : C.Cut) : 0 ≤ e.winDist s C d Y Z :=
  add_nonneg (e.winGap_nonneg ..) (e.winGap_nonneg ..)

theorem winDist_triangle (d) (X Y Z : C.Cut) :
    e.winDist s C d X Z ≤ e.winDist s C d X Y + e.winDist s C d Y Z := by
  unfold winDist
  linarith [e.winGap_triangle s C d X Y Z, e.winGap_triangle s C d Z Y X]

theorem winDist_mono (Y Z : C.Cut) : Monotone (fun d => e.winDist s C d Y Z) :=
  (e.winGap_mono ..).add (e.winGap_mono ..)

theorem winDist_bound (d) (Y Z : C.Cut) : e.winDist s C d Y Z ≤ dist Y Z := by
  rw [dist_eq_rdist]
  exact add_le_add (e.winGap_bound ..) (e.winGap_bound ..)

theorem winDist_duration (a b : ℝ) (Y Z : C.Cut) :
    e.dx (s.sp a b C Y) (s.sp a b C Z) =
      width a b * e.winDist s C (width a b) Y Z := by
  rw [dx, winDist, e.winGap_duration, e.winGap_duration, mul_add]

theorem tendsto_tanGap (Y Z : C.Cut) :
    Tendsto (fun d => e.winGap s C d Y Z) (𝓝[>] 0) (𝓝 (e.tanGap s C Y Z)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with d hd using
      hb.trans_le (e.tanGap_le_win s C hd ..)
  · intro b hb
    unfold tanGap at hb
    obtain ⟨r,hr⟩ := exists_lt_of_ciInf_lt hb
    have hr0 : 0 < (r:ℝ) := r.property
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr0)] with d hd using
      lt_of_le_of_lt (e.winGap_mono s C Y Z (le_of_lt hd)) hr

theorem tanGap_of_ge {Y Z : C.Cut} (hle : Z ≤ Y) :
    e.tanGap s C Y Z = rk Y - rk Z := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), e.winGap s C d Y Z = rk Y - rk Z := by
    filter_upwards [self_mem_nhdsWithin] with d hd using
      (TangentAPI.winGapLaws e s C).of_ge d hd hle
  exact tendsto_nhds_unique ((e.tendsto_tanGap ..).congr' h) tendsto_const_nhds

theorem tendsto_tanDist (Y Z : C.Cut) :
    Tendsto (fun d => e.winDist s C d Y Z) (𝓝[>] 0) (𝓝 (e.tanDist s C Y Z)) :=
  (e.tendsto_tanGap ..).add (e.tendsto_tanGap ..)

theorem tanGap_triangle (X Y Z : C.Cut) :
    e.tanGap s C X Z ≤ e.tanGap s C X Y + e.tanGap s C Y Z :=
  le_of_tendsto_of_tendsto' (e.tendsto_tanGap ..)
    ((e.tendsto_tanGap ..).add (e.tendsto_tanGap ..)) fun _ => e.winGap_triangle ..

theorem tanDist_triangle (X Y Z : C.Cut) :
    e.tanDist s C X Z ≤ e.tanDist s C X Y + e.tanDist s C Y Z :=
  le_of_tendsto_of_tendsto' (e.tendsto_tanDist ..)
    ((e.tendsto_tanDist ..).add (e.tendsto_tanDist ..)) fun _ => e.winDist_triangle ..

theorem tanGap_bound (Y Z : C.Cut) : e.tanGap s C Y Z ≤ Langlands.gap Y Z :=
  (e.tanGap_le_win s C zero_lt_one ..).trans (e.winGap_bound ..)

theorem tanDist_bound (Y Z : C.Cut) : e.tanDist s C Y Z ≤ dist Y Z :=
  (e.tanDist_le_win s C zero_lt_one ..).trans (e.winDist_bound ..)

@[simp] theorem tanDist_self (Y : C.Cut) : e.tanDist s C Y Y = 0 :=
  le_antisymm ((e.tanDist_bound ..).trans_eq (dist_self _)) (e.tanDist_nonneg ..)

@[simp] theorem winDist_self (d) (Y : C.Cut) : e.winDist s C d Y Y = 0 :=
  le_antisymm ((e.winDist_bound ..).trans_eq (dist_self _)) (e.winDist_nonneg ..)

omit [TangentAPI] in
private theorem dist_pseudo (D : C.Cut → C.Cut → ℝ)
    (tri : ∀ X Y Z, D X Z ≤ D X Y + D Y Z) (b : ∀ X Y, D X Y ≤ dist X Y)
    (X Y X' Y') : dist (D X Y) (D X' Y') ≤ dist X X' + dist Y Y' := by
  have h : ∀ X Y X' Y', D X Y - D X' Y' ≤ dist X X' + dist Y' Y := by
    intro x y x' y'
    linarith [tri x x' y, tri x' y' y, b x x', b y' y]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by rw [dist_comm Y]; apply h, by rw [dist_comm X]; apply h⟩

theorem dist_tanDist (X Y X' Y' : C.Cut) :
    dist (e.tanDist s C X Y) (e.tanDist s C X' Y') ≤ dist X X' + dist Y Y' :=
  dist_pseudo C _ (e.tanDist_triangle s C) (e.tanDist_bound s C) ..

theorem dist_winDist (d) (X Y X' Y' : C.Cut) :
    dist (e.winDist s C d X Y) (e.winDist s C d X' Y') ≤ dist X X' + dist Y Y' :=
  dist_pseudo C _ (e.winDist_triangle s C d) (e.winDist_bound s C d) ..

theorem tendsto_tanDist_of_tendsto {ι : Type*} {l : Filter ι} {X Y : ι → C.Cut} {x y}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => e.tanDist s C (X i) (Y i)) l (𝓝 (e.tanDist s C x y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => e.dist_tanDist ..)
    (by simpa using hx.add hy)

theorem tendsto_winDist {ι : Type*} {l : Filter ι} {X Y : ι → C.Cut}
    {E : ι → v.Eval} {x y} (d) (he : Tendsto E l (𝓝 e))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (E i).winDist s C d (X i) (Y i)) l (𝓝 (e.winDist s C d x y)) := by
  have h := ((continuous_winDist s C d x y).tendsto e).comp he
  rw [tendsto_iff_dist_tendsto_zero] at hx hy h ⊢
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ ((E i).winDist s C d x y) _).trans
      (add_le_add ((E i).dist_winDist ..) le_rfl))
    (by simpa [Function.comp_def] using (hx.add hy).add h)

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
