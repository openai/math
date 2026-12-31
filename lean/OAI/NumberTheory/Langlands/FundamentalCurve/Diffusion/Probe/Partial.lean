module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates

/-!
# Partial lower bill

Truncate the finite-difference bill and triangle volume at passive
height t. The derivative bound for this truncation is a sliced step cost
minus the rank penalty times the sliced profile.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- Data for probing a lower estimate. -/
structure Probe (F : Frame G) (c : Profile G) where
  h : Shape(G)
  cc : Continuous c
  bound : ShapeBound c h
  i : Axis
  s : ℝ
  pos : 0 < s

namespace Probe

variable {F : Frame G} {c : Profile G}
variable (T : Probe F c)

def profile (y : TimeGroup G) (t : ℝ) : Profile G :=
  slice c T.h T.i y t 0

def height (x y) := T.h (T.i.pair x y)

def slide (j : Fin F.n) (x y) := T.i.move (F.path j T.s) y x

def tick (j : Fin F.n) (x y : TimeGroup G) (t : ℝ) : ℝ :=
  let a := T.height x y
  let b := T.height (T.slide j x y) y
  min (min a b) (scale y * t) * ((b-a) / T.s)^2

def vol (x y : TimeGroup G) (t : ℝ) : ℝ :=
  (T.height x y)^2 - (max (T.height x y - scale y * t) 0)^2

def fee (n : ℕ) (y x : TimeGroup G) (t : ℝ) : ℝ :=
  ((∑ j, T.tick j x y t) - n * T.vol x y t) / (2 * scale x * scale y)

def slope (y x : TimeGroup G) (t : ℝ) : ℝ :=
  F.step T.i T.s y (T.profile y t) x

section
omit [IsMatrixLie G] [BorelSpace G]

theorem height_nonneg (x y) : 0 ≤ T.height x y := T.bound.nonneg _

theorem cap_x (x y) : T.height x y ≤ scale x * c x := T.bound.cap ..

theorem cap_y (x y) : T.height x y ≤ scale y * c y := by
  unfold height
  cases T.i
  · exact T.bound.cap .y y x
  · exact T.bound.cap .x y x

theorem scale_slide (j x y) : scale (T.slide j x y) = scale x := by
  have h : scale (F.path j T.s) = 1 := Real.exp_zero
  unfold slide
  cases T.i
  · simp [Axis.move, scale_mul,h]
  · simp [Axis.move, scale_mul,h,mul_assoc,scale_ne_zero]

theorem fee_start (n y x) : T.fee n y x 0 = 0 := by
  have a j : T.tick j x y 0 = 0 := by
    unfold tick
    dsimp only
    rw [mul_zero, min_eq_right (le_min (T.height_nonneg ..) (T.height_nonneg ..)), zero_mul]
  simp [fee,a,vol,max_eq_left (T.height_nonneg ..)]

theorem fee_off (n y x) {t} (ht : 0 ≤ t) (h : T.height x y = 0) : T.fee n y x t = 0 := by
  have e := mul_nonneg (scale_pos y).le ht
  have a j : T.tick j x y t = 0 := by
    unfold tick
    dsimp only
    rw [h, min_eq_left (T.height_nonneg ..), min_eq_left e, zero_mul]
  simp [fee,a,vol,h,max_eq_right (neg_nonpos.mpr e)]

theorem fee_end (n : ℕ) (y x) {t : ℝ} (ht : c y ≤ t) :
    T.fee n y x t =
      F.billStep T.i T.h T.s (T.i.pair x y) - n * volumeDensity T.h (T.i.pair x y) := by
  have H : T.height x y ≤ scale y*t :=
    (T.cap_y x y).trans (mul_le_mul_of_nonneg_left ht (scale_pos y).le)
  have a j : T.tick j x y t =
      min (T.height x y) (T.height (T.slide j x y) y) *
      ((T.height (T.slide j x y) y - T.height x y)/T.s)^2 := by
    unfold tick; dsimp only
    rw [min_eq_left ((min_le_left ..).trans H)]
  have v : T.vol x y t = (T.height x y)^2 := by
    simp [vol,max_eq_right (sub_nonpos.mpr H)]
  have den : 2 * scale (T.i.pair x y).1 * scale (T.i.pair x y).2 =
      2 * scale x * scale y := by
    cases T.i
    · rfl
    · exact mul_right_comm _ _ _
  unfold fee Frame.billStep volumeDensity
  simp only [a,v,den,Frame.walk,Axis.activeFirst_pair]
  rw [sub_div,mul_div_assoc]
  rfl

theorem height_zero (x y) (h : c x = 0 ∨ c y = 0) : T.height x y = 0 := by
  apply le_antisymm _ (T.height_nonneg ..)
  rcases h with h|h
  · simpa [h] using T.cap_x x y
  · simpa [h] using T.cap_y x y

end

theorem profile_le (y t) : T.profile y t ≤ c := slice_le T.bound.cont T.i y t 0

theorem profile_mul (y x) {t} (ht : 0 ≤ t) :
    scale x * T.profile y t x = max (T.height x y - scale y * t) 0 := by
  rw [profile,slice_apply T.bound.cont,add_zero]
  change _ * min _ (max ((T.height x y - _)/_) _) = _
  rw [mul_min_of_nonneg _ _ (scale_pos _).le,mul_max_of_nonneg _ _ (scale_pos _).le,
    mul_div_cancel₀ _ (scale_ne_zero _),mul_zero]
  exact min_eq_right (max_le ((sub_le_self _ (mul_nonneg (scale_pos y).le ht)).trans (T.cap_x x y))
    (mul_nonneg (scale_pos x).le (c.nonneg x)))

private theorem vol_step (x y) {u z} (hu : 0 ≤ u) (uz : u ≤ z) :
    (z-u) * T.profile y z x * (2 * scale x * scale y) ≤ T.vol x y z - T.vol x y u := by
  rw [show (z-u) * T.profile y z x * (2 * scale x * scale y) =
      2 * (scale x * T.profile y z x) * (scale y*z - scale y*u) by ring,
    T.profile_mul y x (hu.trans uz)]
  unfold vol
  rcases le_total (T.height x y) (scale y*z) with l|l
  · rw [max_eq_right (sub_nonpos.mpr l)]
    linarith [sq_nonneg (max (T.height x y - scale y * u) 0)]
  · have lu := (mul_le_mul_of_nonneg_left uz (scale_pos y).le).trans l
    rw [max_eq_left (sub_nonneg.mpr l), max_eq_left (sub_nonneg.mpr lu)]
    linarith [sq_nonneg (scale y*z - scale y*u)]

private theorem tick_step (j x y) {u z} (hu : 0 ≤ u) (uz : u ≤ z) :
    T.tick j x y z - T.tick j x y u ≤
      ((z-u) * scale y * (scale x)^2) *
        ((T.profile y u (T.slide j x y) - T.profile y u x) / T.s)^2 := by
  have e := mul_le_mul_of_nonneg_left uz (scale_pos y).le
  unfold tick; dsimp only
  rcases le_total (min (T.height x y) (T.height (T.slide j x y) y)) (scale y*u) with l|l
  · rw [min_eq_left l,min_eq_left (l.trans e),sub_self]
    have := scale_pos y
    have := sub_nonneg.mpr uz
    positivity
  · have d : scale x * (T.profile y u (T.slide j x y) - T.profile y u x)
        = T.height (T.slide j x y) y - T.height x y := by
      have b := T.profile_mul y (T.slide j x y) hu
      rw [T.scale_slide,max_eq_left (sub_nonneg.mpr (le_min_iff.mp l).2)] at b
      rw [mul_sub,b,T.profile_mul y x hu,
        max_eq_left (sub_nonneg.mpr (le_min_iff.mp l).1)]
      ring
    rw [mul_assoc _ ((scale x)^2), ← mul_pow, ← mul_div_assoc, d, ← sub_mul,
      min_eq_right l]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (sub_le_sub (min_le_right ..) le_rfl).trans_eq (by ring)

theorem fee_step (n : ℕ) (y x) {u z} (hu : 0 ≤ u) (uz : u ≤ z) :
    T.fee n y x z - T.fee n y x u ≤ (z-u) * (T.slope y x u - n * T.profile y z x) := by
  unfold fee
  have dx := scale_pos x
  have dy := scale_pos y
  rw [← sub_div,div_le_iff₀ (by positivity)]
  have a : (∑ j, T.tick j x y z) - (∑ j, T.tick j x y u) ≤
      (z-u) * T.slope y x u * (2 * scale x * scale y) := by
    have q := Finset.sum_le_sum (s := Finset.univ) (fun j _ => T.tick_step j x y hu uz)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at q
    apply q.trans_eq
    unfold slope Frame.step slide
    ring
  have b := mul_le_mul_of_nonneg_left (T.vol_step x y hu uz) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [a,b]

end Probe
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
