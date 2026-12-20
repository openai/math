module

public import OAI.NumberTheory.BSD.C06.Ice.Target
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# Numerical estimates in the ice argument

Set the parameters for the ice bound and organize a few length computations,
separating the units in which we read off vertical, horizontal, and ambient
lengths. Provide the numerical lemmas for three steps: show the
lower bound on normalized length from two boxes of data (grid inequality,
specialization and crossing, product inclusion); show an upper bound from a
diagonal computation at small widths; lastly, force a lower bound on the
quadratic coefficient of a polynomial with such values.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice
open Pair
open scoped BSD.CashRat

public section

/-- Grid side length. -/
def N : ℕ := 10^18

lemma N_real : (N : ℝ) = 10^18 := by norm_num [N]

lemma N_sq : (N : ℝ) = (10^9)^2 := by rw [N_real]; norm_num

/-- Parameters common to the two boxes. -/
structure Test (ι : Type) where
  S : Span .M ι
  f : Focus ι
  δ : ℚ
  s : ℚ
  small : Tiny δ
  s_pos : 0 < s
  a : ι → ℚ
  b : ι → ℚ
  a_pos (i) : 0 < a i
  b_pos (i) : 0 < b i

namespace Test
variable {ι : Type} (T : Test ι)

/-- Unit for focused widths (normalized). -/
@[expose] def t : ℚ := T.δ / 4

lemma t_pos : 0 < T.t := by cash [T.small.1] unfold [t] over ℝ

lemma t_small : 160 * T.t ≤ 1/2 := by cash [T.small.2] unfold [t] over ℝ

abbrev Trial := Single T.δ T.s

variable (x : T.Trial)

/-- Vertical depth of a rectangle side. -/
@[expose] def dy : ℚ := T.s * T.t

/-- Horizontal depth of a rectangle side. -/
@[expose] def dz : ℚ := x.r * T.s * T.t

/-- Unfocused widths (vertical). -/
@[expose] def ay : ι → ℚ := T.s • T.a

/-- Unfocused widths (horizontal). -/
@[expose] def bz : ι → ℚ := (x.r * T.s) • T.b

lemma dy_pos : 0 < T.dy := mul_pos T.s_pos T.t_pos

lemma zscale_pos : 0 < x.r * T.s :=
  mul_pos (by exact_mod_cast x.r_pos) T.s_pos

lemma dz_pos : 0 < T.dz x := mul_pos (T.zscale_pos x) T.t_pos

lemma ay_pos (i) : 0 < T.ay i := mul_pos T.s_pos (T.a_pos i)

lemma bz_pos (i) : 0 < T.bz x i := mul_pos (T.zscale_pos x) (T.b_pos i)

/-- Each single coordinate rectangle fits under the threshold across the box. -/
lemma cutoff :
    x.B.band.upper * (T.dy : ℝ) + T.dz x + x.l * x.B.h < x.e := by
  have h₁ : x.B.band.upper * (T.dy : ℝ) ≤
      (1 + (T.δ : ℝ)) * x.r * T.dy :=
    mul_le_mul_of_nonneg_right x.band_max (by exact_mod_cast T.dy_pos.le)
  let D := (T.δ : ℝ) * x.r * T.s
  have h₂ : 0 < D := mul_pos (mul_pos T.small.1 x.r_pos) x.s_pos
  have h₃ : (1 + (T.δ : ℝ)) * x.r * T.dy + T.dz x =
      ((2 + (T.δ : ℝ)) / 4) * D := by
    cash only unfold [dy, dz, t, D]
  have h₄ : ((2 + (T.δ : ℝ)) / 4 + T.δ) * D < D := by
    cash only [h₂, T.small.2]
  cash only [h₁, h₃, h₄, x.thin, x.e_min] unfold [D]

variable [Fintype ι]

/-- Normalized free contribution from the spectators. -/
@[expose] def free : ℝ := idle T.δ T.f.rest T.a T.b

lemma free_pos : 0 < T.free := idle_pos T.small _ T.a_pos T.b_pos

/-- Normalized reference length of a product of rectangles. -/
@[expose] def scale : ℝ := T.free * ((T.t : ℝ)^2 / 16)

lemma scale_pos : 0 < T.scale := by
  have := T.t_pos
  exact mul_pos T.free_pos (by positivity)

/-- Unit vertical length. -/
@[expose] def yUnit : ℝ :=
  x.B.m * ((T.dy : ℝ)^2 * ∏ i ∈ T.f.rest, (T.ay i : ℝ))

/-- Unit horizontal length. -/
@[expose] def zUnit : ℝ :=
  (T.dz x : ℝ)^2 * ∏ i ∈ T.f.rest, (T.bz x i : ℝ)

lemma yUnit_pos : 0 < T.yUnit x := by
  have := T.dy_pos
  refine mul_pos x.B.m_pos (mul_pos (by positivity) (Finset.prod_pos ?_))
  exact fun i _ => Rat.cast_pos.mpr (T.ay_pos i)

lemma zUnit_pos : 0 < T.zUnit x := by
  have := T.dz_pos x
  refine mul_pos (by positivity) (Finset.prod_pos ?_)
  exact fun i _ => Rat.cast_pos.mpr (T.bz_pos x i)

lemma prod_edit (a : ι → ℚ) (u v : ℚ) :
    (∏ i, ((T.f.edit a u v i : ℚ) : ℝ)) =
      (u : ℝ) * v * ∏ i ∈ T.f.rest, (a i : ℝ) := by
  rw [T.f.map_edit (fun q : ℚ => (q : ℝ)), T.f.prod_edit]

lemma idle_edit (u v : ℚ) :
    idle T.δ Finset.univ (T.f.edit T.a (u*T.t) (u*T.t)) (T.f.edit T.b (v*T.t) (v*T.t)) =
      T.scale * ((u : ℝ) * v)^2 := by
  unfold idle
  rw [T.f.prod_split]
  simp only [Focus.edit_i, Focus.edit_j]
  rw [show (∏ i ∈ T.f.rest,
    ((T.f.edit T.a (u*T.t) (u*T.t) i : ℚ) : ℝ) *
      (T.f.edit T.b (v*T.t) (v*T.t) i : ℚ) / T.δ) = T.free from
      Finset.prod_congr rfl (fun i h => by rw [T.f.edit_rest h, T.f.edit_rest h])]
  have h : (((u*T.t : ℚ) : ℝ) * (v*T.t : ℚ)) / T.δ = (u : ℝ) * v * (T.t / 4) := by
    rw [div_eq_iff T.small.1.ne']
    cash only unfold [t]
  rw [h]
  cash only unfold [scale]

lemma scale_identity :
    T.yUnit x * T.zUnit x = x.unit (Fintype.card ι) * T.scale := by
  have h := T.idle_edit 1 1
  simp only [one_mul, Rat.cast_one, one_pow, mul_one] at h
  rw [← h, ← x.scaled_ambient,
    show T.s • (T.f.edit T.a T.t T.t) = T.f.edit T.ay T.dy T.dy from
      T.f.map_edit (T.s * ·),
    show (x.r * T.s) • (T.f.edit T.b T.t T.t) =
      T.f.edit (T.bz x) (T.dz x) (T.dz x) from
      T.f.map_edit ((x.r * T.s) * ·),
    T.prod_edit, T.prod_edit, yUnit, zUnit, sq, sq]

lemma yUnit_cross {p : Nat.Primes} {lo hi : T.Trial}
    (h : Cross p lo hi) :
    T.yUnit hi = 2 * T.yUnit lo := by
  have m : hi.B.m = 2 * lo.B.m := by
    unfold Box.m
    rw [h.band, h.thick, Band.shift_ell]
    ring
  rw [yUnit, m, mul_assoc]
  rfl

/-- Convert a raw score bound to a normalized one. -/
lemma score_scale {score F : ℝ}
    (h : score * T.zUnit x ≤ x.unit (Fintype.card ι) * F) :
    score * T.scale ≤ T.yUnit x * F := by
  apply le_of_mul_le_mul_left _ (x.unit_pos (Fintype.card ι))
  calc
    _ = T.yUnit x * (score * T.zUnit x) := by cash only [T.scale_identity x]
    _ ≤ T.yUnit x * (x.unit (Fintype.card ι) * F) :=
      mul_le_mul_of_nonneg_left h (T.yUnit_pos x).le
    _ = _ := mul_left_comm _ _ _

/-- Lower bound for the large-width length, using both boxes. -/
lemma large {p : Nat.Primes} {lo hi : T.Trial}
    (cross : Cross p lo hi)
    {F G scoreL scoreH ℓ cL cH : ℝ}
    (hF : 0 ≤ F) (hℓ : 0 < ℓ)
    (low : scoreL * T.scale ≤ T.yUnit lo * F)
    (high : scoreH * T.scale ≤ T.yUnit hi * G)
    (spec : cL ≤ scoreL * ℓ)
    (cross_spec : cH ≤ scoreH * ℓ)
    (board : 10^9 * (ℓ * T.yUnit lo * (N / 8)) ≤ cL + cH) :
    T.scale * (10^9 * N / 16) ≤ F + G := by
  have h₁ : T.yUnit lo * (10^9 * (N / 8)) ≤ scoreL + scoreH := by
    apply le_of_mul_le_mul_left _ hℓ
    cash only [spec, cross_spec, board]
  have h₂ := mul_le_mul_of_nonneg_right h₁ T.scale_pos.le
  rw [T.yUnit_cross cross] at high
  have h₃ : T.scale * (10^9 * (N / 8)) ≤ F + 2 * G := by
    apply le_of_mul_le_mul_left _ (T.yUnit_pos lo)
    cash only [low, high, h₂]
  cash only [hF, h₃]

/-- Small-width to large-width growth forces positive quadratic coefficient. -/
lemma force {c P₀ P₁ Pn : ℝ}
    (h0 : 0 ≤ P₀)
    (h1 : P₁ ≤ T.scale * (20*160)^2 + T.scale * (20*160)^2)
    (hn : T.scale * (10^9 * N / 16) ≤ Pn)
    (interp : Pn = (N : ℝ) * P₁ - (N-1 : ℝ) * P₀ +
      (N : ℝ) * (N-1 : ℝ) * (T.t : ℝ)^2 * c) :
    T.free / 10^12 ≤ c := by
  rw [N_real] at hn interp
  have ht : 0 < (T.t : ℝ) := Rat.cast_pos.mpr T.t_pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  cash only [h0, h1, hn, interp, T.scale_pos] unfold [scale]

end Test
end
end OAI.NumberTheory.BSD.C06.Ice
