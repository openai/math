module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Refined
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Stack
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical

/-!
# The separating stack

Design the geometry solving the force equations: the primary pair
plus any number of distant chambers at successively larger scales.
ADS Lemma "Choice of the primary".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll RealArith

open Ultra Filter Topology Finset
open scoped Real

/-! A little real limit notation. -/

abbrev Arr (x : Hy ℝ) (a : ℝ) := Near (𝓝 a) x
scoped infix:50 " ⇝ " => Arr

namespace Arr

variable {x y : Hy ℝ} {a b : ℝ}

theorem con (a : ℝ) : a ⇝ a := Near.const a
theorem add (hx : x ⇝ a) (hy : y ⇝ b) : x+y ⇝ a+b := Near.add hx hy
theorem mul (hx : x ⇝ a) (hy : y ⇝ b) : x*y ⇝ a*b := Near.mul hx hy
theorem sub (hx : x ⇝ a) (hy : y ⇝ b) : x-y ⇝ a-b := Near.sub hx hy
theorem neg (hx : x ⇝ a) : -x ⇝ -a := Near.neg hx
theorem inv (hx : x ⇝ a) (ha : a ≠ 0) : x⁻¹ ⇝ a⁻¹ := Near.inv hx ha
theorem pow (hx : x ⇝ a) (n : ℕ) : x^n ⇝ a^n := Near.pow hx n
theorem div (hx : x ⇝ a) (hy : y ⇝ b) (hb : b ≠ 0) : x/y ⇝ a/b := Near.div hx hy hb
theorem abs (hx : x ⇝ a) : |x| ⇝ |a| := Near.norm hx

theorem src (hx : x ⇝ a) (h : Ev (y = x)) : y ⇝ a :=
  hx.congr (filter_all _ => (¡h).symm)

theorem dest (hx : x ⇝ a) (h : a = b) : x ⇝ b := h ▸ hx
theorem byEq (hx : x ⇝ a) (h : Ev (y = x)) (k : a = b) : y ⇝ b := (hx.src h).dest k

theorem tiny (hx : x ⇝ 0) : x ≺ 1 := near_zero_iff.mp hx

theorem bound (hx : x ⇝ a) : x ≲ 1 := by
  obtain ⟨C,_,h⟩ := hx.bounded
  exact bound_one_iff.mpr ⟨C,filter_all _ => le_of_lt ¡h⟩

theorem sum {ι : Type*} [Fintype ι] {f : Hy (ι → ℝ)} {g : ι → ℝ}
    (h : ∀ i, f i ⇝ g i) :
    ∑ i, f i ⇝ ∑ i, g i :=
  tendsto_finsetSum _ fun i _ => (h i).tendsto

theorem get (hx : x ≲ 1) : ∃ a, x ⇝ a := by
  obtain ⟨c,hc⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le hc

end Arr

theorem every {ι : Type*} [Finite ι] {P : Hy (ι → Prop)} (h : ∀ i, Ev (P i)) :
    Ev (∀ i, P i) :=
  eventually_all.mpr h

/-! For the geometric spacing D tending to infinity,
the first two chambers have radii 2 and 1, and remaining
radii are powers D^(i−1). -/

variable {n : ℕ}

def scale (D : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 2 else D^(i.val-1)

def time (D b : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  if i.val = 0 then b+2 else b - scale D i + x i / D * scale D i

def raw (ω : Fin n → ℝ) (D b : ℝ) (x : Fin n → ℝ) : Pattern n where
  T := time D b x
  R := scale D
  m i := ω i * scale D i

theorem scale_one {D : ℝ} (h : 1 ≤ D) (i : Fin n) : 1 ≤ scale D i := by
  unfold scale; split
  · rarith
  exact one_le_pow₀ h

abbrev High (D : Hy ℝ) := Near atTop D

namespace High

variable {D : Hy ℝ} (d : High D)
include d

theorem ge (c : ℝ) : Ev (c ≤ D) := d.tendsto.eventually (eventually_ge_atTop _)
theorem pos : Ev (0 < D) := d.tendsto.eventually (eventually_gt_atTop _)
theorem nz : Ev (D ≠ 0) := filter_all _ => (¡d.pos).ne'
theorem inv : D⁻¹ ⇝ 0 := tendsto_inv_atTop_zero.comp d.tendsto

theorem one_le (i : Fin n) : Ev (1 ≤ scale D i) :=
  filter_all _ => scale_one ¡(d.ge 1) i

theorem scale_pos (i : Fin n) : Ev (0 < scale D i) :=
  filter_all _ => lt_of_lt_of_le zero_lt_one ¡(d.one_le i)

theorem snz (i : Fin n) : Ev (scale D i ≠ 0) :=
  filter_all _ => (¡(d.scale_pos i)).ne'

theorem power_ratio (a b : ℕ) (hab : a ≤ b) :
    D^a / D^b ⇝ if a = b then 1 else 0 := by
  refine (d.inv.pow (b-a)).byEq ?_ ?_
  · exact filter_all _ => by rw [inv_pow, pow_sub₀ D ¡d.nz hab, ← div_eq_mul_inv, inv_div]
  · split
    · rename_i h; rw [h, Nat.sub_self, pow_zero]
    · exact zero_pow (by omega)

theorem ratio {i j : Fin n} (h : i < j) :
    scale D i / scale D j ⇝ if j.val = 1 then 2 else 0 := by
  have hj : j.val ≠ 0 := by omega
  by_cases hi : i.val = 0
  · refine ((Arr.con 2).mul (d.power_ratio 0 (j.val-1) (Nat.zero_le _))).byEq ?_ ?_
    · exact filter_all _ => by rw [scale, ite_eq_left hi, scale, ite_eq_right hj, pow_zero, ← mul_div_assoc, mul_one]
    · split
      · rw [ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right (by omega), mul_zero]
  · refine (d.power_ratio (i.val-1) (j.val-1) (by omega)).byEq ?_ ?_
    · exact filter_all _ => by rw [scale, ite_eq_right hi, scale, ite_eq_right hj]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem follows {i j : Fin n} (h : i < j) (hi : i.val ≠ 0) :
    D * scale D i / scale D j ⇝ if i.val+1 = j.val then 1 else 0 := by
  refine (d.power_ratio i.val (j.val-1) (by omega)).byEq ?_ ?_
  · exact filter_all _ => by
      rw [scale, ite_eq_right hi, scale, ite_eq_right (by omega), ← pow_succ', Nat.sub_add_cancel (by omega)]
  · exact if_congr (by omega) rfl rfl

end High

/-! Linearizing the force matrix.

We solve for bounded time shifts x. It is also useful to allow
unbounded shifts x = o(D), rescaled to bounded c x; the leading matrix
will apply in this situation too. -/

namespace Linear

def innerRatio (j : Fin n) : ℝ := if j.val = 1 then 2 else 0
def w (j : Fin n) := innerRatio j + 1
def slope (j : Fin n) := 1 / (2 * w j ^ 2)
def gap (a : ℝ) (y : Fin n → ℝ) (i j : Fin n) :=
  -y j - if i.val ≠ 0 ∧ i.val+1 = j.val then 2 * a else 0
def upper (a : ℝ) (y : Fin n → ℝ) (i j : Fin n) :=
  slope j * gap a y i j

def A (a : ℝ) (y : Fin n → ℝ) (i j : Fin n) :=
  if i < j then upper a y i j
  else if j < i then -(innerRatio i * upper a y j i)
  else 0

theorem ratio_nn (j : Fin n) : 0 ≤ innerRatio j := by
  unfold innerRatio; split <;> rarith

theorem wp (j : Fin n) : 0 < w j := add_pos_of_nonneg_of_pos (ratio_nn j) zero_lt_one

theorem slope_pos (j : Fin n) : 0 < slope j :=
  one_div_pos.mpr (mul_pos (by rarith) (pow_pos (wp j) _))

structure Profile (D : Hy ℝ) (x : Hy (Fin n → ℝ)) (c : Hy ℝ)
    (a : ℝ) (y : Fin n → ℝ) : Prop where
  d : High D
  small (j) : x j / D ⇝ 0
  dir : c ⇝ a
  lim (j) : c * x j ⇝ y j

namespace Profile

variable {D : Hy ℝ} {x : Hy (Fin n → ℝ)} {c : Hy ℝ}
  {a : ℝ} {y : Fin n → ℝ} (P : Profile D x c a y) (b : ℝ)
include P

theorem radial {i j : Fin n} (h : i < j) :
    (scale D i + scale D j) / scale D j ⇝ w j :=
  ((P.d.ratio h).add (.con 1)).src (filter_all _ => by rw [add_div, div_self ¡(P.d.snz j)])

theorem delay {i j : Fin n} (h : i < j) :
    (time D b x i - time D b x j) / scale D j ⇝ w j := by
  have hj : j.val ≠ 0 := by omega
  unfold w innerRatio
  by_cases hi : i.val = 0
  · refine (((P.d.ratio h).add (.con 1)).sub (P.small j)).byEq ?_ (sub_zero _)
    exact filter_all _ => by
      rw [time, ite_eq_left hi, time, ite_eq_right hj, show scale D i = 2 from ite_eq_left hi]
      apply (div_eq_iff ¡(P.d.snz j)).mpr
      rarith [div_mul_cancel₀ 2 ¡(P.d.snz j)]
  · refine ((((P.small i).sub (.con 1)).mul (P.d.ratio h)).add
      ((Arr.con 1).sub (P.small j))).byEq ?_ ?_
    · exact filter_all _ => by
        rw [time, ite_eq_right hi, time, ite_eq_right hj]
        apply (div_eq_iff ¡(P.d.snz j)).mpr
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ ¡(P.d.snz j)]
        rarith
    · rw [ite_eq_right (by omega)]; rarith

theorem detune {i j : Fin n} (h : i < j) :
    c * D * (time D b x i - time D b x j - (scale D i + scale D j)) / scale D j ⇝
      gap a y i j := by
  have hj : j.val ≠ 0 := by omega
  unfold gap
  by_cases hi : i.val = 0
  · refine (P.lim j).neg.byEq ?_ (by rw [ite_eq_right (by omega), sub_zero])
    exact filter_all _ => by
      rw [time, ite_eq_left hi, time, ite_eq_right hj, show scale D i = 2 from ite_eq_left hi]
      apply (div_eq_iff ¡(P.d.snz j)).mpr
      rarith [(div_mul_cancel₀ (x j) ¡P.d.nz) * (c * scale D j)]
  · refine (((P.lim j).neg.add ((P.lim i).mul (P.d.ratio h))).sub
      (((Arr.con 2).mul P.dir).mul (P.d.follows h hi))).byEq ?_ ?_
    · exact filter_all _ => by
        rw [time, ite_eq_right hi, time, ite_eq_right hj]
        apply (div_eq_iff ¡(P.d.snz j)).mpr
        rw [sub_mul, add_mul, mul_assoc (c*x i), mul_assoc (2*c),
          div_mul_cancel₀ _ ¡(P.d.snz j), div_mul_cancel₀ _ ¡(P.d.snz j)]
        rarith [(div_mul_cancel₀ (x j) ¡P.d.nz) * (c * scale D j),
          (div_mul_cancel₀ (x i) ¡P.d.nz) * (c * scale D i)]
    · rw [ite_eq_right (by omega), mul_zero, add_zero]
      simp [hi]

omit P in
theorem pull_factor (c D t r : ℝ) {R : ℝ} (h : R ≠ 0) :
    c*D*R * Pair.f t r =
      (t/R * (t/R+r/R) / ((t/R)^2 + (r/R)^2)^2) * (c*D*(t-r)/R) := by
  rw [← add_div, div_pow, div_pow, ← add_div, div_pow, div_div_eq_mul_div]
  unfold Pair.f
  field_simp
  rarith

omit P in
theorem factor_limit (j : Fin n) :
    w j * (w j + w j) / ((w j)^2 + (w j)^2)^2 = slope j := by
  unfold slope
  have h := pow_pos (wp j) 2
  apply (div_eq_div_iff (pow_pos (add_pos h h) _).ne' (mul_pos (by rarith) h).ne').mpr
  rarith

theorem upper_limit (ω : Fin n → ℝ) {i j : Fin n} (h : i < j) :
    c * D * scale D j * (raw ω D b x).pull i j ⇝ upper a y i j := by
  have hp := pow_pos (wp j) 2
  have ht := P.delay b h
  have hr := P.radial h
  have k := (ht.mul (ht.add hr)).div (((ht.pow 2).add (hr.pow 2)).pow 2)
    (pow_pos (add_pos hp hp) _).ne'
  exact ((k.dest (factor_limit j)).mul (P.detune b h)).src <|
    filter_all _ => pull_factor c D _ _ ¡(P.d.snz j)

end Profile
end Linear

theorem skew (p : Pattern n) (i j : Fin n) : p.pull i j = -p.pull j i := by
  unfold Pattern.pull Pair.f
  rw [add_comm (p.R i), ← neg_sub (p.T j), neg_sq, neg_mul, neg_div]

namespace Linear

theorem Profile.matrix {D : Hy ℝ} {x : Hy (Fin n → ℝ)} {c : Hy ℝ}
    {a : ℝ} {y : Fin n → ℝ} (P : Profile D x c a y) (ω : Fin n → ℝ) (b : ℝ)
    (i j : Fin n) :
    c * D * scale D j * (raw ω D b x).pull i j ⇝ A a y i j := by
  unfold A
  split
  · exact P.upper_limit b ω ‹_›
  split
  · rename_i h
    refine ((P.d.ratio h).mul (P.upper_limit b ω h)).neg.src ?_
    exact filter_all _ => by
      rw [skew]
      rarith [(div_mul_cancel₀ (scale D j) ¡(P.d.snz i)) * (c*D*(raw ω D b x).pull j i)]
  · obtain rfl : i = j := by omega
    exact (Arr.con 0).src (filter_all _ => by
      have h0 : (raw ω D b x).pull i i = 0 := by rarith [skew (raw ω D b x) i i]
      rw [h0,mul_zero])

/-! Two triangular systems from the leading matrix A. -/

def row (a : ℝ) (y z : Fin n → ℝ) (i : Fin n) :=
  ∑ j, z j * A a y i j

theorem row_diff (a : ℝ) (y z : Fin n → ℝ) (i j : Fin n) :
    row a y z i - row a y z j = ∑ k, z k * (A a y i k - A a y j k) := by
  simp only [row, mul_sub, sum_sub_distrib]

theorem upper_zero (y : Fin n → ℝ) (i k : Fin n) :
    upper 0 y i k = slope k * -y k := by simp [upper,gap]

/-- Comparison of the zeroth and j-th rows, for ruling out
unbounded time corrections. -/
theorem flat {o : Fin n} (ho : o.val = 0) {y ω : Fin n → ℝ}
    (hp : ∀ j, 0 < ω j) (h0 : y o = 0)
    (h : ∀ j, 0 ≤ y j * (row 0 y ω o - row 0 y ω j)) :
    ∀ j, y j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_contra hj
    have l : o < j := by
      have : o ≠ j := fun e => hj (e ▸ h0)
      omega
    let f k := y j * (ω k * (A 0 y o k - A 0 y j k))
    have neg : f j < 0 := by
      unfold f A
      rw [ite_eq_left l, ite_eq_right (lt_irrefl j), ite_eq_right (lt_irrefl j), sub_zero, upper_zero]
      rarith [mul_pos (hp j) (mul_pos (slope_pos j) (sq_pos_of_ne_zero hj))]
    have nn (k) : f k ≤ 0 := by
      rcases lt_trichotomy k j with lj|rfl|lj
      · have e : A 0 y o k = 0 := by
          unfold A
          split
          · rw [upper_zero, ih k lj, neg_zero, mul_zero]
          · rw [ite_eq_right (by omega)]
        unfold f
        rw [e,A,ite_eq_right lj.not_gt, ite_eq_left lj, upper_zero]
        rarith [mul_nonneg (ratio_nn j) (mul_pos (hp k)
          (mul_pos (slope_pos j) (sq_pos_of_ne_zero hj))).le]
      · exact neg.le
      · unfold f A
        rw [ite_eq_left (l.trans lj), ite_eq_left lj, upper_zero, upper_zero, sub_self, mul_zero, mul_zero]
    apply (h j).not_gt
    rw [row_diff,mul_sum]
    exact sum_neg' (fun k _ => nn k) ⟨j,mem_univ _,neg⟩

/-- Comparison of the zeroth and (j−1)-st rows, for the pivot test. -/
theorem rank {o s : Fin n} (ho : o.val = 0) (hs : s.val = 1)
    {y z : Fin n → ℝ} (h0 : z o = 0) (h1 : z s = 0)
    (h : ∀ i, row 1 y z i = 0) :
    ∀ j, z j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : j = o
    · exact hj ▸ h0
    by_cases hj' : j = s
    · exact hj' ▸ h1
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 = j.val := Nat.sub_add_cancel (by omega)
    have e (k : Fin n) (hk : j ≤ k) :
        A 1 y o k - A 1 y i k = if j = k then 2 * slope k else 0 := by
      rw [A, ite_eq_left (by omega), A, ite_eq_left (by omega)]
      unfold upper gap
      rw [ite_eq_right (by omega), if_congr (show (_ ∧ _) ↔ j = k by omega)
        (Eq.refl (2*1 : ℝ)) rfl]
      split <;> rarith
    have hz : row 1 y z o - row 1 y z i = 0 := by rw [h,h,sub_self]
    rw [row_diff, sum_eq_single_of_mem j (mem_univ _), e j le_rfl, ite_eq_left rfl] at hz
    · exact (mul_eq_zero.mp hz).resolve_right (mul_pos (by rarith) (slope_pos j)).ne'
    · intro k _ kne
      rcases lt_or_ge k j with hk|hk
      · rw [ih k hk, zero_mul]
      · rw [e k hk, ite_eq_right (Ne.symm kne), mul_zero]

end Linear

/-! The force solution. -/

def force (p : Pattern n) (i : Fin n) := ∑ j, p.m j * p.pull i j

theorem force_of_equal {p : Pattern n} {o : Fin n}
    (hp : ∀ j, 0 < p.m j) (h : ∀ j, force p j = force p o) : p.Force := by
  let B := ∑ j, p.m j * force p j
  have hB : B = -B := by
    simp only [B, force, mul_sum]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [skew p j i]; rarith
  have hz : (∑ j, p.m j) * force p o = 0 := by
    have e : (∑ j, p.m j) * force p o = B := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => congrArg (p.m j * ·) (h j).symm
    rarith [e, hB]
  have pos := sum_pos (fun j (_ : j ∈ univ) => hp j) ⟨o, mem_univ _⟩
  exact fun j => (h j).trans ((mul_eq_zero.mp hz).resolve_left pos.ne')

namespace Solve

theorem force_cont {D : ℝ} (hD : 1 ≤ D) (ω : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    Continuous (fun x => force (raw ω D b x) i) := by
  have t (j : Fin n) : Continuous (fun x => time D b x j) := by
    unfold time
    split
    · exact continuous_const
    · have a : Continuous (fun x : Fin n → ℝ => x j) := continuous_apply j
      exact continuous_const.fun_add ((a.div_const D).fun_mul continuous_const)
  unfold force
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  have s := (t i).sub (t j)
  have p : 0 < scale D i + scale D j := by rarith [scale_one hD i, scale_one hD j]
  have r : Continuous (fun _ : Fin n → ℝ => (scale D i + scale D j)^2) := continuous_const
  exact (s.mul ((s.pow 2).sub r)).div
    (((s.pow 2).add r).pow 2)
    (fun _ => (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos p _)) _).ne')

def cut (H y : ℝ) := max (-H) (min H y)

theorem clipped {H x y : ℝ} (h : 0 ≤ H) (e : cut H (x+y) = x) :
    0 ≤ x*y ∧ (|x| < H → y = 0) := by
  unfold cut at e
  rcases le_total H (x+y) with h₁|h₁
  · rw [min_eq_left h₁, max_eq_right (by rarith [h])] at e
    subst x
    exact ⟨mul_nonneg h (by rarith [h₁]), fun a => (a.not_ge (le_abs_self H)).elim⟩
  rw [min_eq_right h₁] at e
  rcases le_total (-H) (x+y) with h₂|h₂
  · rw [max_eq_right h₂] at e
    have k : y = 0 := by rarith [e]
    simp [k]
  · rw [max_eq_left h₂] at e
    subst x
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h) (by rarith [h₂]),
      fun a => (a.not_ge (by rw [abs_neg]; exact le_abs_self H)).elim⟩

def step (o : Fin n) (ω : Fin n → ℝ) (b D : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  let f := force (raw ω D b x)
  if i = o then 0 else cut (√D) (x i + (f o - f i))

theorem step_bound (o : Fin n) (ω : Fin n → ℝ) (b D : ℝ)
    (x : Fin n → ℝ) (i : Fin n) : |step o ω b D x i| ≤ √D := by
  have p := Real.sqrt_nonneg D
  simp only [step]
  split
  · rw [abs_zero]; exact p
  · exact abs_le.mpr ⟨le_max_left .., max_le (by rarith [p]) (min_le_left ..)⟩

theorem fixed {D : ℝ} (hd : 1 ≤ D) (o : Fin n) (ω : Fin n → ℝ) (b : ℝ) :
    ∃ x, step o ω b D x = x := by
  refine Cubical.exists_fixed_of_isBounded_range (continuous_pi fun i => ?_) ?_
  · simp only [step]; split
    · exact continuous_const
    · have a : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
      have k := a.fun_add ((force_cont hd ω b o).sub (force_cont hd ω b i))
      exact continuous_const.max (continuous_const.min k)
  · refine isBounded_iff_forall_norm_le.mpr ⟨√D, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg D)).mpr (step_bound o ω b D x)

/-- The only way rows fail to agree is at clipping, and then
the force discrepancy carries a sign. -/
theorem row {o : Fin n} {ω : Fin n → ℝ} {b D : ℝ} {x : Fin n → ℝ}
    (h : step o ω b D x = x) (i : Fin n) :
    let f := force (raw ω D b x)
    0 ≤ x i * (f o - f i) ∧ (|x i| < √D → f o - f i = 0) := by
  by_cases hi : i = o
  · simp [hi]
  · have g := congrFun h i
    simp only [step, ite_eq_right hi] at g
    exact clipped (Real.sqrt_nonneg _) g

section Limit
variable {o : Fin n} {ω : Fin n → ℝ} {b : ℝ}
  {D : Hy ℝ} (d : High D)
  {x : Hy (Fin n → ℝ)} (fix : Ev (step o ω b D x = x))
include d

theorem sqrt_high : High (√D) := Real.tendsto_sqrt_atTop.comp d.tendsto

include fix

theorem small (i : Fin n) : x i / D ⇝ 0 := by
  apply near_zero_iff.mpr
  refine Bound.trans_strict (Bound.of_abs_le ?_) (sqrt_high d).inv.tiny
  filter_upwards [fix,d.pos,(sqrt_high d).pos] with _ h p q
  rw [abs_div, abs_of_pos p, abs_of_pos (inv_pos.mpr q)]
  apply (div_le_iff₀ p).mpr
  have g := step_bound o ω b D x i
  rw [h] at g
  refine g.trans (le_of_eq ?_)
  exact (inv_mul_eq_iff_eq_mul₀ q.ne').mpr (Real.mul_self_sqrt p.le).symm |>.symm

omit d in
theorem flat {c : Hy ℝ} {y : Fin n → ℝ}
    (ho : o.val = 0) (hp : ∀ j, 0 < ω j) (P : Linear.Profile D x c 0 y) : y = 0 := by
  have m (i) : c * D * force (raw ω D b x) i ⇝ Linear.row 0 y ω i := by
    unfold force Linear.row
    simp only [mul_sum]
    refine Arr.sum (fun j => ?_)
    refine ((Arr.con (ω j)).mul (P.matrix ω b i j)).src ?_
    exact filter_all _ => by
      change c * D * (ω j * scale D j * _) = _
      rarith
  apply funext
  refine Linear.flat ho hp ?_ (fun i => ?_)
  · apply (P.lim o).eq_of_const
    filter_upwards [fix] with _ h
    rw [← h, step]
    simp
  · refine (Arr.con 0).le ((P.lim i).mul ((m o).sub (m i))) ?_
    filter_upwards [fix,P.d.pos] with _ h p
    rarith [mul_nonneg (mul_nonneg (sq_nonneg c) p.le) (row h i).1]

theorem limit (ho : o.val = 0) (hp : ∀ j, 0 < ω j) :
    ∃ y : Fin n → ℝ, Linear.Profile D x 1 1 y := by
  let c : Hy ℝ := (1 + ‖x‖)⁻¹
  have cp : Ev (0 < c) :=
    filter_all _ => inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x))
  have e : Ev (c + ‖c • x‖ = 1) := by
    filter_upwards [cp] with _ p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p]
    have k : (1 + ‖x‖) ≠ 0 := by positivity
    change c + c * _ = _
    calc
      _ = c * (1 + ‖x‖) := by rarith
      _ = 1 := inv_mul_cancel₀ k
  obtain ⟨y,hy⟩ := exists_near_of_norm_le (x := c • x) (C := 1)
    (filter_all _ => by rarith [¡cp, ¡e])
  have hc : c ⇝ 1 - ‖y‖ :=
    ((Arr.con 1).sub hy.norm).src (filter_all _ => by rarith [¡e])
  have P : Linear.Profile D x c (1 - ‖y‖) y :=
    ⟨d, small d fix, hc, fun j => hy.apply j⟩
  have nz : 1 - ‖y‖ ≠ 0 := by
    intro h
    rw [h] at P
    rw [flat fix ho hp P, norm_zero, sub_zero] at h
    exact one_ne_zero h
  refine ⟨fun j => y j / (1 - ‖y‖), d, P.small, .con 1, fun j => ?_⟩
  exact ((P.lim j).div hc nz).src (filter_all _ => by rw [mul_div_cancel_left₀ _ (¡cp).ne', one_mul])

end Limit

/-! Pivot test: if it fails, there is a unit null vector
(in the scaled coordinates). -/

theorem null {o s : Fin n} {p : Pattern n} (D : ℝ)
    (hr : ∀ j, p.R j ≠ 0) (h : ¬ p.Pivots o s) :
    ∃ z : Fin n → ℝ, z o = 0 ∧ z s = 0 ∧ ‖z‖ = 1 ∧
      ∀ i, ∑ j, z j * (D * p.R j * p.pull i j) = 0 := by
  unfold Pattern.Pivots at h
  push Not at h
  obtain ⟨x,h0,h1,hx,k,hk⟩ := h
  let u := fun j => x j / p.R j
  have ne : u ≠ 0 := fun h => div_ne_zero hk (hr k) (congrFun h k)
  refine ⟨‖u‖⁻¹ • u, ?_, ?_, ?_, fun i => ?_⟩
  · simp [u,h0]
  · simp [u,h1]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  · calc
      _ = ‖u‖⁻¹ * D * ∑ j, x j * p.pull i j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
        change ‖u‖⁻¹ * (x j / p.R j) * _ = _
        rarith [div_mul_cancel₀ (x j) (hr j) * (‖u‖⁻¹ * D * p.pull i j)]
      _ = 0 := by rw [hx i, mul_zero]

theorem pivot {o s : Fin n} (ho : o.val = 0) (hs : s.val = 1)
    (ω : Fin n → ℝ) (b : ℝ) {D : Hy ℝ} {x : Hy (Fin n → ℝ)}
    {y : Fin n → ℝ} (P : Linear.Profile D x 1 1 y) :
    Ev ((raw ω D b x).Pivots o s) := by
  by_contra h
  obtain ⟨z,hz⟩ : ∃ z : Hy (Fin n → ℝ),
      Ev (z o = 0 ∧ z s = 0 ∧ ‖z‖ = 1 ∧
        ∀ i, ∑ j, z j * (1 * D * scale D j * (raw ω D b x).pull i j) = 0) :=
    ev_exists.mp (filter_all _ => null (1 * D) ¡(every P.d.snz) ¡(ev_not.mpr h))
  obtain ⟨u,hu⟩ := exists_near_of_norm_le (x := z) (C := 1)
    (filter_all _ => (¡hz).2.2.1.le)
  have r (i) : Linear.row 1 y u i = 0 := by
    have m : ∑ j, z j * (1 * D * scale D j * (raw ω D b x).pull i j) ⇝
        Linear.row 1 y u i :=
      Arr.sum (fun j => Arr.mul (hu.apply j) (P.matrix ω b i j))
    exact m.eq_of_const (filter_all _ => (¡hz).2.2.2 i)
  have q : u = 0 := funext <| Linear.rank ho hs
    ((hu.apply o).eq_of_const (filter_all _ => (¡hz).1))
    ((hu.apply s).eq_of_const (filter_all _ => (¡hz).2.1))
    r
  have v : ‖u‖ = 1 := hu.norm.eq_of_const (filter_all _ => (¡hz).2.2.1)
  rw [q, norm_zero] at v; exact zero_ne_one v

end Solve

theorem force_stack {D : Hy ℝ} (d : High D)
    {o s : Fin n} (ho : o.val = 0) (hs : s.val = 1)
    {ω : Fin n → ℝ} (hp : ∀ j, 0 < ω j) (b : ℝ) :
    ∃ (x : Hy (Fin n → ℝ)) (y : Fin n → ℝ),
      Linear.Profile D x 1 1 y ∧
      Ev (raw ω D b x).Force ∧ Ev ((raw ω D b x).Pivots o s) := by
  obtain ⟨x,hx⟩ : ∃ x : Hy (Fin n → ℝ), Ev (Solve.step o ω b D x = x) :=
    ev_exists.mp (filter_all _ => Solve.fixed ¡(d.ge 1) o ω b)
  obtain ⟨y,P⟩ := Solve.limit d hx ho hp
  refine ⟨x, y, P, ?_, Solve.pivot ho hs ω b P⟩
  have k (j) : Ev (|x j| < √D) := by
    have k : x j ⇝ y j := (P.lim j).src (filter_all _ => (one_mul _).symm)
    obtain ⟨C,_,g⟩ := k.bounded
    exact filter_all _ => lt_of_lt_of_le ¡g ¡((Solve.sqrt_high d).ge C)
  filter_upwards [every d.scale_pos, hx, every k] with _ hr h g
  exact force_of_equal (o := o) (fun j => mul_pos (hp j) (hr j))
    (fun j => (sub_eq_zero.mp ((Solve.row h j).2 (g j))).symm)

/-! Geometric parameters, robust under final genericity adjustment. -/

def Outer (i : Fin n) := 2 ≤ i.val

def tail (n : ℕ) := univ.filter (fun i : Fin n => 2 ≤ i.val)

theorem mem_tail {i : Fin n} : i ∈ tail n ↔ Outer i := by simp [tail,Outer]

structure Recipe (n : ℕ) extends Inner where
  o : Fin n
  s : Fin n
  os : o.val = 0
  ss : s.val = 1
  many : 7 ≤ n
  odd : Odd n
  ω : Fin n → ℝ
  ωo : ω o = m / 2
  ωs : ω s = 1
  pos (i) : 0 < ω i
  inj : Function.Injective ω
  heavy : 20 ≤ ∑ i ∈ tail n, ω i

namespace Recipe

variable (r : Recipe n)

theorem mpos : 0 < r.m := by rarith [r.mass.1]
theorem first (i : Fin n) : r.o ≤ i := by have := r.os; omega
theorem lt : r.o < r.s := by have := r.os; have := r.ss; omega

theorem split (i : Fin n) : i = r.o ∨ i = r.s ∨ Outer i := by
  have := r.os; have := r.ss; unfold Outer; omega

theorem outer_lt {i : Fin n} (hi : Outer i) : r.s < i := by
  have := r.ss; unfold Outer at hi; omega

theorem scale_o (D : ℝ) : scale D r.o = 2 := ite_eq_left r.os

theorem scale_s (D : ℝ) : scale D r.s = 1 := by simp [scale,r.ss]

end Recipe

theorem decomp {o s : Fin n} (ho : o.val = 0) (hs : s.val = 1)
    {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ∑ i, f i = f s + (f o + ∑ i ∈ tail n, f i) := by
  have e : (univ : Finset (Fin n)) = insert s (insert o (tail n)) := by
    ext i; simp only [mem_univ, mem_insert, mem_tail, Outer, true_iff]; omega
  have go : o ∉ tail n := by rw [mem_tail,Outer]; omega
  have gs : s ∉ insert o (tail n) := by rw [mem_insert,mem_tail,Outer]; omega
  rw [e, sum_insert gs, sum_insert go]

structure Geometry (r : Recipe n) (D : Hy ℝ) (p : Hy (Pattern n)) : Prop where
  d : High D
  force : Ev p.Force
  size (i) : p.R i / scale D i ⇝ 1
  weights (i) : p.m i / scale D i ⇝ r.ω i
  To : p.T r.o ⇝ 3-r.a
  phase {i j : Fin n} : i < j →
    ∃ c, D*(p.T i - p.T j - (p.R i + p.R j)) / scale D j ⇝ c

namespace High

variable {D : Hy ℝ} (d : High D)
include d

theorem thin {x : Hy ℝ} (h : Ev (|x| ≤ D⁻¹ ^ 2)) : D*x ⇝ 0 := by
  apply near_zero_iff.mpr
  refine Bound.trans_strict (Bound.of_abs_le ?_) d.inv.tiny
  filter_upwards [h, d.pos] with _ g p
  rw [abs_mul, abs_of_pos p, abs_of_pos (inv_pos.mpr p)]
  calc
    _ ≤ D * D⁻¹^2 := mul_le_mul_of_nonneg_left g p.le
    _ = _ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ p.ne', one_mul]

theorem shrink {x : Hy ℝ} {a : ℝ} (h : D * x ⇝ a) : x ⇝ 0 :=
  (d.inv.mul h).byEq (filter_all _ => by rw [inv_mul_cancel_left₀ ¡d.nz]) (zero_mul _)

theorem divide (i : Fin n) {x : Hy ℝ} (h : x ⇝ 0) : x / scale D i ⇝ 0 := by
  apply near_zero_iff.mpr
  refine Bound.trans_strict (.of_abs_le ?_) h.tiny
  exact filter_all _ => by
    rw [abs_div, abs_of_pos ¡(d.scale_pos i)]
    exact div_le_self (abs_nonneg x) ¡(d.one_le i)

end High

/-- Use a sufficiently small tolerance (D⁻²) for the genericity refinement. -/
theorem robust {r : Recipe n} {D : Hy ℝ} {p : Hy (Pattern n)}
    {x : Hy (Fin n → ℝ)} {y : Fin n → ℝ} (P : Linear.Profile D x 1 1 y)
    (hf : Ev p.Force)
    (close : Ev (
      let q := raw r.ω D (1-r.a) x
      ∀ i, |p.T i - q.T i| ≤ D⁻¹ ^ 2 ∧ |p.R i - q.R i| ≤ D⁻¹ ^ 2 ∧
        |p.m i - q.m i| ≤ D⁻¹ ^ 2)) :
    Geometry r D p := by
  have t (i) : D * (p.T i - time D (1-r.a) x i) ⇝ 0 :=
    P.d.thin (filter_all _ => ((¡close) i).1)
  have s (i) : D * (p.R i - scale D i) ⇝ 0 :=
    P.d.thin (filter_all _ => ((¡close) i).2.1)
  have m (i) : D * (p.m i - r.ω i * scale D i) ⇝ 0 :=
    P.d.thin (filter_all _ => ((¡close) i).2.2)
  refine ⟨P.d,hf,?_,?_,?_,?_⟩
  · intro i
    exact ((P.d.divide i (P.d.shrink (s i))).add (.con 1)).byEq
      (filter_all _ => by rw [sub_div, div_self ¡(P.d.snz i), sub_add_cancel]) (zero_add _)
  · intro i
    exact ((P.d.divide i (P.d.shrink (m i))).add (.con (r.ω i))).byEq
      (filter_all _ => by rw [sub_div, mul_div_cancel_right₀ _ ¡(P.d.snz i), sub_add_cancel])
      (zero_add _)
  · exact ((P.d.shrink (t _)).add (.con (1-r.a+2))).byEq
      (filter_all _ => by rw [time, ite_eq_left r.os, sub_add_cancel]) (by rarith)
  · intro i j h
    have f := ((t i).sub (t j)).sub ((s i).add (s j))
    exact ⟨_, ((P.detune (1-r.a) h).add (P.d.divide j (f.dest (by rarith)))).src <|
      filter_all _ => by rw [← add_div]; congr 1; rarith⟩

/-! Reading off the geometry. -/

theorem cap {x y : Hy ℝ} {a : ℝ} (h : x / y ⇝ a) (hy : Ev (y ≠ 0)) : x ≲ y := by
  obtain ⟨C,c⟩ := bound_one_iff.mp h.bound
  refine Bound.of_at C ?_
  filter_upwards [c,hy] with _ k nz
  rw [abs_div] at k
  exact (div_le_iff₀ (abs_pos.mpr nz)).mp k

theorem both {x y : Hy ℝ} {a : ℝ} (h : x / y ⇝ a) (ha : a ≠ 0) (hy : Ev (y ≠ 0)) :
    x ≐ y := by
  refine ⟨cap h hy, cap ((h.inv ha).src (filter_all _ => (inv_div ..).symm)) ?_⟩
  filter_upwards [h.ev_ne (Arr.con 0) ha] with _ k
  intro e; exact k (by rw [e,zero_div])

theorem positive {x y : Hy ℝ} {a : ℝ} (h : x / y ⇝ a) (ha : 0 < a) (hy : Ev (0 < y)) :
    Ev (0 < x) :=
  filter_all _ => (div_pos_iff_of_pos_right ¡hy).mp ¡(h.ev_pos ha)

namespace Geometry

open Linear

variable {r : Recipe n} {D : Hy ℝ} {p : Hy (Pattern n)}
    (g : Geometry r D p)
include g

theorem rp (i) : Ev (0 < p.R i) := positive (g.size i) zero_lt_one (g.d.scale_pos i)
theorem mp (i) : Ev (0 < p.m i) := positive (g.weights i) (r.pos i) (g.d.scale_pos i)
theorem rn (i) : Ev (p.R i ≠ 0) := filter_all _ => (¡(g.rp i)).ne'
theorem mn (i) : Ev (p.m i ≠ 0) := filter_all _ => (¡(g.mp i)).ne'

theorem unit {i : Fin n} {x : Hy ℝ} {a : ℝ} (h : x / scale D i ⇝ a) :
    x / p.R i ⇝ a :=
  (h.div (g.size i) one_ne_zero).byEq
    (filter_all _ => (div_div_div_cancel_right₀ ¡(g.d.snz i) ..).symm)
    (div_one _)

theorem weight (i) : p.m i / p.R i ⇝ r.ω i := g.unit (g.weights i)

theorem base (i) : p.R i ≐ scale D i :=
  both (g.size i) one_ne_zero (g.d.snz i)

theorem mass (i) : p.R i ≐ p.m i :=
  (both (g.weight i) (r.pos i).ne' (g.rn i)).symm

theorem Ro : p.R r.o ⇝ 2 :=
  ((g.size r.o).mul (.con 2)).byEq
    (filter_all _ => by rw [r.scale_o, div_mul_cancel₀ _ (by rarith)]) (one_mul _)
theorem Rs : p.R r.s ⇝ 1 :=
  (g.size r.s).src (filter_all _ => by rw [r.scale_s, div_one])

theorem mo : p.m r.o ⇝ r.m :=
  ((g.weight r.o).mul g.Ro).byEq
    (filter_all _ => (div_mul_cancel₀ _ ¡(g.rn r.o)).symm) (by rw [r.ωo]; rarith)
theorem ms : p.m r.s ⇝ 1 :=
  ((g.weight r.s).mul g.Rs).byEq
    (filter_all _ => (div_mul_cancel₀ _ ¡(g.rn r.s)).symm) (by rw [r.ωs,mul_one])

theorem ratio {i j : Fin n} (h : i < j) :
    p.R i / p.R j ⇝ innerRatio j :=
  g.unit <| ((g.size i).mul (g.d.ratio h)).byEq
    (filter_all _ => (div_mul_div_cancel₀ ¡(g.d.snz i)).symm) (one_mul _)

theorem radial {i j : Fin n} (h : i < j) :
    (p.R i + p.R j) / p.R j ⇝ w j :=
  ((g.ratio h).add (.con 1)).src (filter_all _ => by rw [add_div, div_self ¡(g.rn j)])

theorem gap {i j : Fin n} (h : i < j) :
    (p.T i - p.T j) / p.R j ⇝ w j := by
  obtain ⟨_,k⟩ := g.phase h
  have z : (p.T i - p.T j - (p.R i + p.R j)) / p.R j ⇝ 0 :=
    g.d.shrink ((g.unit k).src (filter_all _ => (mul_div_assoc ..).symm))
  exact (z.add (g.radial h)).byEq
    (filter_all _ => by rw [← add_div, sub_add_cancel]) (zero_add _)

theorem Ts : p.T r.s ⇝ -r.a :=
  (g.To.sub ((g.gap r.lt).mul g.Rs)).byEq
    (filter_all _ => by rw [div_mul_cancel₀ _ ¡(g.rn r.s), sub_sub_cancel])
    (by rw [w, innerRatio, ite_eq_left r.ss]; rarith)

theorem tiny {i j : Fin n} (h : i < j) (hj : Outer j) :
    p.R i / p.R j ⇝ 0 :=
  (g.ratio h).dest (ite_eq_right (by unfold Outer at hj; omega))

theorem inverse {j : Fin n} (hj : Outer j) : 1 / p.R j ⇝ 0 :=
  (((Arr.con 1).div g.Rs one_ne_zero).mul (g.tiny (r.outer_lt hj) hj)).byEq
    (filter_all _ => (div_mul_div_cancel₀ ¡(g.rn r.s)).symm) (mul_zero _)

theorem distant {j : Fin n} (hj : Outer j) : p.T j / p.R j ⇝ -1 :=
  ((g.Ts.mul (g.inverse hj)).sub (g.gap (r.outer_lt hj))).byEq
    (filter_all _ => by rw [← mul_div_assoc,mul_one,← sub_div,sub_sub_cancel])
    (by rw [w, innerRatio, ite_eq_right (by unfold Outer at hj; omega)]; rarith)

theorem normalized (i) : ∃ t, p.T i / p.R i ⇝ t := by
  rcases r.split i with h|h|h
  · subst i; exact ⟨_, g.To.div g.Ro (by rarith)⟩
  · subst i; exact ⟨_, g.Ts.div g.Rs one_ne_zero⟩
  · exact ⟨_, g.distant h⟩

theorem earlier {i j : Fin n} (h : i < j) : Ev (p.T j < p.T i) :=
  filter_all _ => sub_pos.mp ¡(positive (g.gap h) (wp j) (g.rp j))

theorem different {i j : Fin n} (h : i < j) : Ev (p.R i ≠ p.R j) := by
  have k : innerRatio j ≠ 1 := by unfold innerRatio; split <;> rarith
  filter_upwards [(g.ratio h).ev_ne (Arr.con 1) k, g.rn j] with _ u v
  intro e; exact u (by rw [e, div_self v])

theorem error_aux {i j : Fin n} (h : i < j) :
    D * (|p.T i - p.T j| / (p.R i + p.R j) - 1) ≲ 1 := by
  obtain ⟨_,k⟩ := g.phase h
  refine Arr.bound (((g.unit k).div (g.radial h) (wp j).ne').src ?_)
  filter_upwards [g.rp i, g.rp j, g.earlier h] with _ pi pj e
  rw [div_div_div_cancel_right₀ pj.ne', mul_div_assoc, sub_div,
    div_self (add_pos pi pj).ne', abs_of_pos (sub_pos.mpr e)]

theorem error (i j) (h : i ≠ j) :
    D * (|p.T i - p.T j| / (p.R i + p.R j) - 1) ≲ 1 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact g.error_aux h
  · refine Bound.trans (.of_ev_eq ?_) (g.error_aux h)
    exact filter_all _ => by rw [abs_sub_comm, add_comm (p.R i)]

theorem superior (i) : p.R i ≲ D^n := by
  refine (g.base i).bound.trans (.of_at 2 ?_)
  filter_upwards [g.d.ge 1, g.d.scale_pos i] with _ hp pos
  have a := one_le_pow₀ hp (n := n)
  rw [abs_of_pos pos, abs_of_pos (by rarith [a]), scale]
  split
  · rarith [a]
  · have k : D^(i.val-1) ≤ D^n := pow_le_pow_right₀ hp (by omega)
    rarith [k,a]

theorem more {i} (hi : Outer i) : D ≲ p.R i := by
  refine Bound.trans (.of_le (filter_all _ => (¡g.d.pos).le) ?_) (g.base i).2
  unfold Outer at hi
  exact filter_all _ => by
    rw [scale, ite_eq_right (by omega)]
    exact le_self_pow₀ ¡(g.d.ge 1) (by omega)

theorem apart {i j} (h : i < j) (hj : Outer j) : D * p.R i ≲ p.R j := by
  by_cases hi : i = r.o
  · subst i
    have f := (Bound.refl D).mul g.Ro.bound
    simp only [mul_one] at f
    exact f.trans (g.more hj)
  · have f := (Bound.refl D).mul (g.base i).bound
    have k : i.val ≠ 0 := by have := r.os; omega
    exact f.trans ((cap (g.d.follows h k) (g.d.snz j)).trans (g.base j).2)

theorem fT {i j} (h : i < j) :
    Ev (0 < Pair.fT (p.T i - p.T j) (p.R i + p.R j)) := by
  have t := g.gap h
  have b := g.radial h
  have a := (((((Arr.con 6).mul (t.pow 2)).mul (b.pow 2)).sub (t.pow 4)).sub
    (b.pow 4)).ev_pos (by rarith [pow_pos (wp j) 4])
  filter_upwards [a,g.rp i,g.rp j] with _ k pi pj
  unfold Pair.fT
  apply div_pos _ (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (pow_pos (add_pos pi pj) _)) _)
  rw [div_pow, div_pow, div_pow, div_pow, ← mul_div_assoc 6, div_mul_div_comm,
    ← pow_add, ← sub_div, ← sub_div] at k
  exact (div_pos_iff_of_pos_right (pow_pos pj _)).mp k

theorem rank :
    Ev (∀ i j, i ≠ j → 0 < Pair.fT (p.T i - p.T j) (p.R i + p.R j)) := by
  refine every fun i => every fun j => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · exact filter_all _ => fun _ => ¡(g.fT h)
  · exact filter_all _ => fun k => (k rfl).elim
  · filter_upwards [g.fT h] with _ k _
    unfold Pair.fT
    rw [add_comm (p.R i), ← neg_sub (p.T j), neg_sq,
      show (-(p.T j - p.T i))^4 = (p.T j - p.T i)^4 by rarith]
    exact k

omit g in
theorem inject {x : Hy (Fin n → ℝ)} (h : ∀ i j, i < j → Ev (x i ≠ x j)) :
    Ev (Function.Injective x) := by
  have e : Ev (∀ i j, x i = x j → i = j) := by
    refine every fun i => every fun j => ?_
    rcases lt_trichotomy i j with l|rfl|l
    · exact filter_all _ => fun u => ((¡(h i j l)) u).elim
    · exact filter_all _ => fun _ => rfl
    · exact filter_all _ => fun u => ((¡(h j i l)) u.symm).elim
  exact filter_all _ => fun i j => (¡e) i j

theorem to_shape
    (locks : Ev (∀ i, 0 < p.lock i))
    (equator : Ev (516/1000 < p.equator))
    (pole : Ev (p.equator < p.pole)) :
    Ev p.Shape := by
  have hi : Ev (0 < p.T r.o) := g.To.ev_pos (by rarith [r.phase.2])
  have hs : Ev (p.T r.s < 0) := g.Ts.ev_lt (Arr.con 0) (by rarith [r.phase.1])
  have lo : Ev (∀ i, i ≠ r.o → p.T i < 0) := by
    refine every fun i => ?_
    rcases r.split i with h|h|h
    · exact filter_all _ => fun k => (k h).elim
    · subst i; exact filter_all _ => fun _ => ¡hs
    · exact filter_all _ => fun _ => lt_trans ¡(g.earlier (r.outer_lt h)) ¡hs
  have ti : Ev (Function.Injective p.T) :=
    inject (fun _ _ h => filter_all _ => (¡(g.earlier h)).ne')
  have ri : Ev (Function.Injective p.R) :=
    inject (fun _ _ => g.different)
  have mi : Ev (Function.Injective (fun i => p.m i / p.R i)) :=
    inject (fun i j h => (g.weight i).ev_ne (g.weight j) (r.inj.ne h.ne))
  exact filter_all _ => {
    many := r.many
    R_pos := ¡(every g.rp)
    m_pos := ¡(every g.mp)
    T_ne := fun i => by
      by_cases h : i = r.o
      · rw [h]; exact (¡hi).ne'
      · exact ((¡lo) i h).ne
    T_inj := ¡ti
    R_inj := ¡ri
    single := ⟨_, ¡hi, fun i h => by_contra fun k => ((¡lo) i k).not_gt h⟩
    minority := ¡mi
    force := ¡g.force
    rank := ¡g.rank
    lock_pos := ¡locks
    equator := ¡equator
    pole := ¡pole
  }

end Geometry

/-! Lock and rate tests. -/

namespace Arr

variable {x y : Hy ℝ} {a b : ℝ}

theorem F (hx : x ⇝ a) (hy : y ⇝ b) (p : 0 < b) :
    Pair.F x y ⇝ Pair.F a b :=
  (hx.prodMk hy).map_nhds (F_cont p)

theorem f (hx : x ⇝ a) (hy : y ⇝ b) (p : 0 < b) :
    Pair.f x y ⇝ Pair.f a b :=
  (hx.mul ((hx.pow 2).sub (hy.pow 2))).div
    (((hx.pow 2).add (hy.pow 2)).pow 2) (by positivity)

theorem dR (hx : x ⇝ a) (hy : y ⇝ b) (p : 0 < b) :
    Pair.dR x y ⇝ Pair.dR a b :=
  (hy.neg.mul (((con 3).mul (hx.pow 2)).add (hy.pow 2))).div
    (((hx.pow 2).add (hy.pow 2)).pow 2) (by positivity)

theorem pulse (hx : x ⇝ a) (hy : y ⇝ b)
    {u v : Hy ℝ} {c d : ℝ} (hu : u ⇝ c) (hv : v ⇝ d)
    (p : 0 < b) (q : 0 < d) :
    impulse x y u v ⇝ impulse a b c d :=
  ((hu.neg.F hv q).sub ((hx.sub hu).F (hy.add hv) (add_pos p q))).add
    (hy.mul ((hx.sub hu).dR (hy.add hv) (add_pos p q)))

end Arr

namespace Pulse

theorem path (t u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x => Pair.F (t*x-u) (x+1))
      (-t * Pair.f (t*x-u) (x+1) + Pair.dR (t*x-u) (x+1)) x := by
  let y := t*x-u
  let z := x+1
  have p : 0 < y^2 + z^2 := by unfold z; positivity
  have h := hasDerivAt_id' x
  have n := ((h.const_mul t).sub_const u).pow 2
  have d := n.add ((h.add_const 1).pow 2)
  refine (((d.log p.ne').neg.div_const 2).add (n.div d p.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  change -( (2*y*t + 2*z)/(y^2+z^2) )/2 + ((2*y*t)*(y^2+z^2) -
    y^2*(2*y*t+2*z)) / (y^2+z^2)^2 =
    -t * Pair.f y z + Pair.dR y z
  generalize y = a, z = b at p ⊢
  unfold Pair.f Pair.dR
  field_simp
  rarith

theorem step (t u : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ x ∈ Set.Ioo 0 δ,
      impulse (t*δ) δ u 1 / δ =
      t * Pair.f (t*x-u) (x+1) - Pair.dR (t*x-u) (x+1) +
        Pair.dR (t*δ-u) (δ+1) := by
  obtain ⟨x,h,e⟩ := exists_hasDerivAt_eq_slope
    (fun a => Pair.F (t*a-u) (a+1))
    (fun a => -t * Pair.f (t*a-u) (a+1) + Pair.dR (t*a-u) (a+1)) p
    (fun _ h => (path t u h.1).continuousAt.continuousWithinAt)
    (fun _ h => path t u h.1.le)
  rw [mul_zero, zero_sub, zero_add, sub_zero] at e
  refine ⟨x,h, (div_eq_iff p.ne').mpr ?_⟩
  unfold impulse
  rarith [(eq_div_iff p.ne').mp e]

/-- No appreciable lock contribution from a larger chamber. -/
theorem forward {t δ u : Hy ℝ} {a : ℝ}
    (ht : t ⇝ a) (d : δ ⇝ 0) (p : Ev (0 < δ)) (hu : u ⇝ -1) :
    impulse (t*δ) δ u 1 / δ ⇝ 0 := by
  obtain ⟨x,h⟩ : ∃ x : Hy ℝ, Ev (x ∈ Set.Ioo 0 δ ∧
      impulse (t*δ) δ u 1 / δ =
      t * Pair.f (t*x-u) (x+1) - Pair.dR (t*x-u) (x+1) + Pair.dR (t*δ-u) (δ+1)) :=
    ev_exists.mp (filter_all _ => step t u ¡p)
  have g : x ⇝ 0 := near_zero_iff.mpr <|
    Bound.trans_strict (.of_le (filter_all _ => (¡h).1.1.le)
      (filter_all _ => (¡h).1.2.le)) d.tiny
  have s := (ht.mul g).sub hu
  have b := g.add (.con 1)
  have pos : (0 : ℝ) < 0+1 := by rarith
  refine (((ht.mul (s.f b pos)).sub (s.dR b pos)).add
    (((ht.mul d).sub hu).dR (d.add (.con 1)) pos)).byEq
      (filter_all _ => (¡h).2) ?_
  simp [Pair.f]

theorem scale_F (u : ℝ) {v c : ℝ} (hv : 0 < v) (p : 0 < c) :
    Pair.F (u*c) (v*c) = Pair.F u v - Real.log c := by
  have d : 0 < u^2 + v^2 := by positivity
  have z := pow_pos p 2
  unfold Pair.F
  rw [mul_pow, mul_pow, ← add_mul, Real.log_mul d.ne' z.ne', Real.log_pow,
    mul_div_mul_right _ _ z.ne']
  push_cast
  rarith

/-- Nor from a smaller chamber. -/
theorem backward {t δ u : Hy ℝ} {a b : ℝ}
    (ht : t ⇝ a) (d : δ ⇝ 0) (p : Ev (0 < δ)) (hu : u ⇝ b) :
    δ * impulse t 1 (u*δ) δ ⇝ 0 := by
  have ll : δ * Real.log δ ⇝ 0 :=
    Arr.dest (d.map_nhds Real.continuous_mul_log.continuousAt) (zero_mul _)
  have s := ht.sub (hu.mul d)
  have g := (Arr.con 1).add d
  have k : (0:ℝ) < 1+0 := by rarith
  have cont := (((hu.neg.F (.con 1) zero_lt_one).sub (s.F g k)).add (s.dR g k))
  refine ((d.mul cont).sub ll).byEq ?_ (by rw [zero_mul, sub_zero])
  filter_upwards [p] with _ pos
  have e := scale_F (-u) (v := 1) zero_lt_one pos
  rw [one_mul, neg_mul] at e
  rw [impulse, e, one_mul]; rarith

theorem scale_dR (u v : ℝ) {c : ℝ} (p : c ≠ 0) :
    c * Pair.dR (u*c) (v*c) = Pair.dR u v := by
  unfold Pair.dR
  rw [mul_pow, mul_pow, ← add_mul, mul_pow, ← mul_div_assoc]
  convert mul_div_mul_right (-v * (3 * u^2 + v^2)) ((u^2 + v^2)^2) (pow_ne_zero 2 (pow_ne_zero 2 p))
    using 2
  rarith

theorem scale (t u : ℝ) {r v c : ℝ} (hr : 0 < r) (hv : 0 < v) (p : 0 < c) :
    impulse (t*c) (r*c) (u*c) (v*c) = impulse t r u v := by
  unfold impulse
  rw [← neg_mul, ← sub_mul, ← add_mul, scale_F _ hv p, scale_F _ (add_pos hr hv) p,
    mul_assoc r, scale_dR _ _ p.ne']
  rarith

theorem normalize (t u : ℝ) {r v c : ℝ} (hr : 0 < r) (hv : 0 < v) (p : 0 < c) :
    impulse t r u v = impulse (t/c) (r/c) (u/c) (v/c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    scale t u hr hv (inv_pos.mpr p)]

theorem self_pos : 0 < impulse (-1) 1 (-1) 1 := by
  unfold impulse Pair.F Pair.dR
  rw [neg_neg, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, Real.log_pow, one_pow,
    show (1:ℝ)+1 = 2 by rarith]
  push_cast
  have v : -(2:ℝ) * (3*0 + 2^2) / (2^2)^2 = -1/2 := by norm_num
  rw [v]
  rarith [Real.log_pos (by rarith : (1:ℝ) < 2)]

def share (p : Pattern n) (i j : Fin n) :=
  p.m j / p.m i * impulse (p.T i) (p.R i) (p.T j) (p.R j)

theorem total (p : Pattern n) (i : Fin n) :
    p.lock i / p.m i = ∑ j, share p i j := by
  unfold Pattern.lock Pattern.level Pattern.dilation
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold share impulse
  rw [← div_eq_mul_inv, div_mul_eq_mul_div]
  congr 1; rarith

end Pulse

namespace Geometry

open Pulse

variable {r : Recipe n} {D : Hy ℝ} {p : Hy (Pattern n)}
    (g : Geometry r D p)
include g

theorem forward {i j} (h : i < j) (hj : Outer j) :
    share p i j ⇝ 0 := by
  obtain ⟨_,t⟩ := g.normalized i
  have k := Pulse.forward t (g.tiny h hj)
    (filter_all _ => div_pos ¡(g.rp i) ¡(g.rp j)) (g.distant hj)
  refine (((g.weight j).div (g.weight i) (r.pos i).ne').mul k).byEq ?_ (mul_zero _)
  filter_upwards [g.rp i, g.rp j] with _ pi pj
  rw [share, normalize _ _ pi pj pj, div_self pj.ne', div_mul_div_cancel₀ pi.ne']
  rw [div_div_div_comm (p.m j), div_mul_div_comm, div_mul_div_cancel₀ pi.ne',
    div_self pj.ne', div_one]

theorem backward {i j} (h : j < i) (hi : Outer i) :
    share p i j ⇝ 0 := by
  obtain ⟨_,t⟩ := g.normalized j
  have k := Pulse.backward (g.distant hi) (g.tiny h hi)
    (filter_all _ => div_pos ¡(g.rp j) ¡(g.rp i)) t
  refine (((g.weight j).div (g.weight i) (r.pos i).ne').mul k).byEq ?_ (mul_zero _)
  filter_upwards [g.rp i, g.rp j] with _ pi pj
  rw [share, normalize _ _ pi pj pi, div_self pi.ne', div_mul_div_cancel₀ pj.ne',
    div_div_div_comm (p.m j), ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero pj.ne' pi.ne')]

theorem lock_tail {i} (hi : Outer i) :
    p.lock i / p.m i ⇝ impulse (-1) 1 (-1) 1 := by
  have s (j : Fin n) : share p i j ⇝ if j = i then impulse (-1) 1 (-1) 1 else 0 := by
    split
    · subst j
      have t := g.distant hi
      refine (t.pulse (.con 1) t (.con 1) zero_lt_one zero_lt_one).src ?_
      filter_upwards [g.rp i,g.mn i] with _ pi m
      rw [share,normalize _ _ pi pi pi, div_self pi.ne', div_self m, one_mul]
    · rename_i h
      rcases lt_or_gt_of_ne h with l|l
      · exact g.backward l hi
      · exact g.forward l (by unfold Outer at *; omega)
  exact (Arr.sum (f := share p i) s).byEq (filter_all _ => total p i) (by simp)

omit g in
theorem triplet (r : Recipe n) (f : Hy (Fin n → ℝ))
    {x y : ℝ} (z : Fin n → ℝ)
    (hs : f r.s ⇝ x) (ho : f r.o ⇝ y)
    (ht : ∀ j, Outer j → f j ⇝ z j) :
    ∑ j, f j ⇝ x + (y + ∑ j ∈ tail n, z j) := by
  have u : ∑ j ∈ tail n, f j ⇝ ∑ j ∈ tail n, z j :=
    tendsto_finsetSum _ fun j h => (ht j (mem_tail.mp h)).tendsto
  exact (hs.add (ho.add u)).src (filter_all _ => decomp r.os r.ss f)

theorem lock_core {i} (h : i ≤ r.s)
    {t b c : ℝ} (ht : p.T i ⇝ t) (hb : p.R i ⇝ b) (hc : p.m i ⇝ c)
    (pb : 0 < b) (pc : 0 < c) :
    p.lock i / p.m i ⇝
      (impulse t b (-r.a) 1 + r.m * impulse t b (3-r.a) 2) / c := by
  have u := (g.ms.div hc pc.ne').mul (ht.pulse hb g.Ts g.Rs pb zero_lt_one)
  have v := (g.mo.div hc pc.ne').mul (ht.pulse hb g.To g.Ro pb (by rarith))
  refine (triplet r (share p i) (fun _ => 0) u v
    (fun _ hj => g.forward (h.trans_lt (r.outer_lt hj)) hj)).byEq
      (filter_all _ => total p i) ?_
  rw [sum_const_zero, add_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_mul]

theorem small :
    p.lock r.s / p.m r.s ⇝ smallLock r.m r.a :=
  (g.lock_core le_rfl g.Ts g.Rs g.ms zero_lt_one zero_lt_one).dest (div_one _)

theorem big :
    p.lock r.o / p.m r.o ⇝ bigLock r.m r.a / r.m :=
  g.lock_core r.lt.le g.To g.Ro g.mo (by rarith) r.mpos

theorem locked (i) : ∃ c, p.lock i / p.m i ⇝ c ∧ 0 < c := by
  rcases r.split i with h|h|h
  · subst i; exact ⟨_, g.big, div_pos r.big.1 r.mpos⟩
  · subst i; exact ⟨_, g.small, r.small.1⟩
  · exact ⟨_, g.lock_tail h, self_pos⟩

omit g in
theorem scale_rate (T m : ℝ) {R : ℝ} (nz : R ≠ 0) :
    m * Pair.f (-T) R = (m / R) * Pair.f (-(T/R)) 1 := by
  conv_rhs => arg 2; arg 2; rw [← div_self nz]
  unfold Pair.f
  rw [← neg_div, div_pow, div_pow, ← sub_div, ← add_div,
    div_pow, div_mul_div_comm (-T), div_div_div_comm, div_mul_div_comm]
  -- cancel ratio
  have e : R * R^2 / (R^2)^2 = R⁻¹ := by field_simp
  rw [e, mul_inv_cancel₀ nz, div_one]

theorem equator : p.equator ⇝ pairRate r.m r.a := by
  have s := g.ms.mul (g.Ts.neg.f g.Rs zero_lt_one)
  have o := g.mo.mul (g.To.neg.f g.Ro (by rarith))
  refine (triplet r (fun j => p.m j * Pair.f (-p.T j) (p.R j)) (fun _ => 0) s o
    (fun j hj => ?_)).dest ?_
  · exact ((g.weight j).mul ((g.distant hj).neg.f (.con 1) zero_lt_one)).byEq
      (filter_all _ => scale_rate _ _ ¡(g.rn j)) (by simp [Pair.f])
  · rw [sum_const_zero, add_zero, neg_neg, neg_sub, one_mul]; rfl

def bonus (w t : ℝ) := w * (2*t / (t^2+1)^2)

omit g in
theorem adjust (T m : ℝ) {R : ℝ} (nz : R ≠ 0) :
    m * (-T / (T^2 + R^2)) - m * Pair.f (-T) R =
      bonus (m/R) (-(T/R)) := by
  rw [scale_rate T _ nz]
  let a := -(T/R)
  have e : a^2 + 1 = (T^2 + R^2)/R^2 := by
    rw [add_div, div_self (pow_ne_zero 2 nz)]; unfold a; rw [neg_sq, div_pow]
  have k : m * (-T / (T^2 + R^2)) = (m/R) * (a/(a^2+1)) := by
    rw [e]; unfold a
    rw [← neg_div, div_div_div_comm, div_mul_div_comm, ← mul_div_assoc R,
      ← sq, div_self (pow_ne_zero 2 nz), div_one]
  rw [k, bonus, ← mul_sub]
  congr 1
  change a/(a^2+1) - Pair.f a 1 = _
  have h : a^2+1 ≠ 0 := by positivity
  rw [Pair.f, one_pow, sq (a^2+1), ← mul_div_mul_right a _ h, ← sub_div]
  congr 1
  change _ = 2*a
  rarith

theorem bonus_j (j) {t : ℝ} (ht : p.T j / p.R j ⇝ t) :
    p.m j * (-p.T j / (p.T j^2 + p.R j^2)) - p.m j * Pair.f (-p.T j) (p.R j) ⇝
      bonus (r.ω j) (-t) :=
  ((g.weight j).mul (((Arr.con 2).mul ht.neg).div
    (((ht.neg.pow 2).add (.con 1)).pow 2) (by positivity))).src
      (filter_all _ => adjust _ _ ¡(g.rn j))

omit g in
theorem debit {w : ℝ} (h : 0 < w) (t : ℝ) : -w ≤ bonus w t := by
  rw [bonus, ← mul_neg_one w]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) h.le
  rarith [sq_nonneg (t+1), sq_nonneg t, sq_nonneg (t^2)]

theorem pole : Ev (p.equator < p.pole) := by
  obtain ⟨a,s⟩ := g.normalized r.s
  obtain ⟨b,o⟩ := g.normalized r.o
  have h : p.pole - p.equator ⇝
      bonus (r.ω r.s) (-a) + (bonus (r.ω r.o) (-b) +
        ∑ j ∈ tail n, r.ω j * (1/2)) := by
    unfold Pattern.pole Pattern.equator
    simp only [← sum_sub_distrib]
    refine triplet r _ _ (g.bonus_j _ s) (g.bonus_j _ o) (fun j hj => ?_)
    exact (g.bonus_j j (g.distant hj)).dest (by rw [bonus]; congr 1; norm_num)
  refine (h.ev_pos ?_).mono (fun k => sub_pos.mp k)
  rw [← sum_mul]
  rarith [r.ωs, r.ωo, debit (r.pos r.s) (-a), debit (r.pos r.o) (-b),
    r.heavy, r.mass.2]

theorem shape : Ev p.Shape := by
  refine g.to_shape (every fun i => ?_) ((Arr.con _).ev_lt g.equator r.accel) g.pole
  obtain ⟨_,c,h⟩ := g.locked i
  exact positive c h (g.mp i)

end Geometry

open Wave.WStable Wave.WStable.HorizontalTest

theorem Arr.shift {x : Hy ℝ} {a : ℝ} (h : x ⇝ a) : x-a ≺ 1 :=
  ((h.sub (.con a)).dest (sub_self _)).tiny

theorem Recipe.after (r : Recipe n) {i} (hs : i ≠ r.s) (ho : i ≠ r.o) : Outer i :=
  ((r.split i).resolve_left ho).resolve_left hs

theorem Geometry.stack {r : Recipe n} {D : Hy ℝ} {p : Hy (Pattern n)}
    (g : Geometry r D p) :
    StackLike p D r.s r.o r.m where
  grow := g.d
  shape := g.shape
  ne := r.lt.ne'
  mass := by
    norm_num
    constructor
    · rarith [r.mass.1]
    · rarith [r.mass.2]
  r1 := g.Rs.shift
  r2 := g.Ro.shift
  gap := ((g.To.sub g.Ts).dest (by rarith)).shift
  m1 := g.ms.shift
  m2 := g.mo.shift
  lock1 := by
    have e : (0.22 : ℝ) = 22/100 := by norm_num
    rw [e]
    exact filter_all _ => (¡(g.small.ev_lt (Arr.con _) r.small.2)).le
  lock2 := by
    have e : (0.41 : ℝ) = 41/100 := by norm_num
    rw [e]
    exact filter_all _ => (¡(g.big.ev_lt (Arr.con _) ((div_lt_iff₀ r.mpos).mpr r.big.2))).le
  locks k := by
    obtain ⟨_,c,_⟩ := g.locked k
    exact cap c (g.mn k)
  scale := g.mass
  upper := g.superior
  outer _ hs ho := g.more (r.after hs ho)
  separate k l hs ho neq := by
    have hk := r.after hs ho
    rcases lt_or_gt_of_ne neq with h|h
    · exact .inl (g.apart h (by unfold Outer at *; omega))
    · exact .inr (g.apart h hk)
  error := g.error

def Settle [Horizontal] [AlgebraBase] (g : ℝ) (p : Plan n) : Prop :=
  p.g = g ∧ p.Good ∧ p.Widths ∧ Horizontal.ok p.toPattern

theorem settled_limit [Horizontal] [StackHoriz] [AlgebraBase] [Refined]
    (r : Recipe n) {g : ℝ} (hg : 0 < g) (hs : g ≠ 1) {D : Hy ℝ} (d : High D) :
    ∃ p : Hy (Plan n), Ev (Settle g p) ∧ Geometry r D p.toPattern := by
  obtain ⟨x,y,P,f,v⟩ := force_stack d r.os r.ss r.pos (1-r.a)
  let q : Hy (Pattern n) := raw r.ω D (1-r.a) x
  have k : Ev (∃ p : Plan n, p.g = g ∧ p.Force ∧
      (∀ i, |p.T i - q.T i| ≤ D⁻¹ ^ 2 ∧ |p.R i - q.R i| ≤ D⁻¹ ^ 2 ∧
        |p.m i - q.m i| ≤ D⁻¹ ^ 2) ∧
      (p.Shape → p.Good ∧ p.Widths ∧ StaticClear p.toPattern)) := by
    filter_upwards [f,v,every d.scale_pos,d.pos] with _ hf hv hr h
    exact Refined.refine g hg hs q r.odd hr (fun i => mul_pos (r.pos i) (hr i))
      hf r.o r.s r.lt.ne hv _ (pow_pos (inv_pos.mpr h) _) StaticClear StackHoriz.shifts
  obtain ⟨p,hp⟩ := ev_exists.mp k
  have G : Geometry r D p.toPattern :=
    robust P (filter_all _ => (¡hp).2.1) (filter_all _ => (¡hp).2.2.1)
  refine ⟨p, ?_, G⟩
  filter_upwards [hp,G.shape,StackHoriz.stack_ok _ _ _ _ _ G.stack] with _ a sh ok
  obtain ⟨good,width,static⟩ := a.2.2.2 sh
  exact ⟨a.1,good,width,ok static⟩

/-! ## Preparing diagonal limits

Use a single small parameter h for selecting the number and
density of distant chambers, and also the tolerance for deviations
from ideal geometry. -/

def weight (p : Pattern n) (i : Fin n) := p.m i / p.R i

def load (p : Pattern n) := ∑ i ∈ tail n, weight p i

structure Batch (c : Inner) (h : ℝ) (p : Pattern n) (o s : Fin n) : Prop where
  os : o.val = 0
  ss : s.val = 1
  small :
    |p.T s - (-c.a)| < h ∧ |p.R s - 1| < h ∧ |p.m s - 1| < h
  big :
    |p.T o - (3-c.a)| < h ∧ |p.R o - 2| < h ∧ |p.m o - c.m| < h
  far (i) : Outer i →
    |p.T i / p.R i - (-1)| < h^16 ∧ 1 / p.R i < h^16 ∧ weight p i < h
  gaps (i j) : i < j → Outer j → p.R i / p.R j < h^16
  crowd : 1 < h^3 * load p ∧ h^3 * load p < 2

theorem Arr.small {x : Hy ℝ} {a h : ℝ} (f : x ⇝ a) (p : 0 < h) :
    Ev (|x-a| < h) :=
  (f.sub (.con _)).abs.ev_lt (Arr.con h) (by rw [sub_self,abs_zero]; exact p)

theorem Geometry.batch {r : Recipe n} {D : Hy ℝ} {p : Hy (Pattern n)}
    (g : Geometry r D p) {h : ℝ} (pos : 0 < h)
    (low : ∀ i, Outer i → r.ω i < h)
    (high : h^3 * ∑ i ∈ tail n, r.ω i ∈ Set.Ioo 1 2) :
    Ev (Batch r.toInner h p r.o r.s) := by
  have q := pow_pos pos 16
  have far : Ev (∀ i, Outer i →
      |p.T i / p.R i - (-1)| < h^16 ∧ 1 / p.R i < h^16 ∧ Catalogue.weight p i < h) := by
    refine every fun i => ?_
    by_cases hi : Outer i
    · exact filter_all _ => fun _ => ⟨¡((g.distant hi).small q),
        ¡((g.inverse hi).ev_lt (Arr.con _) q),
        ¡((g.weight i).ev_lt (Arr.con h) (low i hi))⟩
    · exact filter_all _ => fun a => (hi a).elim
  have gaps : Ev (∀ i j, i < j → Outer j → p.R i / p.R j < h^16) := by
    refine every fun i => every fun j => ?_
    by_cases hj : i < j ∧ Outer j
    · exact filter_all _ => fun _ _ => ¡((g.tiny hj.1 hj.2).ev_lt (Arr.con _) q)
    · exact filter_all _ => fun a b => (hj ⟨a,b⟩).elim
  have v : load p ⇝ ∑ i ∈ tail n, r.ω i :=
    tendsto_finsetSum _ fun i _ => (g.weight i).tendsto
  exact filter_all _ => ⟨r.os,r.ss,
    ⟨¡(g.Ts.small pos), ¡(g.Rs.small pos), ¡(g.ms.small pos)⟩,
    ⟨¡(g.To.small pos), ¡(g.Ro.small pos), ¡(g.mo.small pos)⟩,
    ¡far, ¡gaps,
    ¡(((Arr.con (h^3)).mul v).open isOpen_Ioo high)⟩

namespace Recipe

theorem large (X : ℝ) :
    ∃ n : ℕ, Odd n ∧ 7 ≤ n ∧ X < (tail n).card := by
  obtain ⟨k,hk⟩ := exists_nat_gt X
  let n := 2*(k+3)+1
  refine ⟨n, ⟨k+3,rfl⟩, by unfold n; omega, hk.trans ?_⟩
  have f := decomp (n := n) (o := ⟨0,by unfold n; omega⟩) (s := ⟨1,by unfold n; omega⟩)
    rfl rfl (fun _ => (1:ℕ))
  simp at f
  exact Nat.cast_lt.mpr (by unfold n at *; omega)

theorem dense (n : ℕ) {a b : ℝ} (h : a < b) :
    ∃ z : Fin n → ℝ, Function.Injective z ∧ ∀ i, a < z i ∧ z i < b := by
  have := (Set.Ioo_infinite h).to_subtype
  let f := Infinite.natEmbedding (Set.Ioo a b)
  exact ⟨fun i => f i.val, fun _ _ e => Fin.ext (f.injective (Subtype.ext e)),
    fun i => (f i.val).property⟩

theorem set_one (o : Fin n) (c : ℝ) (f : Fin n → ℝ)
    (h : Function.Injective f) (a : ∀ i, f i < c) :
    Function.Injective (fun i => if i = o then c else f i) := by
  intro i j e
  dsimp only at e
  split at e <;> split at e
  · subst i; subst j; rfl
  · exact ((a j).ne' e).elim
  · exact ((a i).ne e).elim
  · exact h e

theorem choose (c : Inner) {h : ℝ} (p : 0 < h) (small : h ≤ 1/4) :
    ∃ (n : ℕ) (r : Recipe n), r.toInner = c ∧
      (∀ i, Outer i → r.ω i < h) ∧ h^3 * ∑ i ∈ tail n, r.ω i ∈ Set.Ioo 1 2 := by
  obtain ⟨n,odd,many,k⟩ := large (2 / (h * h^3))
  let o : Fin n := ⟨0,by omega⟩
  let s : Fin n := ⟨1,by omega⟩
  have N : 0 < ((tail n).card : ℝ) := lt_trans (by positivity) k
  have ne := card_pos.mp (Nat.cast_pos.mp N)
  let D : ℝ := h^3 * (tail n).card
  have d : 0 < D := mul_pos (pow_pos p _) N
  have gap : 2/D < h := (div_lt_iff₀ d).mpr (by
    unfold D
    rarith [(div_lt_iff₀ (by positivity)).mp k])
  have sep : 1 < c.m / 2 := by rarith [c.mass.1]
  obtain ⟨z,zin,zr⟩ := dense n (show 1/D < 2/D from (div_lt_div_iff_of_pos_right d).mpr (by rarith))
  have zp (i) := lt_trans (one_div_pos.mpr d) (zr i).1
  have zl (i) := ((zr i).2.trans gap).trans (show h < 1 by rarith [small])
  let ω i := if i = o then c.m / 2 else if i = s then 1 else z i
  have inj : Function.Injective ω := by
    refine set_one o _ _ (set_one s 1 z zin zl) ?_
    intro i; split
    · exact sep
    · exact (zl i).trans sep
  have os : o.val = 0 := rfl
  have ss : s.val = 1 := rfl
  have so : s ≠ o := by omega
  have wt (i) (hi : Outer i) : ω i = z i := by
    unfold Outer at hi
    unfold ω; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have sum (a : ℝ) : h^3 * ∑ _i ∈ tail n, a / D = a := by
    rw [sum_const,nsmul_eq_mul, ← mul_assoc]
    exact mul_div_cancel₀ a d.ne'
  have lo : 1 < h^3 * ∑ i ∈ tail n, ω i := by
    rw [← sum 1]
    refine mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty ne (fun i hi => ?_)) (pow_pos p _)
    rw [wt i (mem_tail.mp hi)]
    exact (zr i).1
  have hi : h^3 * ∑ i ∈ tail n, ω i < 2 := by
    rw [← sum 2]
    refine mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty ne (fun i hi => ?_)) (pow_pos p _)
    rw [wt i (mem_tail.mp hi)]
    exact (zr i).2
  have heavy : 20 ≤ ∑ i ∈ tail n, ω i := by
    apply (mul_le_mul_iff_right₀ (pow_pos p 3)).mp
    exact le_trans (by rarith [pow_le_pow_left₀ p.le small 3]) lo.le
  have pos (i) : 0 < ω i := by
    unfold ω; split
    · exact zero_lt_one.trans sep
    split
    · exact zero_lt_one
    · exact zp i
  have ws : ω s = 1 := by unfold ω; rw [ite_eq_right so, ite_eq_left rfl]
  refine ⟨n, ⟨c,o,s,os,ss,many,odd,ω,ite_eq_left rfl,ws,pos,inj,heavy⟩, rfl, ?_, lo, hi⟩
  intro i h
  change ω i < _
  rw [wt i h]
  exact (zr i).2.trans gap

end Recipe

theorem batch_exists [Horizontal] [StackHoriz] [AlgebraBase] [Refined]
    (c : Inner) {g h : ℝ} (hg : 0 < g) (hs : g ≠ 1) (hp : 0 < h) (small : h ≤ 1/4) :
    ∃ (n : ℕ) (p : Plan n) (o s : Fin n), Settle g p ∧ Batch c h p.toPattern o s := by
  obtain ⟨n,r,rfl,lo,hi⟩ := Recipe.choose c hp small
  obtain ⟨D,d⟩ := exists_near (atTop : Filter ℝ)
  obtain ⟨p,hp',G⟩ := settled_limit r hg hs d
  exact ev_const.mp (filter_all _ => ⟨_,p,_,_, ¡hp', ¡(G.batch hp lo hi)⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue
