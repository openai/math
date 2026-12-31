module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic

/-!
# Localized spherical kernel

We use even Legendre polynomials with an oscillatory symbol coming
from Funk inversion. Here is a kernel localization argument for ADS,
`isynth`. The estimates are preparatory for using this kernel in the zoom
calculus.

Consider the polynomial

  K(t) = ∑ (2l + 1) P_l(t) f(l/n) / P_l(0),

with odd terms omitted, and f smooth supported at positive argument away
from zero. Rather than analyze a kernel at distance 1/n from the pole then
Funk-transform, we'll work directly at distance 1/n from the equator.

Here's how to see that K lives near the equator: multiply by n t twice and
apply the Legendre recurrence to rewrite the result as a kernel of the same
type. Its symbol involves finite differences of f and is still uniformly
smooth. Iterating, we get rapid decay in n t.

For the size estimate, note that |P_l(t)| ≲ |P_l(0)| on [-1/2, 1/2] for
even l (ODE energy), so K costs n² there. Elsewhere we can afford polynomial
losses. We keep track of one derivative too. Everything here is over ℝ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

noncomputable section
open scoped ContDiff
open Filter

section
namespace Kernel
open scoped Tropic Ultra.Auction

/-! ### Differencing the symbol

Symbols are functions (parameter n) of a continuous variable x (degree / n) with
uniformly bounded derivatives locally on x > 0, as n → ∞. Thus we need not explicitly
expand iterated finite differences.
-/

private abbrev Family := ℝ → ℝ → ℝ

private def Bounded (f : Family) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℝ, ∃ C, ∀ᶠ n : ℝ in atTop, ∀ x ∈ Set.Icc a b, |f n x| ≤ C

private def Diff (f g : Family) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℝ, ∀ᶠ n : ℝ in atTop, ∀ x ∈ Set.Icc a b, HasDerivAt (f n) (g n x) x

private def Smooth : ℕ → Family → Prop
  | 0, f => Bounded f
  | k+1, f => Bounded f ∧ ∃ g, Diff f g ∧ Smooth k g

variable {k : ℕ} {f g : Family}

private theorem Smooth.bound (h : Smooth k f) : Bounded f :=
  match k with
  | 0 => h
  | _+1 => h.1

private theorem Smooth.lower (h : Smooth (k+1) f) : Smooth k f := by
  induction k generalizing f with
  | zero => exact h.bound
  | succ k ih =>
      obtain ⟨h, g, d, s⟩ := h
      exact ⟨h, g, d, ih s⟩

private theorem Smooth.add (hf : Smooth k f) (hg : Smooth k g) :
    Smooth k (fun n x => f n x + g n x) := by
  induction k generalizing f g with
  | zero =>
      intro a ha b
      obtain ⟨C, h⟩ := hf.bound a ha b
      obtain ⟨D, j⟩ := hg.bound a ha b
      refine ⟨C+D, ?_⟩
      filter_upwards [h, j] with n h j x hx
      exact (abs_add_le ..).trans (add_le_add (h x hx) (j x hx))
  | succ k ih =>
      have t := (ih hf.lower hg.lower).bound
      obtain ⟨-, f', d, s⟩ := hf
      obtain ⟨-, g', e, r⟩ := hg
      refine ⟨t, _, fun a ha b => ?_, ih s r⟩
      filter_upwards [d a ha b, e a ha b] with n d e x hx
      exact (d x hx).add (e x hx)

private theorem Smooth.mul (hf : Smooth k f) (hg : Smooth k g) :
    Smooth k (fun n x => f n x * g n x) := by
  induction k generalizing f g with
  | zero =>
      intro a ha b
      obtain ⟨C, h⟩ := hf.bound a ha b
      obtain ⟨D, j⟩ := hg.bound a ha b
      refine ⟨C*D, ?_⟩
      filter_upwards [h, j] with n h j x hx
      exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg (h x hx) (j x hx)
        (abs_nonneg _) ((abs_nonneg _).trans (j x hx)))
  | succ k ih =>
      have fl := hf.lower
      have gl := hg.lower
      obtain ⟨-, f', d, s⟩ := hf
      obtain ⟨-, g', e, r⟩ := hg
      refine ⟨(ih fl gl).bound, _, fun a ha b => ?_, (ih s gl).add (ih fl r)⟩
      filter_upwards [d a ha b, e a ha b] with n d e x hx
      exact (d x hx).mul (e x hx)

private theorem smooth_fixed {p : ℝ → ℝ} (h : ContDiffOn ℝ ∞ p (Set.Ioi 0)) :
    Smooth k (fun _ => p) := by
  induction k generalizing p with
  | zero =>
      intro a ha b
      obtain ⟨C, j⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (h.continuousOn.mono (show Set.Icc a b ⊆ Set.Ioi 0 from fun _ hx => ha.trans_le hx.1))
      exact ⟨C, Eventually.of_forall (fun _ => j)⟩
  | succ k ih =>
      refine ⟨(ih h).bound, _, fun a ha b => Eventually.of_forall ?_,
        ih (h.deriv_of_isOpen isOpen_Ioi le_rfl)⟩
      intro n x hx
      exact ((h.contDiffAt (Ioi_mem_nhds (ha.trans_le hx.1))).differentiableAt
        (by simp)).hasDerivAt

private theorem slide {a b c d : ℝ} (s : ℝ) (h : c < a) (j : b < d) :
    ∀ᶠ n : ℝ in atTop, ∀ x ∈ Set.Icc a b, x + s/n ∈ Set.Icc c d := by
  have t : Tendsto (fun n => s/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [t.eventually (Icc_mem_nhds (sub_neg.mpr h) (sub_pos.mpr j))] with n e x hx
  exact ⟨sub_le_iff_le_add'.mp ((sub_le_sub_left hx.1 _).trans e.1),
    le_sub_iff_add_le'.mp (e.2.trans (sub_le_sub_left hx.2 _))⟩

private theorem Diff.slide (h : Diff f g) (s : ℝ) :
    Diff (fun n x => f n (x + s/n)) (fun n x => g n (x + s/n)) := by
  intro a ha b
  filter_upwards [h _ (half_pos ha) (b+1),
    Kernel.slide s (half_lt_self ha) (lt_add_one b)] with n e j x hx
  exact (e _ (j x hx)).comp_add_const ..

private theorem Smooth.slide (h : Smooth k f) (s : ℝ) :
    Smooth k (fun n x => f n (x + s/n)) := by
  induction k generalizing f with
  | zero =>
      intro a ha b
      obtain ⟨C, j⟩ := h.bound _ (half_pos ha) (b+1)
      refine ⟨C, ?_⟩
      filter_upwards [j, Kernel.slide s (half_lt_self ha) (lt_add_one b)] with n e j x hx
      exact e _ (j x hx)
  | succ k ih =>
      have t := ih h.lower
      obtain ⟨-, g, d, r⟩ := h
      exact ⟨t.bound, _, d.slide s, ih r⟩

private def gap (f : Family) (n x : ℝ) : ℝ :=
  n * (f n (x + 1/n) - f n (x + -1/n))

private theorem Smooth.gap (h : Smooth (k+1) f) : Smooth k (gap f) := by
  induction k generalizing f with
  | zero =>
      obtain ⟨-, g, d, r⟩ := h
      intro a ha b
      obtain ⟨C, t⟩ := r.bound _ (half_pos ha) (b+1)
      refine ⟨2*C, ?_⟩
      filter_upwards [d _ (half_pos ha) (b+1), t, eventually_gt_atTop 0,
        Kernel.slide (-1) (half_lt_self ha) (lt_add_one b),
        Kernel.slide 1 (half_lt_self ha) (lt_add_one b)] with n d t hn l u x hx
      have w := Set.Icc_subset_Icc (l _ hx).1 (u _ hx).2
      have e : x + -1/n < x + 1/n :=
        add_lt_add_right (div_lt_div_of_pos_right (by norm_num) hn) _
      obtain ⟨y, hy, p⟩ := exists_hasDerivAt_eq_slope (f n) (g n) e
        (fun z hz => (d z (w hz)).continuousAt.continuousWithinAt)
        (fun z hz => d z (w (Set.Ioo_subset_Icc_self hz)))
      have v : gap f n x = 2 * g n y := by
        rw [p, add_sub_add_left_eq_sub, ← sub_div, div_div_eq_mul_div]
        unfold Kernel.gap
        ring
      rw [v, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (t y (w (Set.Ioo_subset_Icc_self hy))) (by norm_num)
  | succ k ih =>
      have t := ih h.lower
      obtain ⟨-, g, d, r⟩ := h
      refine ⟨t.bound, _, fun a ha b => ?_, ih r⟩
      filter_upwards [d.slide 1 a ha b, d.slide (-1) a ha b] with n l u x hx
      exact ((l x hx).sub (u x hx)).const_mul _

private structure Symbol (f : Family) : Prop where
  smooth : ∀ k, Smooth k f
  support (a b : ℝ) : a < 1/2 → 2 < b →
    ∀ᶠ n : ℝ in atTop, ∀ x, f n x ≠ 0 → x ∈ Set.Icc a b

private theorem smooth_inv : Smooth k (fun _ x => x⁻¹) :=
  smooth_fixed (contDiffOn_id.inv (fun _ hx => (Set.mem_Ioi.mp hx).ne'))

private theorem smooth_id : Smooth k (fun _ x => x) := smooth_fixed contDiffOn_id

private theorem smooth_const (c : ℝ) : Smooth k (fun _ _ => c) := smooth_fixed contDiffOn_const

/-- Change in symbol under multiplication of the kernel by n t.
Flag says the input is even (the intermediate odd kernel uses a shifted
Legendre denominator). -/
private def shift (p : Bool) (f : Family) : Family :=
  if p then fun n x =>
    0.5 * (x + 1/n) * (x + 0.5/n)⁻¹ * gap f n x +
      (x + 1/n)⁻¹ * f n (x + -1/n)
  else fun n x =>
    -0.5 * x * (x + 0.5/n)⁻¹ * gap f n x +
      -1 * (x + 0.5/n)⁻¹ * f n (x + 1/n)

private theorem Symbol.move (p : Bool) (h : Symbol f) : Symbol (shift p f) where
  smooth k := by
    have g := (h.smooth (k+1)).gap
    cases p
    · exact ((((smooth_const _).mul smooth_id).mul (smooth_inv.slide _)).mul g).add
        (((smooth_const _).mul (smooth_inv.slide _)).mul ((h.smooth k).slide _))
    · exact ((((smooth_const _).mul (smooth_id.slide _)).mul (smooth_inv.slide _)).mul g).add
        ((smooth_inv.slide _).mul ((h.smooth k).slide _))
  support a b ha hb := by
    obtain ⟨c, hc, lc⟩ := exists_between ha
    obtain ⟨d, ld, hd⟩ := exists_between hb
    filter_upwards [h.support _ _ lc ld, slide 1 hc hd, slide (-1) hc hd] with n e l r x
    contrapose!
    intro hx
    have v : f n (x + 1/n) = 0 := by
      by_contra z
      exact hx (by simpa [neg_div] using r _ (e _ z))
    have w : f n (x + -1/n) = 0 := by
      by_contra z
      exact hx (by simpa [neg_div] using l _ (e _ z))
    cases p <;> simp [shift, gap, v, w, -one_div]

@[expose] public section

/-- Smooth cutoff and corresponding bandpass. -/
def cut (x : ℝ) : ℝ := Real.smoothTransition (2-x)

def pass (x : ℝ) : ℝ := cut x - cut (2*x)

def shape (j : ℕ) (n x : ℝ) : ℝ :=
  pass x * (-1 * x⁻¹ * (x + 1/n)⁻¹)^j

theorem cut_low {x : ℝ} (h : x ≤ 1) : cut x = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_comm.mpr (h.trans (by norm_num)))

theorem cut_high {x : ℝ} (h : 2 ≤ x) : cut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem pass_support {x : ℝ} (h : pass x ≠ 0) : x ∈ Set.Ioo (1/2) 2 :=
  ⟨lt_of_not_ge (fun e => h (sub_eq_zero.mpr
    ((cut_low (e.trans (by norm_num))).trans
      (cut_low ((le_div_iff₀' (by norm_num)).mp e)).symm))),
   lt_of_not_ge (fun e => h (sub_eq_zero.mpr
    ((cut_high e).trans (cut_high (by aprice [e])).symm)))⟩

theorem shape_support {j : ℕ} {n x : ℝ} (h : shape j n x ≠ 0) : x ∈ Set.Ioo (1/2) 2 :=
  pass_support (left_ne_zero_of_mul h)

end

private theorem Smooth.pow (h : Smooth k f) (j : ℕ) :
    Smooth k (fun n x => f n x ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact smooth_const _
  | succ j ih => simp only [pow_succ]; exact ih.mul h

private theorem symbol_shape (j : ℕ) : Symbol (shape j) where
  smooth _ :=
    have h : ContDiff ℝ ∞ cut :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    have r : ContDiff ℝ ∞ pass := h.sub (h.comp (contDiff_const.mul contDiff_id))
    (smooth_fixed r.contDiffOn).mul ((((smooth_const _).mul smooth_inv).mul
      (smooth_inv.slide 1)).pow _)
  support _ _ ha hb := Eventually.of_forall fun _ _ h =>
    ⟨(ha.trans (shape_support h).1).le, ((shape_support h).2.trans hb).le⟩

/-! ### Kernel localization

Multiplication of the kernel by n t leads to differencing the symbol.
First the algebra; note vanishing on the other parity is handled by division
by zero.
-/

open S2

variable {n t : ℝ}

private def basis (p : Bool) (l : ℕ) : ℝ :=
  if p then (legendre l 0)⁻¹ else (legendre (l+1) 0)⁻¹

private def factor (p : Bool) (f : Family) (n : ℝ) (l : ℕ) : ℝ :=
  f n (l/n) * basis p l

private theorem recurrence [Peter] (l : ℕ) (t : ℝ) :
    (2*l+1)*t*legendre l t = (l+1)*legendre (l+1) t + l*legendre (l-1) t := by
  rw [Peter.legendre_rec, sub_add_cancel]

private theorem ode [Peter] (l : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (1-s^2)*deriv (legendre l) s) (-((l:ℝ)*(l+1))*legendre l t) t := by
  have h : DifferentiableAt ℝ (deriv (legendre l)) t := by
    rw [show deriv (legendre l) = _ from funext fun _ => Polynomial.deriv (legendrePoly l)]
    exact Polynomial.differentiable _ _
  have e := (((hasDerivAt_id' t).pow 2).const_sub 1).mul h.hasDerivAt
  convert! e using 1
  simp
  linear_combination -Peter.legendre_ode l t

private theorem crude [Peter] (l : ℕ) {t : ℝ} (h : |t| ≤ 1) :
    |legendre l t| ≤ 1 ∧ |deriv (legendre l) t| ≤ ((l:ℝ)+1)^2 :=
  ⟨Peter.legendre_bound _ _ h, Peter.legendre_deriv_bound l 1 t h⟩

private theorem zero [Peter] (l : ℕ) (h : legendre l 0 ≠ 0) :
    deriv (legendre l) 0 = 0 ∧ ((l:ℝ)+1)⁻¹ ≤ |legendre l 0| := by
  have sign : (-1:ℝ)^l = 1 := by
    apply mul_right_cancel₀ h
    rw [← Peter.legendre_neg, neg_zero, one_mul]
  constructor
  · have e : deriv (legendre l) 0 = -deriv (legendre l) 0 := by
      simpa only [Peter.legendre_neg, sign, one_mul, neg_zero] using deriv_comp_neg (legendre l) 0
    linear_combination e/2
  · obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (by norm_num)).mp sign
    rw [hk, ← two_mul]
    simpa [one_div] using Peter.legendre_lower k

private theorem ratio [Peter] (l : ℕ) :
    (legendre l 0)⁻¹ = -(l+1:ℝ) / (l+2) * (legendre (l+2) 0)⁻¹ := by
  have r := recurrence (l+1) 0
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at r
  have e : legendre (l+2) 0 = -(l+1:ℝ) / (l+2) * legendre l 0 := by
    field_simp
    linear_combination -r
  rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

private theorem factor_change [Peter] (f : Family) (hn : 0 < n) (p : Bool) (l : ℕ) :
    (2*l+1)*factor (!p) (shift p f) n l =
      n * (l * factor p f n (l-1) + (l+1) * factor p f n (l+1)) := by
  cases l with
  | zero =>
      cases p <;> simp [factor, shift, basis, gap]
      · rw [ratio 0]
        push_cast
        field_simp
        ring
      · field_simp
        ring
  | succ k =>
      have e : ((k:ℝ)+1)/n + -1/n = k/n := by ring
      have g : ((k:ℝ)+1)/n + 1/n = (k+1+1)/n := by ring
      cases p <;>
        simp only [factor, Bool.not_true, Bool.not_false, basis, shift, gap, ↓reduceIte,
          Bool.false_eq_true, Nat.cast_succ, Nat.add_sub_cancel, e, g]
      · rw [ratio (k+1)]
        push_cast
        field_simp
        ring
      · rw [ratio k]
        field_simp
        ring

private def series (p : Bool) (f : Family) (n t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (⌈3*n⌉₊ + 1), (2*l+1)*factor p f n l*legendre l t

private theorem Symbol.top (h : Symbol f) :
    ∀ᶠ n : ℝ in atTop, ∀ l : ℕ, 3*n ≤ l → ∀ p, factor p f n l = 0 := by
  filter_upwards [h.support 0 2.5 (by norm_num) (by norm_num),
    eventually_gt_atTop 0] with n e hn l hl p
  exact mul_eq_zero_of_left (by
    by_contra ne
    exact (not_lt_of_ge (e _ ne).2)
      (lt_of_lt_of_le (by norm_num) ((le_div_iff₀ hn).mpr hl))) _

private theorem change [Peter] (p : Bool) (h : Symbol f) :
    ∀ᶠ n : ℝ in atTop, series (!p) (shift p f) n = fun t => n*t*series p f n t := by
  filter_upwards [h.top, eventually_gt_atTop 0] with n e hn
  funext t
  unfold series
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  let flux (l : ℕ) := n*l*(factor p f n l*legendre (l-1) t -
    factor p f n (l-1)*legendre l t)
  calc
    _ = ∑ l ∈ Finset.range (⌈3*n⌉₊ + 1), (flux (l+1) - flux l) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      unfold flux
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, factor_change f hn p l]
      linear_combination -n*factor p f n l * recurrence l t
    _ = 0 := by
      rw [Finset.sum_range_sub]
      have b := Nat.le_ceil (3*n)
      simp [flux, e _ b, e (_+1) (b.trans (Nat.cast_le.mpr (Nat.le_succ _)))]

/-! Bounds using energy -/

private theorem along {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x)
    (x y : ℝ) : ∃ c ∈ Set.Ioo (0:ℝ) 1, g y - g x = g' (x+(y-x)*c)*(y-x) := by
  have d (s : ℝ) : HasDerivAt (fun j => g (x+(y-x)*j)) (g' (x+(y-x)*s)*(y-x)) s := by
    have e : HasDerivAt (fun j => x+(y-x)*j) (y-x) s := by
      simpa using ((hasDerivAt_id' s).const_mul (y-x)).const_add x
    exact (h _).comp s e
  obtain ⟨c, hc, r⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => d s)
  exact ⟨c, hc, by simpa using r.symm⟩

private theorem derivP (l : ℕ) (t : ℝ) :
    HasDerivAt (legendre l) (deriv (legendre l) t) t :=
  ((legendrePoly l).differentiable t).hasDerivAt

private theorem energy [Peter] (l : ℕ) {m : ℝ} (hm : (l:ℝ)*(l+1) = m)
    (he : legendre l 0 ≠ 0) :
    m*(1-t^2)*legendre l t ^ 2 + ((1-t^2)*deriv (legendre l) t)^2 ≤
    m*legendre l 0 ^ 2 := by
  let g (t : ℝ) := m*(1-t^2)*legendre l t ^ 2 + ((1-t^2)*deriv (legendre l) t)^2
  have d (x : ℝ) : HasDerivAt g (-(2*x*m*legendre l x ^ 2)) x := by
    have u := (((hasDerivAt_id' x).pow 2).const_sub 1).const_mul m
    have e := ode l x
    rw [hm] at e
    convert! (u.mul ((derivP l x).pow 2)).add (e.pow 2) using 1
    simp
    ring
  obtain ⟨c, hc, r⟩ := along d 0 t
  simp only [sub_zero, zero_add] at r
  have n : g t - g 0 ≤ 0 := by
    rw [r]
    have hm' : 0 ≤ m := hm ▸ mul_nonneg (Nat.cast_nonneg _) (by positivity)
    aprice [hm', hc.1]
  exact (sub_nonpos.mp n).trans_eq (by simp [g, (zero l he).1])

private theorem term [Peter] (l : ℕ) (hn : 1 ≤ n) (hl : (l:ℝ) ≤ 4*n)
    (ht : |t| ≤ 1) :
    |basis true l * legendre l t| ≤ 10^6 * (1 + |n*t|)^2 ∧
    |basis true l * deriv (legendre l) t| ≤ 10^6 * (1 + |n*t|)^2 * n := by
  have pn : 0 ≤ n := by aprice [hn]
  simp only [basis, ↓reduceIte]
  by_cases he : legendre l 0 = 0
  · rw [he, inv_zero, zero_mul, zero_mul, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have hl0 := Nat.cast_nonneg (α := ℝ) l
  rw [abs_mul, abs_inv, abs_mul (legendre l 0)⁻¹, abs_inv]
  by_cases poor : 1/2 ≤ |t| ∨ l = 0
  · have v : (l:ℝ)+1 ≤ 32 * (1 + |n*t|) := by
      rcases poor with ht | rfl
      · rw [abs_mul, abs_of_nonneg pn]
        tropic [ht, hn, hl, hl0]
      · rw [Nat.cast_zero, zero_add]
        tropic []
    constructor <;> tropic [v, hn, hl, hl0, crude l ht, (zero l he).2]
  have e := energy (t := t) l rfl he
  have z : 1/2 ≤ 1-t^2 ∧ 0 < (l:ℝ) := by aprice [poor]
  rw [mul_pow, ← sq_abs (legendre l t), ← sq_abs (legendre l 0),
    ← sq_abs (deriv (legendre l) t)] at e
  constructor <;> tropic [e, z, hn, hl, abs_pos.mpr he]

private theorem deriv_series (f : Family) (n t : ℝ) :
    HasDerivAt (series true f n)
      (∑ l ∈ Finset.range (⌈3*n⌉₊ + 1),
        (2*l+1)*factor true f n l*deriv (legendre l) t) t :=
  HasDerivAt.fun_sum fun l _ => (derivP l t).const_mul _

private def size (f : Family) (n t : ℝ) : ℝ :=
  |series true f n t| + |deriv (series true f n) t|/n

private theorem size_crude [Peter] {B : ℝ} (hn : 1 ≤ n) (h : ∀ x, |f n x| ≤ B) (ht : |t| ≤ 1) :
    size f n t ≤ 10^12 * B * n^2 * (1+|n*t|)^2 := by
  have b : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have np : 0 ≤ n := by tropic [hn]
  have ceil : (⌈3*n⌉₊ : ℝ) ≤ 4*n := by aprice [hn]
  unfold size
  rw [(deriv_series ..).deriv]
  refine (add_le_add (Finset.abs_sum_le_sum_abs ..)
    (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) np)).trans ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (10^9 * B * n * (1+|n*t|)^2) ?_).trans ?_
  · intro l hl
    have e := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).trans ceil
    unfold factor
    simp only [mul_assoc, abs_mul]
    have u := term l hn e ht
    rw [abs_mul, abs_mul (basis _ _)] at u
    rw [← abs_mul n, abs_of_nonneg (by positivity : 0 ≤ 2*(l:ℝ)+1)]
    tropic [u, e, h (l/n), hn, b, Nat.cast_nonneg (α := ℝ) l]
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    tropic [ceil, hn, b, Nat.cast_nonneg (α := ℝ) ⌈3*n⌉₊]

private theorem size_nonneg (hn : 1 ≤ n) : 0 ≤ size f n t := by
  unfold size; tropic [hn]

/-! Iterated kernel comparison, gaining powers of 1 + |n t|. -/

private theorem size_step {u : Family}
    (h : series true u n = fun t => (n*t)^2 * series true f n t) (hn : 1 ≤ n) :
    (1+|n*t|)^2 * size f n t ≤ 100 * (size f n t + size u n t) := by
  have s := (deriv_series f n t).differentiableAt.hasDerivAt
  have e : deriv (series true u n) t =
      2*(n*t)*n*series true f n t + (n*t)^2*deriv (series true f n) t := by
    rw [h]
    simpa using! ((((hasDerivAt_id' t).const_mul n).pow 2).mul s).deriv
  have q : |n*t|^2 * |series true f n t| = |series true u n t| := by
    rw [h, ← abs_pow, ← abs_mul]
  have g := abs_sub (deriv (series true u n) t) (2*(n*t)*n*series true f n t)
  rw [sub_eq_iff_eq_add'.mpr e, abs_mul, abs_pow, abs_mul (_ * _) (series true f n t),
      abs_mul (_ * _) n, abs_mul 2, abs_of_nonneg (zero_le_one.trans hn),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at g
  unfold size
  tropic [q, g, hn]

private theorem Symbol.bdd (h : Symbol f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℝ in atTop, ∀ x, |f n x| ≤ B := by
  obtain ⟨B, hb⟩ := (h.smooth 0).bound (1/4) (by norm_num) 3
  refine ⟨|B|, abs_nonneg _, ?_⟩
  filter_upwards [hb, h.support (1/4) 3 (by norm_num) (by norm_num)] with n b s x
  by_cases e : f n x = 0
  · rw [e, abs_zero]; exact abs_nonneg _
  exact (b x (s x e)).trans (le_abs_self _)

private theorem decay [Peter] (k : ℕ) (h : Symbol f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop, ∀ t, |t| ≤ 1 →
      ((1+|n*t|)^2)^k * size f n t ≤ C * n^2 * (1+|n*t|)^2 := by
  induction k generalizing f with
  | zero =>
      obtain ⟨B, b, r⟩ := h.bdd
      refine ⟨10^12 * B, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop 1, r] with n hn e t ht
      simpa using size_crude hn e ht
  | succ k ih =>
      obtain ⟨C, c, r⟩ := ih h
      obtain ⟨D, d, s⟩ := ih ((h.move true).move false)
      refine ⟨100*(C+D), by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop 1, r, s,
        change true h, change false (h.move true)] with n hn r s a b t ht
      simp only [Bool.not_true] at a
      simp only [Bool.not_false, a, ← mul_assoc, ← pow_two] at b
      rw [pow_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (size_step b hn) (by positivity)).trans ?_
      rw [mul_left_comm, mul_add ((_ ^ 2)^k)]
      refine (mul_le_mul_of_nonneg_left (add_le_add (r t ht) (s t ht))
        (by norm_num)).trans_eq ?_
      rw [← add_mul, ← add_mul, ← mul_assoc, ← mul_assoc]

private theorem shape_bound (j : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    |shape j n x| ≤ 2 * 16^j := by
  by_cases e : shape j n x = 0
  · rw [e, abs_zero]; positivity
  have hx := (shape_support e).1.le
  have px : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/2).trans hx
  rw [shape, abs_mul, abs_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity) (by norm_num)
  · have u (y) : |cut y| ≤ 1 := (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
      (Real.smoothTransition.le_one _)
    exact (abs_sub ..).trans ((add_le_add (u _) (u _)).trans_eq (by norm_num))
  · rw [neg_one_mul, neg_mul, abs_neg, abs_of_nonneg]
    · tropic [hn, hx]
    · have : 0 ≤ n := zero_le_one.trans hn
      positivity

private theorem uniform [Peter] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∀ t, |t| ≤ 1 →
      (1+|n*t|)^8 * size (shape j) n t ≤ C * n^2 := by
  obtain ⟨C, c, v⟩ := decay 5 (symbol_shape j)
  obtain ⟨M, r⟩ := eventually_atTop.mp v
  let D := 10^18 * 16^j * (1+|M|)^10
  refine ⟨max C D, le_max_of_le_left c, ?_⟩
  intro n hn t ht
  rcases le_total M n with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg n))
    apply le_of_mul_le_mul_left _ (show 0 < (1+|n*t|)^2 by positivity)
    rw [mul_comm _ (C*n^2), ← mul_assoc, ← pow_add]
    simpa only [← pow_mul] using r n h t ht
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg n))
    have u := size_crude hn (shape_bound j hn) ht
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hn)] at u ⊢
    unfold D
    tropic [u, size_nonneg (f := shape j) (t := t) hn, ht, hn, h.trans (le_abs_self _),
      show 0 < (16:ℝ)^j by positivity]

/-! ### Kernel estimate for zoom transfer -/

@[expose] public def packet (j : ℕ) (n : ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L+1), (2*l+1) * (shape j n (l/n) * (legendre l 0)⁻¹) * legendre l t

private theorem packet_eq (j : ℕ) {L : ℕ} (hn : 1 ≤ n) (hL : 3*n ≤ L) :
    packet j n L = series true (shape j) n := by
  funext t
  symm
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.ceil_le.mpr hL))) ?_
  intro l _ hl
  have u : 3*n ≤ l := (Nat.le_ceil (3*n)).trans (Nat.cast_le.mpr
    (Nat.le_of_not_gt (fun h => hl (Finset.mem_range.mpr (Nat.lt_succ_of_lt h)))))
  have : shape j n (l/n) = 0 := by
    by_contra ne
    have := (shape_support ne).2
    aprice [this, u, hn]
  simp [factor, this]

@[expose] public def Localized (j : ℕ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ n : ℝ, 1 ≤ n → ∀ L : ℕ, 3*n ≤ L →
    ∀ t, |t| ≤ 1 →
      (1+|n*t|)^8 * |packet j n L t| ≤ D * n^2 ∧
      ∀ y, |y| ≤ 1 → n * |y-t| ≤ 16 →
        (1+|n*t|)^8 * |packet j n L y - packet j n L t| ≤ D * n^3 * |y-t|

public theorem localization [Peter] (j : ℕ) : ∃ b, ∀ D, b ≤ D → Localized j D := by
  obtain ⟨C, c, e⟩ := uniform j
  unfold size at e
  refine ⟨max 1 (10^32*C), fun D hD => ⟨(le_max_left ..).trans hD, ?_⟩⟩
  have hd := (le_max_right ..).trans hD
  intro n hn L hL t ht
  rw [packet_eq j hn hL]
  constructor
  · tropic [e n hn t ht, hn, c, hd]
  intro y hy h
  have d := fun x => (deriv_series (shape j) n x).differentiableAt.hasDerivAt
  obtain ⟨a, ha, r⟩ := along d t y
  rw [r, abs_mul _ (y-t)]
  let z := t + (y-t)*a
  have hz : |z| ≤ 1 := by
    dsimp [z]
    rw [show t + (y-t)*a = (1-a) • t + a • y by simp [smul_eq_mul]; ring]
    exact abs_le.mpr (convex_Icc (-1) 1 (abs_le.mp ht) (abs_le.mp hy)
      (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel ..))
  have w := abs_sub (n*z) (n*(y-t)*a)
  rw [mul_assoc n (y-t), ← mul_sub, add_sub_cancel_right,
      abs_mul n ((y-t)*a), abs_mul (y-t)] at w
  rw [abs_of_nonneg (zero_le_one.trans hn), abs_of_pos ha.1] at w
  tropic [e n hn z hz, w, hn, h, ha.1, ha.2, c, hd]

end Kernel
end

public section
open scoped DesignGate

variable [Request]

/-- Fix the localization constant in the central case, so we can
charge estimates to a definite slot. -/
class Threshold [Design] : Prop where
  localized : Kernel.Localized 0 (c 10)

@[design_gate] theorem thresholdGate [S2.Peter] : DesignGate Threshold := by
  obtain ⟨b, hb⟩ := Kernel.localization 0
  exact (DesignGate.large ⌈b⌉₊).mono fun h =>
    ⟨hb _ ((Nat.le_ceil b).trans (Nat.cast_le.mpr (h 10 (by decide))))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
