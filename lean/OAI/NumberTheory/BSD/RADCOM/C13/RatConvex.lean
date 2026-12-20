module
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Midpoint calculus on rational rays

Elementary lemmas passing from a midpoint convexity hypothesis on an
upper ray in ℚ to full chord inequalities and one-sided slopes. Includes
the equality case for affine interpolation. For use with ranks, calls,
and degree functions in the BSD argument.
-/

public section
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

/-- Secant through 0 on the discrete grid, unnormalized. -/
theorem nat_secant_le (f : ℕ → ℝ)
    (h : ∀ n, f (n+1) + f (n+1) ≤ f n + f (n+2)) :
    ∀ {m n : ℕ}, m ≤ n → n * (f m - f 0) ≤ m * (f n - f 0) := by
  have mono : Monotone fun n => f (n+1) - f n := monotone_nat_of_le_succ fun n => by
    linear_combination h n
  have drop (m : ℕ) : f m - f 0 ≤ m * (f (m+1) - f m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      calc
        _ ≤ (↑m + 1) * (f (m+1) - f m) := by linear_combination ih
        _ ≤ _ := mul_le_mul_of_nonneg_left (mono (Nat.le_succ m)) (by positivity)
  intro m n mn
  induction n, mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have drop' := (drop m).trans (mul_le_mul_of_nonneg_left (mono hn) (by positivity))
    rw [Nat.cast_succ]
    linear_combination ih + drop'

variable {f : ℚ → ℝ} {a x y z : ℚ}

/-- Midpoint convex on `[a,∞)`. -/
@[expose]
def MidConvex (a : ℚ) (f : ℚ → ℝ) : Prop :=
  ∀ ⦃x t : ℚ⦄, a ≤ x → 0 < t → f (x+t) + f (x+t) ≤ f x + f (x+t+t)

/-- Chord inequality. -/
theorem MidConvex.chord (h : MidConvex a f) (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - (x:ℝ)) * (f y - f x) ≤ (y - (x:ℝ)) * (f z - f x) := by
  obtain rfl | hxz := (hxy.trans hyz).eq_or_lt
  · obtain rfl := hxy.antisymm hyz
    exact le_rfl
  have ez := sub_pos.mpr hxz
  let q := (y-x)/(z-x)
  have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) ez.le
  have qu : q ≤ 1 := (div_le_one ez).mpr (sub_le_sub_right hyz _)
  let m := q.num.toNat
  let n := q.den
  have np : (0:ℚ) < n := by exact_mod_cast q.den_pos
  have qmn : (m:ℚ) / n = q := by
    have mq : (m:ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr qp)
    rw [mq]; exact q.num_div_den
  have mn : m ≤ n := by
    have hm := (div_le_one np).mp (qmn ▸ qu)
    exact_mod_cast hm
  let t := (z-x)/n
  have tp : 0 < t := div_pos ez np
  have nz : n * t = z-x := mul_div_cancel₀ _ np.ne'
  have my : m * t = y-x := by
    calc
      _ = (m:ℚ) / n * (z-x) := by dsimp only [t]; ring
      _ = _ := qmn ▸ div_mul_cancel₀ _ ez.ne'
  let F := fun i : ℕ => f (x + i*t)
  have hf (i) : F (i+1) + F (i+1) ≤ F i + F (i+2) := by
    have u : a ≤ x + i*t := hx.trans (le_add_of_nonneg_right (by positivity))
    simpa only [F, show i + 2 = i + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ← add_assoc] using h u tp
  have H := nat_secant_le F hf mn
  dsimp only [F] at H
  rw [my, nz, add_sub_cancel, add_sub_cancel, Nat.cast_zero, zero_mul, add_zero] at H
  have my' : (m:ℝ) * t = y - (x:ℝ) := by exact_mod_cast my
  have nz' : (n:ℝ) * t = z - (x:ℝ) := by exact_mod_cast nz
  rw [← my', ← nz']
  have tp' : 0 < (t:ℝ) := by exact_mod_cast tp
  linear_combination (t:ℝ) * H

theorem MidConvex.adjacent (h : MidConvex a f)
    (hx : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (f y - f x) / (y - (x:ℝ)) ≤ (f z - f y) / (z - (y:ℝ)) := by
  rw [div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr hxy) (by exact_mod_cast sub_pos.mpr hyz)]
  linear_combination h.chord hx hxy.le hyz.le

theorem MidConvex.left_deriv (h : MidConvex a f) (hx : a < x) :
    ∃ d : ℝ, Tendsto (fun t => (f x - f (x - t)) / t) (𝓝[>] (0:ℚ)) (𝓝 d) := by
  let r := x-a
  have rp : 0 < r := sub_pos.mpr hx
  let g := fun t => (f x - f (x - t)) / t
  let S := g '' Set.Ioc 0 r
  have sn : S.Nonempty := Set.nonempty_Ioc.mpr rp |>.image g
  have sb : BddAbove S := by
    refine ⟨f (x+1) - f x, ?_⟩
    rintro _ ⟨t, ⟨tp, tr⟩, rfl⟩
    have xt : a ≤ x-t := le_sub_comm.mp tr
    have h₁ := h.adjacent xt (sub_lt_self x tp) (lt_add_one x)
    push_cast at h₁
    simpa only [sub_sub_cancel, add_sub_cancel_left, div_one] using h₁
  have gm : AntitoneOn g (Set.Ioc 0 r) := by
    rintro s ⟨sp, _⟩ t ⟨tp, tr⟩ st
    have xt : a ≤ x-t := le_sub_comm.mp tr
    dsimp only [g]
    rw [div_le_div_iff₀ (by exact_mod_cast tp) (by exact_mod_cast sp)]
    have h₁ := h.chord xt (sub_le_sub_left st x) (sub_le_self x sp.le)
    push_cast at h₁
    linear_combination h₁
  refine ⟨sSup S, tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, lt⟩ := exists_lt_of_lt_csSup sn hy
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
    exact lt.trans_le (gm ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
  · filter_upwards [Ioc_mem_nhdsGT rp] with t ht
    exact lt_of_le_of_lt (le_csSup sb ⟨t, ht, rfl⟩) hy

/-- Affine on a rational half-line, tested at midpoint steps. -/
@[expose]
def MidAffine (a : ℚ) (f : ℚ → ℝ) : Prop :=
  ∀ ⦃x t : ℚ⦄, a ≤ x → 0 < t → f (x+t) + f (x+t) = f x + f (x+t+t)

theorem MidAffine.chord (h : MidAffine a f)
    (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - (x:ℝ)) * (f y - f x) = (y - (x:ℝ)) * (f z - f x) := by
  have hp : MidConvex a f := fun _ _ u v => (h u v).le
  have hm : MidConvex a (fun t => -f t) := by
    intro x t u v
    rw [← neg_add, ← neg_add, h u v]
  exact le_antisymm (hp.chord hx hxy hyz) (by linear_combination hm.chord hx hxy hyz)

theorem MidAffine.eq (h : MidAffine a f) (hx : a ≤ x) (hy : a ≤ y) :
    f y = f x + (y - (x:ℝ)) * (f (x+1) - f x) := by
  rcases le_total y x with hyx | hxy
  · have H := h.chord hy hyx (lt_add_one x).le
    push_cast at H
    linear_combination -H
  rcases le_total y (x+1) with hyx | hxy'
  · have H := h.chord hx hxy hyx
    push_cast at H
    linear_combination H
  · have H := h.chord hx (lt_add_one x).le hxy'
    push_cast at H
    linear_combination -H

theorem MidAffine.eq_zero (h : MidAffine a f) (h0 : a ≤ 0) (hy : a ≤ y) :
    f y = f 0 + y * (f 1 - f 0) := by simpa using h.eq h0 hy

/-- Affine interpolation on a rational ray. -/
theorem affine_q (f : ℚ → ℝ)
    (h : ∀ x y : ℚ, 0 ≤ x → 0 < y → f x + f (x+y+y) = f (x+y) + f (x+y))
    {t : ℚ} (ht : 0 ≤ t) : f t = f 0 + t * (f 1 - f 0) :=
  MidAffine.eq_zero (a := 0) (fun x y u v => (h x y u v).symm) le_rfl ht

end OAI.NumberTheory.BSD.RADCOM
