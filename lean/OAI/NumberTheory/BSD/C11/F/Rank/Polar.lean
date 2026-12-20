module

public import OAI.NumberTheory.BSD.C12.Amp.Quad
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Second

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {a b : G}

/-- First forward difference. -/
def d (a : G) (f : G → ℝ) (x : G) := f (x+a) - f x

/-- Second forward difference. -/
def dd (a : G) (f : G → ℝ) := d a (d a f)

lemma dd_neg (x : G) : dd (-a) f (x+a+a) = dd a f x := by
  simp only [dd, d, add_neg_cancel_right]
  abel

lemma dd_neg' (x : G) : dd (-a) f x = dd a f (x-a-a) := by
  rw [← dd_neg (x-a-a), sub_add_cancel, sub_add_cancel]

lemma dd_sub (x : G) : dd a f (x-a) = f (x+a) + f (x-a) - 2 * f x := by
  rw [dd, d, sub_add_cancel, d, d, sub_add_cancel, two_mul]
  abel

lemma d_comm : d a (d b f) = d b (d a f) := by
  funext x
  simp only [d]
  rw [add_right_comm]
  abel

lemma dd_d : dd a (d b f) = d b (dd a f) := by
  rw [dd, @d_comm _ _ f, d_comm, dd]

lemma dd_comm : dd a (dd b f) = dd b (dd a f) := by
  change dd a (d b (d b f)) = d b (d b (dd a f))
  rw [dd_d, dd_d]

private lemma tail (h : ∀ x, 0 ≤ f x)
    (hs : ∀ x, dd a f x ≤ 0 → dd a f (x+a) ≤ 0)
    (x : G) (hx : dd a f x ≤ 0) :
    f x ≤ f (x+a) := by
  have hn (n : ℕ) : (n:ℝ) * (f x - f (x+a)) ≤ f x := by
    induction n generalizing x with
    | zero => simpa using h x
    | succ n ih =>
        have hm : f x - f (x+a) ≤ f (x+a) - f (x+a+a) := by
          rw [dd, d, d, d] at hx
          linear_combination hx
        rw [Nat.cast_succ, add_mul, one_mul, ← le_sub_iff_add_le, sub_sub_cancel]
        exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans (ih _ (hs x hx))
  by_contra! hh
  obtain ⟨n,hn'⟩ := exists_nat_gt (f x / (f x - f (x+a)))
  exact (not_lt.mpr (hn n)) ((div_lt_iff₀ (sub_pos.mpr hh)).mp hn')

/-- Nonnegative concavity along whole lines forces constancy. -/
lemma constant (h : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f (x+a) + f (x-a) ≤ 2 * f x)
    (x : G) :
    f (x+a) = f x := by
  have hp y : dd a f y ≤ 0 := by
    rw [← add_sub_cancel_right y a, dd_sub]
    exact sub_nonpos.mpr (hs _)
  have hn y : dd (-a) f y ≤ 0 := by rw [dd_neg']; apply hp
  apply le_antisymm
  · simpa using tail h (fun _ _ => hn _) (x+a) (hn _)
  · exact tail h (fun _ _ => hp _) x (hp _)

lemma nonneg (h : ∀ x, 0 ≤ f x)
    (hs : ∀ x, dd a f (x+a) = dd a f x)
    (x : G) : 0 ≤ dd a f x := by
  by_contra! hx
  have hp := tail h (fun y hy => (hs y).trans_le hy) (x+a) ((hs x).trans_le hx.le)
  have hb y : dd a f (y-a) = dd a f y := by rw [← hs (y-a), sub_add_cancel]
  have hn : f (x+a) ≤ f x := by
    rw (occs := .pos [2]) [← add_neg_cancel_right x a]
    refine tail h (fun y hy => ?_) (x+a) ?_
    · simpa only [dd_neg', ← sub_eq_add_neg, hb] using hy
    · rw [dd_neg', hb, add_sub_cancel_right]
      exact hx.le
  exact hx.not_ge (sub_nonneg.mpr ((sub_nonpos.mpr hn).trans (sub_nonneg.mpr hp)))

lemma d_add (x : G) : d (a+b) f x = d a f x + d b f (x+a) := by
  simp only [d, ← add_assoc]
  abel

/-- Direction with constant second difference. -/
def Good (f : G → ℝ) (a : G) : Prop :=
  ∀ x y, dd a f x = dd a f y

lemma good_zero : Good f 0 := by intro x y; simp [dd, d]

lemma Good.neg (ha : Good f a) : Good f (-a) := by
  intro x y
  rw [dd_neg', dd_neg']
  apply ha

lemma Good.mixed_shift (ha : Good f a) (x : G) :
    d a (d b f) (x+a) = d a (d b f) x := by
  rw [← sub_eq_zero]
  change dd a (d b f) x = 0
  rw [dd_d, d, ha (x+b) x, sub_self]

lemma dd_add (ha : Good f a) (hb : Good f b) (x : G) :
    dd (a+b) f x = dd a f x + dd b f x + 2 * d a (d b f) x := by
  rw [dd, d_add, d_comm, d_add, d_comm (a := b) (b := a + b), d_add,
    d_comm (a := b) (b := a), ha.mixed_shift]
  change dd a f x + _ + (_ + dd b f (x+a+a)) = _
  rw [hb (x+a+a) x, two_mul]
  abel

lemma dd_add_nonneg (h : ∀ x, 0 ≤ f x)
    (ha : Good f a) (hb : Good f b) (x : G) :
    0 ≤ dd (a+b) f x := by
  refine nonneg h (fun y => ?_) x
  rw [dd_add ha hb, dd_add ha hb, ha _ y, hb _ y, d_comm, ← add_assoc, hb.mixed_shift,
    d_comm, ha.mixed_shift]

lemma Good.dd_shift (ha : Good f a) (hn : ∀ x, 0 ≤ dd b f x) (x : G) :
    dd b f (x+a) = dd b f x := by
  refine constant hn (fun y => ?_) x
  rw [← sub_nonpos, ← dd_sub, dd_comm, dd, d, d, d]
  rw [ha (y-a+b+b) (y-a), ha (y-a+b) (y-a)]
  simp

/-- Quadraticity from generating second differences. -/
theorem isQuad (h : ∀ x, 0 ≤ f x)
    (h0 : f 0 = 0) (he : ∀ x, f (-x) = f x)
    (hgen : ∀ P : G → Prop, (∀ x, Good f x → P x) →
      (∀ x, P x → P (-x)) → (∀ x y, P x → P y → P (x+y)) → ∀ x, P x) :
    IsQuad f := by
  have all : ∀ x, Good f x := by
    refine hgen _ (fun _ => id) (fun _ => Good.neg) (fun x y hx hy => ?_)
    intro a b
    have hm : ∀ z t, dd (x+y) f (t+z) = dd (x+y) f t := by
      refine hgen _ (fun z hz => hz.dd_shift (dd_add_nonneg h hx hy)) ?_ ?_
      · intro z hz t
        rw [← hz (t + -z), neg_add_cancel_right]
      · intro z w hz hw t
        rw [← add_assoc, hw, hz]
    rw [← sub_add_cancel a b, add_comm (a-b), hm]
  refine ⟨he, fun x y z => ?_⟩
  have hm := all (y+z) x 0
  rw [dd_add (all y) (all z), dd_add (all y) (all z), all y x 0,
    all z x 0, add_right_inj] at hm
  simp only [d, zero_add, h0] at hm
  linear_combination hm / 2

end OAI.NumberTheory.BSD.C11.Second

namespace OAI.NumberTheory.BSD.C11
open IsQuad (cross)

variable {E : Type*} [AddCommGroup E]

/--
A four-variable real form obtained by pairing two outer products.
We need not define any tensor space. `diag` is a norm identity on
the products. `J` acts like multiplication by i.
-/
structure Rectangle (Γ : E → E → E → E → ℝ)
    (g : E → ℝ) (J : E →+ E) : Prop where
  symm (x y z w) : Γ x y z w = Γ z w x y
  add₁ (x x' y z w) : Γ (x+x') y z w = Γ x y z w + Γ x' y z w
  add₂ (x y y' z w) : Γ x (y+y') z w = Γ x y z w + Γ x y' z w
  diag (x y) : Γ x y x y = 2 * g x * g y
  rot (x y z w) : Γ (J x) (J y) z w = Γ x y z w
  JJ (x) : J (J x) = -x
  turn (x) : g (J x) = g x
  quad : IsQuad g

namespace Rectangle

variable {Γ : E → E → E → E → ℝ}
  {g : E → ℝ} {J : E →+ E}
  (h : Rectangle Γ g J) (x y z w : E)
include h

lemma add₃ (z' : E) : Γ x y (z+z') w = Γ x y z w + Γ x y z' w := by
  rw [h.symm, h.add₁, h.symm z, h.symm z']

lemma add₄ (w' : E) : Γ x y z (w+w') = Γ x y z w + Γ x y z w' := by
  rw [h.symm, h.add₂, h.symm z w, h.symm z w']

lemma neg₁ : Γ (-x) y z w = -Γ x y z w := by
  exact map_neg (AddMonoidHom.mk' (fun a => Γ a y z w)
    (fun _ _ => h.add₁ ..)) x

lemma rot₄ : Γ x y z (J w) = -Γ x y (J z) w := by
  rw [h.symm x y z, h.symm x y (J z), ← h.rot (J z), h.JJ, h.neg₁, neg_neg]

lemma mixed : Γ x y z y = cross g x z * g y := by
  have h₁ := h.diag (x+z) y
  rw [h.add₁, h.add₃, h.add₃, h.diag, h.diag, h.symm z y x] at h₁
  unfold IsQuad.cross
  linear_combination h₁ / 2

lemma polar : Γ x y z w + Γ x w z y = cross g x z * cross g y w := by
  have h₂ := h.mixed x (y+w) z
  rw [h.add₂, h.add₄, h.add₄, h.mixed, h.mixed] at h₂
  unfold IsQuad.cross at *
  linear_combination h₂

/-- Pair up the two diagonal tensors, with and without the turn.
Polarizing the norm identity completely determines this sum. -/
lemma main :
    Γ x x y y + Γ (J x) x (J y) y =
      (cross g x y)^2 + (cross g (J x) y)^2 := by
  have hr (a b) : cross g (J a) (J b) = cross g a b := by
    rw [IsQuad.cross, ← map_add, h.turn, h.turn, h.turn, ← IsQuad.cross]
  have hs : cross g x (J y) = -cross g (J x) y := by
    rw [← hr, h.JJ, h.quad.cross_neg_right]
  have hp := h.polar (J x) x y (J y)
  rw [h.rot₄, h.rot, hs] at hp
  linear_combination h.polar x x y y - hp

end Rectangle

open scoped BigOperators

/-- Test the diagonal sum against the real-square bound on arbitrary tensors.
Here the tensor expressions can still be formal words: linearity and
balancing are needed only after pairing. -/
lemma diagonal_test
    {G : Type*} [AddCommGroup G] {T : G → ℝ}
    (hT : IsQuad T)
    (hn : ∀ L, 0 ≤ T L)
    {β : ℝ} {b : G →+ ℝ}
    (hc : ∀ L, β * (b L)^2 ≤ T L)
    {pair : E → E → G} {g : E → ℝ} {J : E →+ E}
    (hb : ∀ x, b (pair x x) = g x)
    (hr : Rectangle (fun x y z w => cross T (pair x y) (pair z w)) g J)
    {ι : Type*} [Fintype ι] (u : ι → E) :
    2 * (β * (∑ i, g (u i))^2) ≤
      ∑ i, ∑ j, ((cross g (u i) (u j))^2 + (cross g (J (u i)) (u j))^2) := by
  let A i := pair (u i) (u i)
  let B i := pair (J (u i)) (u i)
  have hv := hc (∑ i, A i)
  simp only [A, map_sum, hb] at hv
  refine (mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right
    (hn (∑ i, B i)))) (by norm_num)).trans_eq ?_
  rw [mul_add, two_mul, ← two_smul ℕ, hT.double_sum, two_mul, ← two_smul ℕ, hT.double_sum]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hr.main (u i) (u j)

end OAI.NumberTheory.BSD.C11
