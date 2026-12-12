module

public import OAI.NumberTheory.ABC.Effective.Line.TangentSupport
public import OAI.NumberTheory.ABC.Effective.Line.ValuationBounds

/-!
# Saturation and a determinant step

Here and in the upper-level argument let:

* `j`, `k` be two levels; eventually `k = j + 1`;
* `δ` be a fixed tangent derivative at level `j`;
* `v = μ s` be the ordinary log norm;
* `v⁺ = μ j` be the enlarged log norm at level `j`, so `δ` is
  non-expansive in `v⁺`;
* "lower" mean killed by all tangent derivatives at level `k`.

Make explicit a saturation under `δ` and certain linear operations;
we'll prove that it preserves a `v` bound up to a small error. This is
important because using the crude `v` estimate on each differentiation
separately would cost too much in total.

Key algebraic step: if `L` is a word at `k` and `Lf` nonzero lower, and
`h` is in the saturation of `f`, then

`(Lf) h - (Lh) f`

is in the saturation of

`(Lf) (δf) - δ(Lf) f`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable (g j k i f) in
/-- Syntactic saturation under the derivative and linear combinations with lower
coefficients (quotients with common denominator allowed
provided the result is polynomial) that have `v⁺ ≤ 0`. -/
inductive Sat : WP σ s K → Prop
  | self : Sat f
  | tangent {x} : Sat x → Sat (δ x)
  | combine {u b c x y z} :
      Sat x → Sat y →
      Lower p k u → Lower p k b → Lower p k c →
      u ≠ 0 → v⁺ b ≤ v⁺ u → v⁺ c ≤ v⁺ u → u * z = b * x + c * y →
      Sat z

namespace Sat

theorem zero : Sat g j k i f 0 :=
  combine self self Lower.one Lower.zero Lower.zero one_ne_zero
    (by simp) (by simp) (by simp)

theorem add {x y} (hx : Sat g j k i f x) (hy : Sat g j k i f y) :
    Sat g j k i f (x + y) :=
  combine hx hy Lower.one Lower.one Lower.one one_ne_zero le_rfl le_rfl (by simp)

theorem iterate (n : ℕ) : Sat g j k i f (δ^[n] f) := by
  induction n with
  | zero => exact self
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tangent

theorem plus (hh : Sat g j k i f h) : v⁺ h ≤ v⁺ f := by
  induction hh with
  | self => exact le_rfl
  | tangent _ ih => exact (g.free i j _).trans ih
  | combine _ _ _ _ _ hu hb hc he ih₁ ih₂ =>
    apply WithBot.le_of_add_le_add_left (v⁺.ne_bot hu)
    rw [← v⁺.map_mul, he]
    exact v⁺.map_add_le (by rw [v⁺.map_mul]; exact add_le_add hb ih₁)
      (by rw [v⁺.map_mul]; exact add_le_add hc ih₂)

theorem eq_zero (hh : Sat g j k i f h) (hf : f = 0) : h = 0 :=
  v⁺.eq_bot_iff.mp (bot_unique (hh.plus.trans_eq (by rw [hf, v⁺.map_zero])))

theorem on_word (hh : Sat g j k i f h) (w : List σ) :
    Sat g j k i (word p k w f) (word p k w h) := by
  induction hh with
  | self => exact self
  | tangent _ ih => rw [word_tangent]; exact ih.tangent
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    rw [← hlu.word_mul, he, map_add, hlb.word_mul, hlc.word_mul]

theorem lower (hh : Sat g j k i f h) (hf : Lower p k f) : Lower p k h := by
  intro i'
  have hx := hh.on_word [i']
  simp only [word_cons, word_nil] at hx
  exact hx.eq_zero (hf i')

variable {w : List σ}
local notation "L" => word p k w

/-- Cross elimination at a leading tangent derivative.

Write `a = Lf`, `G = a δf - (δa) f`, `T(h) = a h - (Lh) f`.
In the tangent step,

`T(δh) = δT(h) + ((Lh) G - (δa) T(h))/a`.

That correction is allowed since `Lh` is lower with `v⁺(Lh) ≤ v⁺(a)`,
and similarly for `δa`. -/
theorem eliminate (hh : Sat g j k i f h) (ha : Lower p k (L f)) (hne : L f ≠ 0) :
    Sat g j k i (L f * δ f - δ (L f) * f) (L f * h - L h * f) := by
  induction hh with
  | self => rw [sub_self]; exact zero
  | @tangent h hh ih =>
    rw [word_tangent, ← add_sub_cancel (δ (L f * h - L h * f)) (L f * δ h - δ (L h) * f)]
    have hb := hh.on_word w
    refine ih.tangent.add (combine self ih ha (hb.lower ha) (ha.tangent i j).neg hne
      hb.plus (by rw [v⁺.map_neg]; exact g.free i j _) ?_)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    have hL := congrArg L he
    rw [hlu.word_mul, map_add, hlb.word_mul, hlc.word_mul] at hL
    linear_combination L f * he - f * hL

end Sat
end OAI.NumberTheory.ABC.Effective.Line.Valued
