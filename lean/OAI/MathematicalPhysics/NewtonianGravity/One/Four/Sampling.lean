module

public import OAI.MathematicalPhysics.NewtonianGravity.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

/-!
# Mean-value helpers

Common to the four-body flight estimates and triple comparisons.
We often need to evaluate a change on a flight, or a part of one,
when we only know derivative bounds up to order of magnitude.
We can reason pointwise, at the witness from an appropriate mean-value lemma;
no integrals needed.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

namespace Superscripts
-- Some common powers
scoped notation:80 x:81 "²" => HPow.hPow x (2 : ℕ)
scoped notation:80 x:81 "³" => HPow.hPow x (3 : ℕ)
scoped notation:80 x:81 "⁴" => HPow.hPow x (4 : ℕ)
end Superscripts

open Set Ul
open scoped Gauge Superscripts

variable [World]

/-- Hyperreals. -/
abbrev R := Ul ℝ

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma sample (f : R → Ul X) (g : R → R) (a b : R) :
    ∃ t ∈ uIcc a b, ∀ ⦃v r⦄, UDeriv f v t → UDeriv g r t →
      un (f b - f a) * |r| ≤ |g b - g a| * un v := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; exact umvt _ _ h
  rw [uIcc_of_ge h, abs_sub_comm, ← neg_sub (f a), un_neg]
  exact umvt _ _ h

lemma plain (f : R → Ul X) (a b : R) :
    ∃ t ∈ uIcc a b, ∀ ⦃v⦄, UDeriv f v t → un (f b - f a) ≤ |b - a| * un v := by
  obtain ⟨t, h, m⟩ := sample f (fun t => t) a b
  refine ⟨t, h, fun _ d => ?_⟩
  specialize m d .id
  rwa [abs_of_pos zero_lt_one, mul_one] at m

/-- Sample derivative against affine extrapolation. -/
lemma affine (f : R → Ul X) (a b : R) (x : Ul X) :
    ∃ t ∈ uIcc a b, ∀ ⦃v⦄, UDeriv f v t →
      un (f b - (f a + (b - a) • x)) ≤ |b - a| * un (v - x) := by
  obtain ⟨t, ht, m⟩ := plain (fun t => f t - (t - a) • x) a b
  refine ⟨t, ht, fun v dv => ?_⟩
  specialize m (dv.sub (((UDeriv.id.sub_const a).smul_const x).congr (one_smul ..)))
  rwa [sub_self, zero_smul, sub_zero, sub_right_comm, sub_sub] at m

/-- Sample against reciprocal radius. Useful for forces with inverse-square decay. -/
lemma decay (f : R → Ul X) (r : R → R) (a b : R) :
    ∃ t ∈ uIcc a b, ∀ ⦃v u⦄, UDeriv f v t → UDeriv r u t → r t ≠ 0 →
      un (f b - f a) * |-u / (r t)²| ≤ |(r b)⁻¹ - (r a)⁻¹| * un v := by
  obtain ⟨t, ht, m⟩ := sample f (fun t => (r t)⁻¹) a b
  exact ⟨t, ht, fun _ _ dv du ne => m dv (du.inv ne)⟩

/-- In particular, inverse-square decay with distance along a ray. -/
lemma ray_bound (f : R → Ul X) {d v a b : R} (dp : 0 < d) (vp : 0 < v)
    (der : ∀ t ∈ uIcc a b, ∃ y, UDeriv f y t ∧ un y ≼₀ 1 / (d + |t - a| * v)²) :
    un (f b - f a) ≼₀ 1 / (d * v) := by
  obtain ⟨w, hw, h⟩ : ∃ w, |w| = v ∧ ∀ t ∈ uIcc a b, (t - a) * w = |t - a| * v := by
    rcases le_total a b with l | l
    · rw [uIcc_of_le l]
      exact ⟨v, abs_of_pos vp, fun t ht => by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]⟩
    rw [uIcc_of_ge l]
    exact ⟨-v, by rw [abs_neg, abs_of_pos vp], fun t ht => by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), mul_neg, neg_mul]⟩
  obtain ⟨t, ht, m⟩ := decay f (fun t => d + (t - a) * w) a b
  obtain ⟨y, dy, bound⟩ := der t ht
  have dr : UDeriv (fun t => d + (t - a) * w) w t := by
    exact ((UDeriv.const d).add ((UDeriv.id.sub_const a).smul_const w)).congr
      ((zero_add _).trans (one_mul _))
  specialize m dy dr
  rw [h t ht, sub_self, zero_mul, add_zero, h b right_mem_uIcc] at m
  trop [m, dp, vp, hw, bound]

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Four
