module

public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.RankCircuits.Place

/-!
# Invariant non-archimedean site prices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open RankCircuits Transcendence.Tensor
open scoped Classical

variable {K : Type} [Field K]

/-- An exact-wire, base-invariant price. -/
structure NA (v : AbsoluteValue K ℝ) where
  W : Finset Site → ℝ
  price : ExtendedRiemannHypothesis.Price W v
  pair (x y : Site) : W {x,y} = rho x y
  val_shift {X : Type} [Finite X] (u : Base) (L : Layout Site X) (T) :
    price.val (L.map (shift u)) T = price.val L T
  val_rot {X : Type} [Finite X] (R : Base ≃ₗᵢ[ℝ] Base) (L : Layout Site X) (T) :
    price.val (L.map (rot R)) T = price.val L T

structure Cold (K : Type) [Field K] extends NA (ExtendedRiemannHypothesis.trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Site X) (T) {r : ℝ} (hr : 0 < r) :
    price.val (L.map (r • ·)) T = ExtendedRiemannHypothesis.scaleBot r (price.val L T)

def cpAV (p : Nat.Primes) (t : ℕ+) : AbsoluteValue (Cp p) ℝ where
  toFun x := ‖x‖ ^ (t : ℝ)⁻¹
  map_mul' := by intros; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' _ := by positivity
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg x)]
  add_le' x y := by
    rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max x y) with h|h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (norm_nonneg _) h (by positivity))
        (by positivity)
    · rw [add_comm (_ ^ (t : ℝ)⁻¹)]
      exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (norm_nonneg _) h (by positivity))
        (by positivity)

theorem cpAV_apply (p : Nat.Primes) (t : ℕ+) (x) :
    cpAV p t x = ‖x‖ ^ (t : ℝ)⁻¹ := rfl

abbrev Hot (p : Nat.Primes) (t : ℕ+) := NA (cpAV p t)

end OAI.NumberTheory.BSD.C02.Rot
