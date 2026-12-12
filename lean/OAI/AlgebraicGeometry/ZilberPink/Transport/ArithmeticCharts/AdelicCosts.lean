module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ChartConditions

/-!
Adelic costs. `Sight` controls mean and archimedean slopes,
with one integral multiplier; cf. the admissible costs in GridTimeBounds.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open Real

abbrev AdelicCost := Airy qbar
abbrev perch (φ : Move) : Town := arch (restrictQ φ)

structure Sight (Φ : Set Move) (x y : ℝ) (r : AdelicCost) (N : ℕ) : Prop where
  mean : Emb.mean qbar r.val ≤ N * x
  high (φ) : φ ∈ Φ → r (perch φ) ≤ N * y

theorem nn (r : AdelicCost) : 0 ≤ r := r.nonneg

theorem pair_cost (r s : AdelicCost) : r ≤ r+s ∧ s ≤ r+s :=
  ⟨le_add_of_nonneg_right (nn s),le_add_of_nonneg_left (nn r)⟩

variable {Φ : Set Move} {x y : ℝ} {r s : AdelicCost} {M N : ℕ}

theorem Sight.add (a : Sight Φ x y r M) (b : Sight Φ x y s N) :
    Sight Φ x y (r+s) (M+N) := by
  constructor
  · rw [Nat.cast_add,add_mul]
    exact (Emb.mean_add _ _).trans_le (add_le_add a.mean b.mean)
  · intro φ h
    rw [Nat.cast_add,add_mul]
    exact add_le_add (a.high φ h) (b.high φ h)

theorem Sight.nsmul (a : Sight Φ x y r M) (n : ℕ) :
    Sight Φ x y (n • r) (n*M) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_mul]
    constructor
    · rw [Nat.cast_zero,zero_mul]
      exact (map_zero (Emb.mean qbar)).le
    · intro φ _
      rw [Nat.cast_zero,zero_mul]
      exact le_rfl
  | succ n ih =>
    rw [succ_nsmul,Nat.succ_mul]
    exact ih.add a

def lamp : AdelicCost := Airy.arch 1 zero_le_one

theorem lamp_eq (v : Town) : lamp v = infinity v.base := by
  change v.arch 1 = _
  simp [Emb.arch, infinity]

theorem sightLamp (hx : 1 ≤ x) (hy : 1 ≤ y) : Sight Φ x y lamp 1 := by
  constructor
  · rw [Nat.cast_one,one_mul]
    exact (Emb.mean_arch _).trans_le hx
  · intro φ _
    rw [Nat.cast_one,one_mul,lamp_eq]
    exact hy

def petal (z : qbar) : AdelicCost :=
  ⟨fun v => fee v z,fun _ => fee_nonneg ..,(budget_toll z).light⟩

theorem sightPetal (hy : 0 ≤ y) (z : qbar)
    (heightBound : height (algebraMap qbar ℂ z) ≤ x)
    (high : ∀ φ ∈ Φ, ‖φ (algebraMap qbar ℂ z)‖ ≤ exp y) :
    Sight Φ x y (petal z) 1 := by
  constructor
  · rw [Nat.cast_one,one_mul]
    rw [height_map] at heightBound
    exact (budget_toll z).mean_le.trans heightBound
  · intro φ h
    rw [Nat.cast_one,one_mul]
    exact (fee_le ..).mpr ⟨hy,(abv_inf _ _).trans_le (high φ h)⟩

def weight (n : ℕ) : AdelicCost := petal ((n : qbar)⁻¹)

theorem sightWeight (hy : 0 ≤ y) {n : ℕ} (pos : 0 < n) (cost : log n ≤ N * x) :
    Sight Φ x y (weight n) N where
  mean := (budget_levy pos).mean_le.trans cost
  high _ _ := (levy_arch pos rfl).trans_le (by positivity)

/-- Put here to identify that levy together with lamp covers wild. -/
theorem wild_partition {n : ℕ} (pos : 0 < n) (v : Town) :
    wild v.base n = lamp v + weight n v := by
  rw [lamp_eq]
  change _ = _ + levy v n
  by_cases h : v.base = none
  · rw [levy_arch pos h,h,wild_none, infinity_none,add_zero]
  rw [levy_fin pos h, ← Emb.norm_cHom,map_natCast,wild,ite_eq_right h]
  simp [infinity,h]

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
