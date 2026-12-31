module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Similarities for BT lattices

Shifts and gaps, hence lattice structure and distances.
No completeness assumed. `SimilarityClosed` addresses closed range.
-/

public section

namespace OAI.NumberTheory.Langlands.BT

variable {X Y Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

/-- Scale gaps by `c` and preserve shifts. -/
structure Similarity (f : X → Y) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  gap (x y : X) : gap (f x) (f y) = c * gap x y
  shift (x : X) (t : ℝ) : f (shift x t) = shift (f x) t

namespace Similarity

variable {f : X → Y} {g : Y → Z} {c d : ℝ}

theorem of_sup (hc : 0 ≤ c)
    (hshift : ∀ x t, f (BT.shift x t) = BT.shift (f x) t)
    (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hrk : ∀ x y, rk (f x) - rk (f y) = c * (rk x - rk y)) :
    Similarity f c where
  nonneg := hc
  gap x y := by rw [gap_eq, ← hsup, hrk, gap_eq]
  shift := hshift

variable (h : Similarity f c)
include h

theorem trans (k : Similarity g d) : Similarity (g ∘ f) (d * c) where
  nonneg := mul_nonneg k.nonneg h.nonneg
  gap x y := by rw [Function.comp_apply, Function.comp_apply, k.gap, h.gap, mul_assoc]
  shift x t := by rw [Function.comp_apply, Function.comp_apply, h.shift, k.shift]

theorem rk_sub (x y : X) :
    rk (f x) - rk (f y) = c * (rk x - rk y) := by
  rw [← gap_sub_gap_swap, h.gap, h.gap, ← mul_sub, gap_sub_gap_swap]

theorem monotone : Monotone f := by
  intro x y hxy
  rw [← gap_eq_zero, h.gap, gap_eq_zero.mpr hxy, mul_zero]

theorem le_iff_le (hc : 0 < c) {x y : X} : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h.gap, mul_eq_zero, or_iff_right hc.ne', gap_eq_zero]

theorem injective (hc : 0 < c) : Function.Injective f := by
  intro x y e
  exact le_antisymm ((h.le_iff_le hc).mp e.le) ((h.le_iff_le hc).mp e.ge)

theorem sup (x y : X) : f (x ⊔ y) = f x ⊔ f y := by
  refine (eq_of_le_of_rk_ge (sup_le (h.monotone le_sup_left) (h.monotone le_sup_right)) ?_).symm
  rw [← sub_le_sub_iff_right (rk (f y)), h.rk_sub, ← gap_eq, ← gap_eq, h.gap]

theorem inf (x y : X) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_le_of_rk_ge (le_inf (h.monotone inf_le_left) (h.monotone inf_le_right)) ?_
  rw [← sub_le_sub_iff_left (rk (f x)), h.rk_sub]
  exact (h.gap x y).ge

theorem chop (o x : X) (t : ℝ) : f (chop o x t) = chop (f o) (f x) t := by
  simp only [Langlands.chop, h.sup, h.inf, h.shift]

theorem d₂ (x y : X) : d₂ (f x) (f y) = √c * d₂ x y := by
  unfold Langlands.d₂
  simp only [← h.shift, h.gap, MeasureTheory.integral_const_mul]
  rw [← mul_add, mul_left_comm, Real.sqrt_mul h.nonneg]

variable [MetricSpace X] [MetricSpace Y] [BTMetric X] [BTMetric Y]

theorem dist (x y : X) : dist (f x) (f y) = √c * dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, h.d₂]

theorem isometry (hc : c = 1) : Isometry f :=
  Isometry.of_dist_eq (fun x y => by rw [h.dist, hc, Real.sqrt_one, one_mul])

theorem lipschitz : LipschitzWith ⟨√c, Real.sqrt_nonneg _⟩ f :=
  LipschitzWith.of_dist_le_mul (fun x y => (h.dist x y).le)

theorem continuous : Continuous f := h.lipschitz.continuous

end Similarity
end OAI.NumberTheory.Langlands.BT
