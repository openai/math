module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air

/-!
# Bend through the band
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal

variable {r : Range}

lemma Range.high (r : Range) : 0 < r.hi := r.pos.trans r.lt

lemma Range.bend_nonneg (r : Range) (x) : 0 ≤ r.bend x := le_sup_right

lemma Range.bend_le (r : Range) (x) : r.bend x ≤ x⁺ :=
  sup_le ((min_le_left ..).trans ((min_le_left ..).trans (le_posPart x))) (posPart_nonneg x)

lemma Range.bend_hi (r : Range) (x) : r.bend x ≤ r.hi :=
  sup_le (min_le_right ..) r.high.le

lemma Range.bend_core {x} (hx : x ∈ Icc r.lo r.hi) : r.bend x = x⁺ := by
  have := hx.1
  rw [bend,min_eq_left (by linarith : x ≤ 2*x-r.lo), min_eq_left hx.2]
  rfl

lemma Range.bend_lip (r : Range) : ∃ K, LipschitzWith K r.bend := by
  exact ⟨_, ((LipschitzWith.id.min ((lipschitzWith_smul (2:ℝ)).sub (LipschitzWith.const r.lo))).min
    (LipschitzWith.const _)).max (LipschitzWith.const _)⟩

namespace Wave
variable (w : Wave r)

lemma upper : ∃ B, ∀ x, w.h x ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := r.lo) (b := r.hi)).bddAbove_image
    w.lip.choose_spec.continuous.continuousOn
  refine ⟨max B 0,fun x => ?_⟩
  by_cases h : x ∈ Ioo r.lo r.hi
  · exact le_max_of_le_left (hB ⟨_,Ioo_subset_Icc_self h,rfl⟩)
  · rw [w.vanish x h]; exact le_max_right ..

lemma cut_nonneg (x) : 0 ≤ w.cut x :=
  add_nonneg (mul_nonneg r.heat (r.bend_nonneg x)) (w.nonneg _)

lemma cut_le (x) : w.cut x ≤ w.full x :=
  add_le_add (mul_le_mul_of_nonneg_left (r.bend_le x) r.heat) le_rfl

lemma cut_upper : ∃ B, ∀ x, w.cut x ≤ B :=
  ⟨_,fun x => add_le_add (mul_le_mul_of_nonneg_left (r.bend_hi x) r.heat) (w.upper.choose_spec x)⟩

lemma cut_lip : ∃ K, LipschitzWith K w.cut :=
  ⟨_, ((lipschitzWith_smul r.base).comp r.bend_lip.choose_spec).add w.lip.choose_spec⟩

lemma full_lip : ∃ K, LipschitzWith K w.full :=
  ⟨_, ((lipschitzWith_smul r.base).comp (LipschitzWith.id.max (LipschitzWith.const 0))).add w.lip.choose_spec⟩

lemma recover (x) : max (r.base * x⁺) (w.cut x) = w.full x := by
  refine le_antisymm (max_le (le_add_of_nonneg_right (w.nonneg x)) (w.cut_le x)) ?_
  by_cases h : x ∈ Ioo r.lo r.hi
  · rw [cut, Range.bend_core (Ioo_subset_Icc_self h)]
    exact le_max_right ..
  · rw [full,w.vanish x h,add_zero]
    exact le_max_left ..

lemma cut_low {x} (hx : x ≤ r.lo/2) : w.cut x = 0 := by
  have e : r.bend x = 0 :=
    sup_eq_right.mpr ((min_le_left ..).trans ((min_le_right ..).trans (by linarith)))
  rw [cut,e,w.vanish x (fun h => by linarith [h.1,r.pos]),mul_zero,add_zero]

end Wave
end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
