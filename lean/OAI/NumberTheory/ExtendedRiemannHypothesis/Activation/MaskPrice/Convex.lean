module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic

/-!
# Mask price convexity

For positive scale `t` and a family of masks over finite labels, consider

* shifting each mask (varying its intercepts by a common additive term);
* scaling each mask by an arbitrary positive factor.

In each case price is jointly convex in these parameters while each
profile stays negative at zero. This is because the raw pressure is
convex, while the dummy pressures are affine along these variations
(constant in the first case and proportional to scale in the second).

Here we give forms convenient for sensors (shift) and probes (scaling).
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]

private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith

variable [Nonempty L] [Finite α]

/-- Scaling: comparison to two other scales whose convex combination
gives the original masks. -/
public theorem Pricing.maskPrice_le_scale
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) {m : α → Mask} (hm : ∀ i, (m i).profile 0 < 0)
    (x : α → L → R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : ∀ i, u * b i + v * c i = 1) :
    P.maskPrice t V m x ≤
      u * P.maskPrice t V (fun i ↦ (m i).scale (b i) (hb i)) x +
      v * P.maskPrice t V (fun i ↦ (m i).scale (c i) (hc i)) x := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have h₁ (i) : (m₁ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hb i) (hm i)
  have h₂ (i) : (m₂ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hc i) (hm i)
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  refine place_le P ht hu hv hs (V.maskBose m x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V hm x)
    (P.press_maskBose ht V h₁ x)
    (P.press_maskBose ht V h₂ x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    change u • (m₁ i).row y + v • (m₂ i).row y = (m i).row y
    rw [Mask.scale_row, Mask.scale_row, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · intro i
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile, PL.smul_apply,
      MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, h, one_mul]

/-- Mask price is convex in per-mask intercept shifts. -/
public theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    ext1 <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis
