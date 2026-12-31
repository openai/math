module

public import OAI.NumberTheory.Langlands.EN.GoodCost
import Mathlib.Data.EReal.Inv
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Supporting state

The HN certificate is the supporting inequality with equality at the
state itself (`Wv:pressure:minorant`). Equivalent to the quadratic
remainder for homogeneous functions; for the radial Euler identity
it suffices to test the remainder at zero and at twice the state (no
differentiation).

The certificate lemmas don't assume convexity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X] {f g : X → EReal} {x y : X}

/-- Supporting inequality with contact. -/
structure IsHN (f : X → EReal) (x : X) : Prop where
  support (y : X) : ↑(-pairing y x : ℝ) ≤ f y
  value : f x = ↑(-(dist x 0 ^ 2) : ℝ)

namespace IsHN

lemma mk' (hs : ∀ y, ↑(-pairing y x : ℝ) ≤ f y)
    (hv : f x ≤ ↑(-(dist x 0 ^ 2) : ℝ)) : IsHN f x :=
  ⟨hs, le_antisymm hv (by simpa only [pairing_self] using hs x)⟩

lemma ne_top (h : IsHN f x) : f x ≠ ⊤ := h.value ▸ EReal.coe_ne_top _

lemma obj_value (h : IsHN f x) : obj f x = ↑(-(dist x 0 ^ 2) / 2 : ℝ) := by
  rw [obj, h.value, ← EReal.coe_add]
  congr 1
  ring

lemma remainder (h : IsHN f x) (y : X) :
    obj f x + ↑(dist y x ^ 2 / 2 : ℝ) ≤ obj f y := by
  rw [h.obj_value, obj, ← EReal.coe_add, coe_le_add_coe]
  convert h.support y using 2
  unfold pairing; ring

lemma min (h : IsHN f x) (y : X) : obj f x ≤ obj f y :=
  (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)))).trans (h.remainder y)

lemma dist_sq_le (h : IsHN f x) {c : ℝ} (hy : obj f y ≤ obj f x + ↑c) :
    dist y x ^ 2 ≤ 2*c := by
  have h' := (h.remainder y).trans hy
  rw [h.obj_value, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h'
  linear_combination 2*h'

lemma unique (h : IsHN f x) (hy : obj f y ≤ obj f x) : y = x := by
  have h' := h.dist_sq_le (y := y) (c := 0) (by simpa only [EReal.coe_zero, add_zero])
  simpa using h'

lemma hn_eq (h : IsHN f x) : hn f = x := by
  exact h.unique (Classical.epsilon_spec (p := fun z => ∀ y, obj f z ≤ obj f y) ⟨x,h.min⟩ x)

lemma eq_of_nonneg (h : IsHN f x) (hf : 0 ≤ f x) : x = 0 := by
  rw [h.value, EReal.coe_nonneg, neg_nonneg] at hf
  simpa using hf

lemma zero (hf : ∀ x, 0 ≤ f x) (hz : f 0 = 0) : IsHN f 0 :=
  ⟨fun y => by simpa using hf y, by simpa⟩

lemma stability (h : IsHN f x) (k : IsHN g y) {a b : ℝ}
    (hx : g x ≤ f x + ↑a) (hy : f y ≤ g y + ↑b) :
    dist x y ^ 2 ≤ a + b := by
  have hx' := (k.support x).trans hx
  have hy' := (h.support y).trans hy
  rw [h.value, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx'
  rw [k.value, ← EReal.coe_add, EReal.coe_le_coe_iff, pairing_comm] at hy'
  unfold pairing at hx' hy'
  linear_combination hx' + hy'

lemma dist_le (h : IsHN f x) (k : IsHN g y) {c : ℝ} (hc : 0 ≤ c)
    (d : X → ℝ) (hd : ∀ z, g z = f z + ↑(d z))
    (hl : ∀ z w, d z - d w ≤ c * dist z w) : dist x y ≤ c := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he|hp
  · rw [← he]; exact hc
  have hy : f y ≤ g y + ↑(-d y : ℝ) := by
    rw [hd y, add_coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  rw [← mul_le_mul_iff_left₀ hp, ← pow_two]
  exact (h.stability k (hd x).le hy).trans (by simpa [sub_eq_add_neg] using hl x y)

variable {Y : Type} [MetricSpace Y] [Zero Y] {F : Y → EReal}

/-- Transfer via a comparison map, e.g., restriction of support to a
subspace. -/
lemma transfer (h : IsHN f x) (z : Y)
    (p : Y → X) (hp : ∀ w, f (p w) ≤ F w)
    (hd : ∀ w, pairing (p w) x ≤ pairing w z)
    (hn : dist z 0 = dist x 0) (he : F z ≤ f x) :
    IsHN F z :=
  mk' (fun w => (EReal.coe_le_coe_iff.mpr (neg_le_neg (hd w))).trans
    ((h.support (p w)).trans (hp w))) (by rw [hn, ← h.value]; exact he)

lemma isometry (h : IsHN f x) (p : X → Y) (hp : Function.Surjective p)
    (hd : ∀ z w, dist (p z) (p w) = dist z w) (hz : p 0 = 0)
    (he : ∀ z, F (p z) = f z) :
    IsHN F (p x) := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨z,rfl⟩ := hp y
    rw [he, pairing, ← hz, hd, hd, hd]
    exact h.support z
  · rw [he, ← hz, hd]
    exact h.value

variable [CAT0Cone X]

lemma mul (h : IsHN f x) {c : ℝ} (hc : 0 ≤ c)
    (hs : f (dilate c x) = ↑c * f x) :
    IsHN (fun y => ↑c * f y) (dilate c x) := by
  constructor
  · intro y
    rw [pairing_dilate_right _ _ hc, ← mul_neg, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h.support _) (EReal.coe_nonneg.mpr hc)
  · rw [hs, h.value, dist_dilate_zero _ hc, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    ring

lemma of_remainder (hf : GoodCost f)
    (h : ∀ y : X, obj f x + ↑(dist y x ^ 2 / 2 : ℝ) ≤ obj f y) : IsHN f x := by
  have hu : f x ≤ ↑(-(dist x 0 ^ 2) : ℝ) := by
    have hz := h 0
    rw [obj, obj, dist_self, hf.zero, zero_add, dist_comm (0:X), add_coe_add,
      add_coe_le_coe] at hz
    convert hz using 2
    ring
  obtain ⟨a,ha⟩ := hf.exists_real (hu.trans_lt (EReal.coe_lt_top _)).ne
  have hl : -(dist x 0 ^ 2) ≤ a := by
    have hp : (0:ℝ) < 2 := by norm_num
    have hd := h (dilate 2 x)
    rw [obj, obj, dist_dilate_self _ hp.le, dist_dilate_zero _ hp.le, hf.hom _ hp, ha,
      ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, mul_pow, sq_abs] at hd
    linear_combination hd
  refine mk' (fun y => ?_) hu
  have hy := h y
  rw [obj, obj, ha, ← EReal.coe_add, ← EReal.coe_add, coe_le_add_coe] at hy
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hy
  unfold pairing
  linear_combination hl

end IsHN
end OAI.NumberTheory.Langlands.EN
