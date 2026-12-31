module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Units and limits for logarithmic prices

Bilinear sewing, convexity and direct sum use slightly different units.
We pass to limits in log units and exponentiate only where directly helpful.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter
open scoped ENNReal Topology

/-- Exponentiate in units `w`. -/
def expAt (w : ℝ) (x : EReal) : ℝ≥0∞ := (↑(w⁻¹) * x : EReal).exp

namespace expAt

variable {w : ℝ}

lemma add (hw : 0 < w) (x y) : expAt w (x+y) = expAt w x * expAt w y := by
  unfold expAt
  rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (by simp), EReal.exp_add]

lemma bot (hw : 0 < w) : expAt w ⊥ = 0 := by
  rw [expAt, EReal.coe_mul_bot_of_pos (by positivity), EReal.exp_bot]

lemma top (hw : 0 < w) : expAt w ⊤ = ∞ := by
  rw [expAt, EReal.coe_mul_top_of_pos (by positivity), EReal.exp_top]

@[simp] lemma zero : expAt w 0 = 1 := by simp [expAt]

lemma coe (w x : ℝ) : expAt w x = ENNReal.ofReal (Real.exp (x / w)) := by
  rw [expAt, mul_comm, ← EReal.coe_mul, EReal.exp_coe, div_eq_mul_inv]

lemma rpow (w : ℝ) (x : EReal) (a : ℝ) :
    expAt w x ^ a = (↑(a/w) * x : EReal).exp := by
  rw [expAt, ← EReal.exp_mul, mul_comm _ (a:EReal), ← mul_assoc, ← EReal.coe_mul, div_eq_mul_inv]

lemma inv (hw : 0 < w) (x : EReal) : expAt w x ^ w = x.exp := by
  rw [rpow, div_self hw.ne', EReal.coe_one, one_mul]

lemma injective (hw : 0 < w) : Function.Injective (expAt w) := fun _ _ h =>
  EReal.exp_strictMono.injective (by rw [← inv hw, h, inv hw])

lemma mono (hw : 0 < w) : Monotone (expAt w) := fun _ _ h =>
  EReal.exp_monotone (mul_le_mul_of_nonneg_left h (by positivity))

lemma lt_top (hw : 0 < w) {x} : expAt w x < ∞ ↔ x < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top, ← top hw, Ne, (injective hw).eq_iff, Ne]

lemma tendsto {I : Type*} {L : Filter I} {w : I → ℝ} {f : I → EReal} {J : ℝ} {x : EReal}
    (hJ : 0 < J) (hw : Tendsto w L (𝓝 J)) (hf : Tendsto f L (𝓝 x)) :
    Tendsto (fun i => expAt (w i) (f i)) L (𝓝 (expAt J x)) := by
  apply (ENNReal.continuous_exp.tendsto _).comp
    (EReal.Tendsto.mul ((continuous_coe_real_ereal.tendsto _).comp (hw.inv₀ hJ.ne')) hf ..)
  all_goals left; simp [hJ.ne']

end expAt

/-- Normalization: divide by `s`, subtract `r` (typically `J * log #`). -/
def normalized (s r : ℝ) (p : EReal) : EReal := ↑(s⁻¹) * p + ↑(-r)

namespace normalized

variable {s : ℝ}

lemma mono (hs : 0 < s) (r) : Monotone (normalized s r) := fun _ _ h =>
  add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _

lemma add (hs : 0 < s) (r t : ℝ) (x y : EReal) :
    normalized s (r+t) (x+y) = normalized s r x + normalized s t y := by
  unfold normalized
  rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (by simp),
    neg_add, EReal.coe_add, add_add_add_comm]

lemma mul {a : ℝ} (ha : 0 < a) (r : ℝ) (x : EReal) :
    normalized s (a*r) (↑a*x) = ↑a * normalized s r x := by
  unfold normalized
  rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity : 0 ≤ (a:EReal)) (by simp),
    mul_left_comm, ← mul_neg, EReal.coe_mul]

end normalized

variable {I : Type*}

/-- Ultralimit of normalized prices. -/
def nlim (U : UFrame I) (s r : I → ℝ) (p : I → EReal) : EReal :=
  (U.ultra.map fun i => normalized (s i) (r i) (p i)).lim

namespace nlim

lemma tendsto (U : UFrame I) (s r : I → ℝ) (p : I → EReal) :
    Tendsto (fun i => normalized (s i) (r i) (p i)) U.f (𝓝 (nlim U s r p)) :=
  (U.ultra.map _).le_nhds_lim

variable {U : UFrame I} {s r t : I → ℝ} {p q : I → EReal}

lemma congr (hr : ∀ᶠ i in U.f, r i = t i) (hp : ∀ᶠ i in U.f, p i = q i) :
    nlim U s r p = nlim U s t q :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto ..) (tendsto ..)
    ((hr.and hp).mono fun _ h => congrArg₂ _ h.1 h.2)

lemma mono (hs : ∀ i, 0 < s i)
    (hr : ∀ᶠ i in U.f, r i = t i) (hp : ∀ᶠ i in U.f, p i ≤ q i) :
    nlim U s r p ≤ nlim U s t q := by
  apply le_of_tendsto_of_tendsto (tendsto ..) (tendsto ..)
  filter_upwards [hr, hp] with i h k
  rw [h]
  exact normalized.mono (hs i) _ k

lemma bot (hs : ∀ i, 0 < s i) (hp : ∀ᶠ i in U.f, p i = ⊥) : nlim U s r p = ⊥ := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto ..) tendsto_const_nhds
  filter_upwards [hp] with i hi
  rw [normalized, hi, EReal.coe_mul_bot_of_pos (inv_pos.mpr (hs i)), EReal.bot_add]

lemma add (hs : ∀ i, 0 < s i) (hp : nlim U s r p < ⊤) (hq : nlim U s t q < ⊤) :
    nlim U s (fun i => r i + t i) (fun i => p i + q i) = nlim U s r p + nlim U s t q := by
  have h : ContinuousAt (fun z : EReal × EReal => z.1 + z.2)
      (nlim U s r p, nlim U s t q) :=
    EReal.continuousAt_add (.inl hp.ne) (.inr hq.ne)
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto ..)
    (h.tendsto.comp ((tendsto ..).prodMk_nhds (tendsto ..)))
    (Eventually.of_forall fun i => normalized.add (hs i) ..)

lemma mul {a : ℝ} (ha : 0 < a) :
    nlim U s (fun i => a*r i) (fun i => ↑a*p i) = ↑a * nlim U s r p := by
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto ..)
    (EReal.Tendsto.mul tendsto_const_nhds (tendsto ..)
      (.inl (by positivity)) (.inl (by positivity)) (.inl (by simp)) (.inl (by simp)))
    (Eventually.of_forall fun i => normalized.mul ha ..)

lemma shift (hs : ∀ i, 0 < s i) {k : I → ℝ} {a : ℝ}
    (hk : Tendsto (fun i => k i / s i) U.f (𝓝 a)) :
    nlim U s r (fun i => p i + ↑(k i)) = nlim U s r p + ↑a := by
  have h : ContinuousAt (fun z : EReal × EReal => z.1 + z.2)
      (nlim U s r p, ↑a) :=
    EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto ..)
    (h.tendsto.comp ((tendsto ..).prodMk_nhds ((continuous_coe_real_ereal.tendsto _).comp hk)))
  refine Eventually.of_forall fun i => ?_
  change _ = normalized _ _ _ + ↑(k i / s i)
  simpa [normalized, div_eq_mul_inv, mul_comm (k i)] using
    normalized.add (hs i) (r i) 0 (p i) ↑(k i)

lemma mono_of_error (hs : ∀ i, 0 < s i) {k : I → ℝ}
    (hk : Tendsto (fun i => k i / s i) U.f (𝓝 0))
    (hr : ∀ᶠ i in U.f, r i = t i)
    (hp : ∀ᶠ i in U.f, p i ≤ q i + ↑(k i)) :
    nlim U s r p ≤ nlim U s t q := by
  calc
    _ ≤ nlim U s t (fun i => q i + ↑(k i)) := mono hs hr hp
    _ = _ := by rw [shift hs hk, EReal.coe_zero, add_zero]

/-- Change from width units, absorbing a common charge. -/
lemma exp_sum {w : I → ℝ} {J : ℝ}
    (hs : ∀ i, 0 < s i) (hJ : 0 < J) (hw : Tendsto (fun i => w i / s i) U.f (𝓝 J))
    {m : I → EReal} (h : ∀ᶠ i in U.f,
      expAt (w i) (m i) = expAt (w i) (p i) + expAt (w i) (q i)) :
    expAt J (nlim U s r m) = expAt J (nlim U s r p) + expAt J (nlim U s r q) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (expAt.tendsto hJ hw (tendsto ..))
    ((expAt.tendsto hJ hw (tendsto ..)).add (expAt.tendsto hJ hw (tendsto ..)))
  filter_upwards [h, hw.eventually (lt_mem_nhds hJ)] with i hi hwi
  have aux (z : EReal) :
      expAt (w i / s i) (normalized (s i) (r i) z) =
        expAt (w i) z * expAt (w i / s i) ↑(-r i) := by
    rw [normalized, expAt.add hwi]
    congr 1
    unfold expAt
    rw [← mul_assoc, ← EReal.coe_mul, inv_div, div_mul_eq_mul_div,
      mul_inv_cancel₀ (hs i).ne', one_div]
  rw [aux, aux, aux, hi, add_mul]

end nlim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
