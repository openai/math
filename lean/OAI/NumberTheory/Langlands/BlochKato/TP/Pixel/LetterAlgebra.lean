module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter

/-!
# Algebra of readable observables

Letters are closed under algebra operations. Also if |f| is bounded away
from zero on a set, we can read 1/f there.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Real (exp)

private lemma growAdd {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    a * exp (a * t) + b * exp (b * t) ≤
      (a+b) * exp ((a+b) * t) := by
  rw [add_mul (c := exp _)]
  gcongr
  · exact le_add_of_nonneg_right hb
  · exact le_add_of_nonneg_left ha

private lemma addEst {a b t d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hx : |x| ≤ a * exp (a*t) * d) (hy : |y| ≤ b * exp (b*t) * d) :
    |x+y| ≤ (a+b) * exp ((a+b)*t) * d :=
  (abs_add_le ..).trans ((add_le_add hx hy).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (growAdd ha hb ht) hd))

variable {K : Type} [Group K] [TopologicalSpace K]
variable {l : LieQuotient K} {f g : TimeGroup K → ℝ}

lemma Letter.plus (hf : Letter l f) (hg : Letter l g) : Letter l (f + g) := by
  obtain ⟨a,hf⟩ := hf
  obtain ⟨b,hg⟩ := hg
  have ha : 0 ≤ a := zero_le_one.trans hf.one_le
  have hb : 0 ≤ b := zero_le_one.trans hg.one_le
  refine ⟨a+b, hf.one_le.trans (le_add_of_nonneg_right hb),
    hf.continuous.add hg.continuous, fun x => ?_, fun x y X h => ?_⟩
  · exact (abs_add_le ..).trans
      ((add_le_add (hf.bound x) (hg.bound x)).trans (growAdd ha hb (abs_nonneg _)))
  · rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact addEst ha hb (by positivity) (by positivity) (hf.lip x y X h) (hg.lip x y X h)

private lemma growMul {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (a * exp (a * t)) * (b * exp (b * t)) ≤
      (a*b+a+b) * exp ((a*b+a+b) * t) := by
  rw [mul_mul_mul_comm a, ← Real.exp_add, ← add_mul]
  gcongr <;> linarith [mul_nonneg ha hb]

private lemma mulEst {a b t d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hx : |x| ≤ a * exp (a*t)) (hy : |y| ≤ b * exp (b*t) * d) :
    |x*y| ≤ (a*b+a+b) * exp ((a*b+a+b)*t) * d := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (growMul ha hb ht) hd

private lemma growMono {a b u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : 0 ≤ u) (huv : u ≤ v) : a * exp (a*u) ≤ b * exp (b*v) := by
  have hb := ha.trans hab
  gcongr

lemma Letter.times (hf : Letter l f) (hg : Letter l g) : Letter l (f * g) := by
  obtain ⟨a,hf⟩ := hf
  obtain ⟨b,hg⟩ := hg
  have ha : 0 ≤ a := zero_le_one.trans hf.one_le
  have hb : 0 ≤ b := zero_le_one.trans hg.one_le
  have hc : 0 ≤ a*b+a+b := by positivity
  have hd : 0 ≤ b*a+b+a := by positivity
  refine ⟨(a*b+a+b)+(b*a+b+a), ?_,
    hf.continuous.mul hg.continuous, fun x => ?_, fun x y X h => ?_⟩
  · apply le_add_of_le_of_nonneg ?_ hd
    exact hg.one_le.trans (le_add_of_nonneg_left (by positivity))
  · rw [Pi.mul_apply, abs_mul]
    refine (mul_le_mul (hf.bound x) (hg.bound x) (abs_nonneg _) (by positivity)).trans ?_
    exact (growMul ha hb (abs_nonneg _)).trans
      (growMono hc (le_add_of_nonneg_right hd) (abs_nonneg _) le_rfl)
  · rw [Pi.mul_apply, Pi.mul_apply,
      show f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) by ring]
    apply addEst hc hd (by positivity) (by positivity)
    · refine mulEst ha hb (by positivity) (by positivity) ?_ (hg.lip x y X h)
      exact (hf.bound x).trans (growMono ha le_rfl (abs_nonneg _) (le_max_left ..))
    · refine mulEst hb ha (by positivity) (by positivity) ?_ (hf.lip x y X h)
      exact (hg.bound y).trans (growMono hb le_rfl (abs_nonneg _) (le_max_right ..))

private lemma invLip {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    |(max δ x)⁻¹ - (max δ y)⁻¹| ≤ (δ*δ)⁻¹ * |x-y| := by
  have p t := hd.trans_le (le_max_left δ t)
  rw [inv_sub_inv (p x).ne' (p y).ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos (p x) (p y)),
    mul_comm _ |x-y|, ← div_eq_mul_inv]
  apply div_le_div₀
  · exact abs_nonneg _
  · exact (abs_max_sub_max_le_max ..).trans
      (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
  · positivity
  · exact mul_le_mul (le_max_left ..) (le_max_left ..) hd.le (p x).le

private lemma letterInvClip (hf : Letter l f) {δ : ℝ} (hd : 0 < δ) :
    Letter l (fun z => (max δ (f z))⁻¹) := by
  obtain ⟨a,hf⟩ := hf
  have ha : 0 ≤ a := zero_le_one.trans hf.one_le
  let b := (δ*δ)⁻¹ * a
  have hb : 0 ≤ b := by unfold b; positivity
  let c := max a (max δ⁻¹ b)
  have ac : a ≤ c := le_max_left ..
  have ic : δ⁻¹ ≤ c := le_max_of_le_right (le_max_left ..)
  have bc : b ≤ c := le_max_of_le_right (le_max_right ..)
  have hc := ha.trans ac
  have p z := hd.trans_le (le_max_left δ (f z))
  refine ⟨c, hf.one_le.trans ac,
    (continuous_const.max hf.continuous).inv₀ (fun z => (p z).ne'),
    fun z => ?_, fun x y X h => ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (p z))]
    refine (inv_anti₀ hd (le_max_left ..)).trans (ic.trans ?_)
    exact le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr (by positivity))
  · refine (invLip hd ..).trans
      ((mul_le_mul_of_nonneg_left (hf.lip x y X h) (by positivity)).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    change b * _ * _ ≤ _
    gcongr

lemma Letter.safe {X : Set (TimeGroup K)} (hf : Letter l f) {δ : ℝ} (pos : 0 < δ)
    (away : ∀ z ∈ X, δ ≤ |f z|) :
    ∃ g : TimeGroup K → ℝ, Letter l g ∧ ∀ z ∈ X, f z * g z = 1 := by
  have d2 : 0 < δ*δ := by positivity
  refine ⟨_, hf.times (letterInvClip (hf.times hf) d2), fun z hz => ?_⟩
  have h : δ*δ ≤ f z * f z := by
    simpa [← abs_mul, abs_of_nonneg (mul_self_nonneg (f z))] using
      mul_self_le_mul_self pos.le (away z hz)
  rw [Pi.mul_apply, Pi.mul_apply, max_eq_right h, ← mul_assoc,
    mul_inv_cancel₀ (d2.trans_le h).ne']

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
