module

public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
/-! # Analytic track costs

For coarse bookkeeping within one track construction or concatenation.
Use integer powers of a budget H (≥2), typically H = L^u. The power
controls both inverse radius and sup norm. Other losses (e.g., adding
bounds, composing with a map of a compactum) are absorbed by increasing
the power. We don't try to minimize the increase.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks
open Metric Set

variable {H : ℝ} {a b : ℕ}

@[expose] def Big (H : ℝ) : Prop := 2 ≤ H

namespace Big
variable (h : Big H)
include h

lemma one : 1 ≤ H := one_le_two.trans h
lemma pos : 0 < H := zero_lt_one.trans_le h.one
lemma power (a : ℕ) : 0 < H ^ a := pow_pos h.pos a
lemma up (hab : a ≤ b) : H ^ a ≤ H ^ b := pow_le_pow_right₀ h.one hab
lemma down (hab : a ≤ b) : (H ^ b)⁻¹ ≤ (H ^ a)⁻¹ := inv_anti₀ (h.power _) (h.up hab)

lemma double (a : ℕ) : 2 * H ^ a ≤ H ^ (a + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h (h.power _).le

lemma sum (a b : ℕ) : H ^ a + H ^ b ≤ H ^ (max a b + 1) := by
  refine le_trans ?_ (h.double _)
  rw [two_mul]
  exact add_le_add (h.up (le_max_left ..)) (h.up (le_max_right ..))

private lemma ratio (a b : ℕ) :
    2 * H ^ a * (H ^ (a + a + 1 + b))⁻¹ / (H ^ a)⁻¹ ≤ (H ^ b)⁻¹ := by
  rw [div_inv_eq_mul, mul_right_comm _ _ (H ^ a), ← div_eq_mul_inv,
    ← one_div (H ^ b), div_le_div_iff₀ (h.power _) (h.power _), one_mul,
    pow_add, pow_succ', pow_add, mul_assoc 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (mul_pos (h.power _) (h.power _)).le) (h.power _).le

end Big

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Ctrl (H : ℝ) (a : ℕ) (f : E → F) (x : E) : Prop where
  big : Big H
  bound : ABound (H ^ a)⁻¹ f x (H ^ a)

namespace Ctrl
variable {f g : E → F} {x : E}

lemma one (h : Big H) (hf : ABound H⁻¹ f x H) : Ctrl H 1 f x :=
  ⟨h, by rwa [pow_one]⟩

private lemma shrink (h : Ctrl H a f x) (hab : a ≤ b) : ABound (H ^ b)⁻¹ f x (H ^ a) :=
  h.bound.shrink (h.big.down hab)

lemma relax (hf : Ctrl H a f x) (hab : a ≤ b) : Ctrl H b f x :=
  ⟨hf.big, (hf.shrink hab).mono (hf.big.up hab)⟩

lemma norm (hf : Ctrl H a f x) : ‖f x‖ ≤ H ^ a :=
  hf.bound.norm_le (inv_pos.mpr (hf.big.power _))

lemma continuous (hf : Ctrl H a f x) : ContinuousAt f x :=
  (hf.bound.analyticAt (inv_pos.mpr (hf.big.power _))).continuousAt

lemma neg (hf : Ctrl H a f x) : Ctrl H a (fun y => -f y) x :=
  ⟨hf.big, hf.bound.neg⟩

lemma const {c : F} (h : Big H) (hb : ‖c‖ ≤ H ^ a) : Ctrl H a (fun _ => c) x :=
  ⟨h, (ABound.const _).mono hb⟩

lemma add (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (max a b + 1) (fun y => f y + g y) x :=
  ⟨hf.big, ((hf.shrink (by omega)).add (hg.shrink (by omega))).mono (hf.big.sum _ _)⟩

lemma sub (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (max a b + 1) (fun y => f y - g y) x :=
  ⟨hf.big, ((hf.shrink (by omega)).sub (hg.shrink (by omega))).mono (hf.big.sum _ _)⟩

lemma pair {g : E → G} (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (max a b) (fun y => (f y, g y)) x :=
  ⟨hf.big, ((hf.relax (le_max_left _ b)).bound.prodMk
    (hg.relax (le_max_right a _)).bound).mono (max_le le_rfl le_rfl)⟩

lemma fst {f : E → F × G} (hf : Ctrl H a f x) : Ctrl H a (fun y => (f y).1) x :=
  ⟨hf.big, hf.bound.fst⟩

lemma snd {f : E → F × G} (hf : Ctrl H a f x) : Ctrl H a (fun y => (f y).2) x :=
  ⟨hf.big, hf.bound.snd⟩

lemma smul {f : E → ℝ} (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (a + b) (fun y => f y • g y) x :=
  ⟨hf.big, ((hf.shrink (Nat.le_add_right ..)).smul (hg.shrink (Nat.le_add_left ..))).mono
    (pow_add H a b).symm.le⟩

lemma mul {f g : E → ℝ} (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (a + b) (fun y => f y * g y) x :=
  hf.smul hg

lemma apply {f : E → F →L[ℝ] G} (hf : Ctrl H a f x) (hg : Ctrl H b g x) :
    Ctrl H (a + b + 1) (fun y => f y (g y)) x := by
  refine ⟨hf.big, ((hf.shrink (by omega)).clm_apply (hg.shrink (by omega))).mono ?_⟩
  rw [mul_assoc, ← pow_add]
  exact hf.big.double _

lemma variation (hf : Ctrl H a f x) (b : ℕ) :
    ABound (H ^ (a + a + 1 + b))⁻¹ (fun y => f y - f x) x (H ^ b)⁻¹ :=
  (hf.bound.variation (hf.big.down (by omega))).mono (hf.big.ratio ..)

lemma comp {g : F → G} (hg : Ctrl H b g (f x)) (hf : Ctrl H a f x) :
    Ctrl H (a + a + 1 + b) (fun y => g (f y)) x :=
  ⟨hf.big, (hg.bound.comp (hf.variation b) (inv_pos.mpr (hf.big.power _))).mono
    (hf.big.up (Nat.le_add_left ..))⟩

lemma maps (hf : Ctrl H a f x) (b : ℕ) :
    MapsTo f (ball x (H ^ (a + a + 1 + b))⁻¹) (ball (f x) (H ^ b)⁻¹) := by
  intro y hy
  rw [mem_ball, dist_eq_norm]
  refine ((hf.variation b).schwarz (sub_self _) hy).trans_lt ?_
  exact (div_lt_iff₀ (inv_pos.mpr (hf.big.power _))).mpr
    (mul_lt_mul_of_pos_left hy (inv_pos.mpr (hf.big.power _)))

lemma identity (h : Big H) (hx : ‖x‖ ≤ H ^ a) :
    Ctrl H (a + 1) (fun y => y) x := by
  refine ⟨h, ABound.id.mono ?_⟩
  refine le_trans ?_ (show H ^ a + H ^ 0 ≤ _ by simpa using h.sum a 0)
  exact add_le_add hx ((h.down (Nat.zero_le _)).trans (by rw [pow_zero, inv_one]))

end Ctrl

open Filter

lemma big : ∀ᶠ H in atTop, Big H := eventually_ge_atTop 2

lemma ctrl_compact [CompleteSpace F] {f : E → F} {K : Set E}
    (hc : IsCompact K) (ha : AnalyticOnNhd ℝ f K) :
    ∀ᶠ H : ℝ in atTop, ∀ x ∈ K, Ctrl H 1 f x := by
  obtain ⟨r, hr, M, _, h⟩ := exists_aBound_compact ha hc
  refine (big.and ((eventually_ge_atTop r⁻¹).and (eventually_ge_atTop M))).mono ?_
  rintro H ⟨hb, h1, h2⟩ x hx
  have e := inv_anti₀ (inv_pos.mpr hr) h1
  rw [inv_inv] at e
  exact Ctrl.one hb (((h x hx).shrink e).mono h2)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks
