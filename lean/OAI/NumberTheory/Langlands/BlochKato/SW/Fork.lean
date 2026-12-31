module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A two-ray fork with perspective

Numerics of a thermal target and of a relay tilt. `low` is the orientation,
true for the vertical axis and vicinity (negative pitch); false for
horizontal. Ray lengths and temperatures in the fork presentation are
oriented, i.e., in the high case they are obtained by perspective over
the actual ray lengths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

structure Fork where
  low : Bool
  s : ℝ
  y : ℝ
  M : ℝ
  N : ℝ
  spos : 0 < s
  ylarger : s < y
  Mpos : 0 < M
  Npos : 0 < N

namespace Fork

variable (f : Fork)

/-- Vertex lengths. -/
def z (i : Bool) := if i then f.y else f.s

/-- Target depths. -/
def D (i : Bool) := if i then f.y * f.N else f.s * f.M

def mul (x : ℝ) := if f.low then 1 else x
def flip (x : ℝ) := if f.low then x else x⁻¹

/-- Wrap a true depth function as oriented. Involutive in positive range. -/
def wrap (h : ℝ → ℝ) (x : ℝ) := f.mul x * h (f.flip x)

/-- True rays. -/
def ray (i : Bool) := f.flip (f.z i)

def target (i : Bool) := f.D i / f.mul (f.z i)

/-- Through pivot. -/
def Early (x : ℝ) := f.flip x ≤ f.y

/-- Standard shift shape giving oriented unit shift at `i`. -/
def hat (i : Bool) (x : ℝ) :=
  f.mul (f.z i) / f.z i * min (f.ray i) x

def δ := f.s * (f.M - f.N) / (1 - f.s / f.y)

/-- Relay shift shape, in true depth units on true rays. -/
def lift (x : ℝ) := f.δ * (f.hat false x - f.hat true x)

lemma ypos : 0 < f.y := f.spos.trans f.ylarger
lemma z_pos (i : Bool) : 0 < f.z i := by cases i; exact f.spos; exact f.ypos
lemma D_pos (i : Bool) : 0 < f.D i := by
  cases i; exact mul_pos f.spos f.Mpos; exact mul_pos f.ypos f.Npos
lemma mul_pos_of {x : ℝ} (hx : 0 < x) : 0 < f.mul x := by unfold mul; split <;> positivity
lemma flip_pos {x : ℝ} (hx : 0 < x) : 0 < f.flip x := by unfold flip; split <;> positivity
lemma ray_pos (i : Bool) : 0 < f.ray i := f.flip_pos (f.z_pos i)
lemma target_pos (i : Bool) : 0 < f.target i :=
  div_pos (f.D_pos i) (f.mul_pos_of (f.z_pos i))

lemma flip_flip (x : ℝ) : f.flip (f.flip x) = x := by simp [flip]; split <;> simp
lemma wrap_wrap (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : f.wrap (f.wrap h) x = h x := by
  simp only [wrap, flip_flip]
  unfold flip mul
  split
  · simp
  · rw [mul_inv_cancel_left₀ hx.ne']

lemma early_ray (i : Bool) : f.Early (f.ray i) := by
  rw [Early, ray, flip_flip]
  cases i
  · exact f.ylarger.le
  · exact le_rfl

/-- Tents transform. -/
lemma min_flip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f.mul x * f.mul y * min (f.flip x) (f.flip y) = min x y := by
  unfold flip mul
  split
  · simp
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_right ((inv_le_inv₀ hy hx).mpr h)]; field_simp
  · rw [min_eq_right h, min_eq_left ((inv_le_inv₀ hx hy).mpr h)]; field_simp

lemma wrap_hat (i : Bool) {x : ℝ} (hx : 0 < x) :
    f.wrap (f.hat i) x = min (f.z i) x / f.z i := by
  rw [wrap, hat, ray, ← f.min_flip (f.z_pos i) hx]
  ring

lemma wrap_lift {x : ℝ} (hx : 0 < x) :
    f.wrap f.lift x = f.δ * (min f.s x / f.s - min f.y x / f.y) := by
  change _ = _ * (min (f.z false) x / (f.z false) - min (f.z true) x / (f.z true))
  rw [← f.wrap_hat false hx, ← f.wrap_hat true hx]
  simp only [wrap, lift]
  ring

lemma one_sub_pos : 0 < 1 - f.s / f.y :=
  sub_pos.mpr ((div_lt_one f.ypos).mpr f.ylarger)

lemma wrap_lift_s : f.wrap f.lift f.s = f.s * (f.M - f.N) := by
  rw [f.wrap_lift f.spos, min_self, min_eq_right f.ylarger.le, div_self f.spos.ne',
    δ, div_mul_cancel₀ _ f.one_sub_pos.ne']

lemma lift_zero {x : ℝ} (hx : 0 < x) (hy : f.y ≤ f.flip x) : f.lift x = 0 := by
  rw [← f.wrap_wrap f.lift hx, wrap, f.wrap_lift (f.flip_pos hx),
    min_eq_left (f.ylarger.le.trans hy), min_eq_left hy, div_self f.spos.ne',
    div_self f.ypos.ne', sub_self, mul_zero, mul_zero]

private lemma coeff_nonneg (s y x : ℝ) (hs : 0 < s) (hy : s ≤ y) (hx : 0 < x) :
    0 ≤ min s x / s - min y x / y := by
  apply sub_nonneg.mpr
  rcases le_total s x with h|h
  · rw [min_eq_left h, div_self hs.ne']
    exact (div_le_one (hs.trans_le hy)).mpr (min_le_left ..)
  · rw [min_eq_right h, min_eq_right (h.trans hy)]
    exact div_le_div_of_nonneg_left hx.le hs hy

lemma lift_sign :
    (∀ x, 0 < x → 0 ≤ f.lift x) ∨ (∀ x, 0 < x → f.lift x ≤ 0) := by
  rcases le_total 0 f.δ with h|h
  · left; intro x hx
    rw [← f.wrap_wrap f.lift hx, wrap, f.wrap_lift (f.flip_pos hx)]
    exact mul_nonneg (f.mul_pos_of hx).le (mul_nonneg h
      (coeff_nonneg _ _ _ f.spos f.ylarger.le (f.flip_pos hx)))
  · right; intro x hx
    rw [← f.wrap_wrap f.lift hx, wrap, f.wrap_lift (f.flip_pos hx)]
    exact mul_nonpos_of_nonneg_of_nonpos (f.mul_pos_of hx).le
      (mul_nonpos_of_nonpos_of_nonneg h
        (coeff_nonneg _ _ _ f.spos f.ylarger.le (f.flip_pos hx)))

lemma relay_nonneg {x : ℝ} (hx : 0 < x) (hy : x ≤ f.y) :
    0 ≤ x * f.N + f.wrap f.lift x := by
  let c := min f.s x / f.s - min f.y x / f.y
  let k := f.s * c / (1 - f.s / f.y)
  have hk : 0 ≤ k := div_nonneg
    (mul_nonneg f.spos.le (coeff_nonneg _ _ _ f.spos f.ylarger.le hx)) f.one_sub_pos.le
  have kx : k ≤ x := by
    apply (div_le_iff₀ f.one_sub_pos).mpr
    rw [show c = min f.s x / f.s - x / f.y from by simp [c, min_eq_right hy]]
    rw [mul_sub, mul_div_cancel₀ _ f.spos.ne']
    linear_combination min_le_right f.s x
  rw [f.wrap_lift hx]
  calc
    _ ≤ k * f.M + (x - k) * f.N := add_nonneg (mul_nonneg hk f.Mpos.le)
      (mul_nonneg (sub_nonneg.mpr kx) f.Npos.le)
    _ = _ := by dsimp [k, c, δ]; ring

def ShiftOK (g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 ≤ g x) ∧
    ∀ x y, 0 < x → 0 < y → g y * min y x ≤ g x * y

lemma ShiftOK.zero : ShiftOK 0 := by simp [ShiftOK]

lemma ShiftOK.h : ShiftOK (fun _ => 1) := by simp [ShiftOK]

lemma ShiftOK.v : ShiftOK id := by
  refine ⟨fun x hx => hx.le, fun x y _ hy => ?_⟩
  simp only [id_eq]
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) hy.le

lemma ShiftOK.scale {g} (h : ShiftOK g) {a : ℝ} (ha : 0 ≤ a) :
    ShiftOK (fun x => g x * a) := by
  refine ⟨fun x hx => mul_nonneg (h.1 x hx) ha, fun x y hx hy => ?_⟩
  linear_combination a * h.2 x y hx hy

lemma ShiftOK.min {g h} (a : ShiftOK g) (b : ShiftOK h) :
    ShiftOK (fun x => min (g x) (h x)) := by
  refine ⟨fun x hx => le_min (a.1 x hx) (b.1 x hx), fun x y hx hy => ?_⟩
  rw [min_mul_of_nonneg _ _ hy.le, min_mul_of_nonneg _ _ (le_min hy.le hx.le)]
  exact min_le_min (a.2 x y hx hy) (b.2 x y hx hy)

def Linear (g : ℝ → ℝ) : Prop :=
  ∃ c, ∀ x, 0 < x → x ≤ f.y → f.wrap g x = x * c

lemma Linear.scale {f : Fork} {g} (h : f.Linear g) (a : ℝ) :
    f.Linear (fun x => g x * a) := by
  obtain ⟨c, h⟩ := h
  exact ⟨c*a, fun x hx hy => by rw [wrap, ← mul_assoc, ← wrap, h x hx hy, mul_assoc]⟩

/-- Oriented diagonal surcharge and schedule. -/
def bump (i : Bool) (g : ℝ → ℝ) := f.D i - f.wrap g (f.z i)
def raised (i : Bool) (g : ℝ → ℝ) (x : ℝ) := g x + f.bump i g * f.hat i x

lemma raised_hit (i : Bool) (g : ℝ → ℝ) :
    f.raised i g (f.ray i) = f.target i := by
  rw [target, eq_div_iff (f.mul_pos_of (f.z_pos i)).ne']
  have h := f.wrap_hat i (f.z_pos i)
  rw [min_self, div_self (f.z_pos i).ne', wrap] at h
  rw [raised, ray, bump, wrap]
  linear_combination (f.D i - f.mul (f.z i) * g (f.flip (f.z i))) * h

lemma raised_nonneg (i : Bool) {g : ℝ → ℝ} (hg : ShiftOK g)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ f.raised i g x := by
  let y := f.ray i
  have hy : 0 < y := f.ray_pos i
  apply nonneg_of_mul_nonneg_left _ hy
  calc
    0 ≤ g x * y - g y * min y x + f.raised i g y * min y x := by
      rw [f.raised_hit]
      exact add_nonneg (sub_nonneg.mpr (hg.2 x y hx hy))
        (mul_nonneg (f.target_pos i).le (le_min hy.le hx.le))
    _ = f.raised i g x * y := by simp only [y, raised, hat, min_self]; ring

lemma wrap_raised_linear {g : ℝ → ℝ} (hg : f.Linear g)
    {x : ℝ} (hx : 0 < x) (hy : x ≤ f.y) :
    f.wrap (f.raised true g) x = x * f.N := by
  obtain ⟨c, h⟩ := hg
  calc
    _ = f.wrap g x + (f.y * f.N - f.wrap g f.y) * f.wrap (f.hat true) x := by
      simp [wrap, raised, bump, D, z]
      ring
    _ = x * f.N := by
      rw [h x hx hy, h f.y f.ypos le_rfl, f.wrap_hat _ hx,
        show f.z true = f.y from rfl, min_eq_right hy]
      have := f.ypos
      field_simp
      ring

end Fork

/-- Hit and relay instructions for a type of players. -/
structure Hammer (P : Type) where
  f : Fork
  hit : P → Bool
  a : P
  c : P
  ne : a ≠ c
  astop : hit a = true
  cstop : hit c = true

end OAI.NumberTheory.Langlands.BlochKato.SW
