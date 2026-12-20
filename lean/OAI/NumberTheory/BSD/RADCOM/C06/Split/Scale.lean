module
public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Comparison across a sequence at a fixed positive scale
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology NNReal

/-- A sequence of positive scales. -/
structure Scale where
  mass : ℕ → ℝ≥0
  pos (n) : 0 < mass n

namespace Scale
variable (p : Scale)

/-- Asymptotic comparison up to errors negligible at the scale. -/
def Pre (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ g n + ε * p.mass n

def mul (c : ℝ) (n : ℕ) : ℝ := c * p.mass n

theorem mass_pos (n : ℕ) : 0 < (p.mass n : ℝ) := NNReal.coe_pos.mpr (p.pos n)

variable {p} {f g h : ℕ → ℝ}

theorem Pre.of_le (h : f ≤ g) : p.Pre f g :=
  fun _ he => .of_forall fun n => (h n).trans
    (le_add_of_nonneg_right (mul_nonneg he.le (p.mass_pos n).le))

@[refl] theorem Pre.refl (p : Scale) (f : ℕ → ℝ) : p.Pre f f := .of_le le_rfl

theorem Pre.trans (h₁ : p.Pre f g) (h₂ : p.Pre g h) : p.Pre f h := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he), h₂ _ (half_pos he)] with n h₁ h₂
  linarith

theorem Pre.trans_of_le (h₁ : p.Pre f g) (h₂ : g ≤ h) : p.Pre f h := h₁.trans (.of_le h₂)

theorem Pre.of_le_trans (h₂ : p.Pre g h) (h₁ : f ≤ g) : p.Pre f h := Pre.trans (.of_le h₁) h₂

theorem Pre.of_sub_le {a b : ℕ → ℝ} (h : p.Pre a b)
    (hle : ∀ n, f n - g n ≤ a n - b n) : p.Pre f g := by
  intro ε he
  filter_upwards [h ε he] with n hn
  linarith [hle n]

theorem Pre.add {a b : ℕ → ℝ} (h : p.Pre f g) (h' : p.Pre a b) :
    p.Pre (fun n => f n + a n) (fun n => g n + b n) := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with n h₁ h₂
  linarith

theorem Pre.add_err {a : ℕ → ℝ} (h : p.Pre f g) (h' : p.Pre a (fun _ => 0)) :
    p.Pre (fun n => f n + a n) g := by simpa only [add_zero] using h.add h'

theorem Pre.const_mul (h : p.Pre f g) {c : ℝ} (hc : 0 ≤ c) :
    p.Pre (fun n => c * f n) (fun n => c * g n) := by
  rcases hc.eq_or_lt with rfl|hc
  · simp only [zero_mul]; rfl
  intro ε he
  filter_upwards [h _ (div_pos he hc)] with n hn
  refine (mul_le_mul_of_nonneg_left hn hc.le).trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc.ne']

theorem Pre.const_mul_zero (h : p.Pre f (fun _ => 0)) {c : ℝ} (hc : 0 ≤ c) :
    p.Pre (fun n => c * f n) (fun _ => 0) := by simpa only [mul_zero] using h.const_mul hc

theorem Pre.of_const_mul_zero {c : ℝ} (hc : 0 < c)
    (h : p.Pre (fun n => c * f n) (fun _ => 0)) : p.Pre f (fun _ => 0) := by
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.const_mul_zero (inv_nonneg.mpr hc.le)

theorem Pre.of_forall_add
    (h : ∀ ε : ℝ, 0 < ε → p.Pre f (fun n => g n + ε * p.mass n)) : p.Pre f g := by
  intro ε he
  filter_upwards [h _ (half_pos he) _ (half_pos he)] with n hn
  linarith

theorem Pre.of_forall_pos (h : ∀ ε : ℝ, 0 < ε → p.Pre f (p.mul ε)) :
    p.Pre f (fun _ => 0) := by
  refine of_forall_add fun ε hε => ?_
  simp only [zero_add]
  exact h ε hε

theorem pre_mul_iff {a b : ℝ} : p.Pre (p.mul a) (p.mul b) ↔ a ≤ b := by
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := (h ε hε).exists
    exact (mul_le_mul_iff_left₀ (p.mass_pos n)).mp (by rw [add_mul]; exact hn)
  · exact fun h => .of_le (fun n => mul_le_mul_of_nonneg_right h (p.mass_pos n).le)

variable {L : Type*} [ValLat L]

def Below (p : Scale) (x y : ℕ → L) : Prop :=
  p.Pre (fun n => gap (x n) (y n)) (fun _ => 0)

def Near (p : Scale) (x y : ℕ → L) : Prop :=
  p.Below x y ∧ p.Below y x

variable {x y z x' y' : ℕ → L}

namespace Below

theorem gap_pre (h : p.Below x y) : p.Pre (fun n => gap (x n) (y n)) (fun _ => 0) := h

theorem len_pre (h : p.Below x y) : p.Pre (fun n => len (x n)) (fun n => len (y n)) :=
  h.gap_pre.of_sub_le (fun n => by rw [sub_zero]; exact sub_le_gap _ _)

theorem of_le (h : x ≤ y) : p.Below x y :=
  Pre.of_le (fun n => (gap_of_le (h n)).le)

@[refl] theorem refl (p : Scale) (x : ℕ → L) : p.Below x x := .of_le le_rfl

theorem trans (h : p.Below x y) (g : p.Below y z) : p.Below x z :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_triangle _ _ _)

theorem trans_of_le (h : p.Below x y) (g : y ≤ z) : p.Below x z := h.trans (.of_le g)

theorem of_le_trans (g : p.Below y z) (h : x ≤ y) : p.Below x z := trans (.of_le h) g

theorem inf (h : p.Below x x') (g : p.Below y y') : p.Below (x ⊓ y) (x' ⊓ y') :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_inf_le _ _ _ _)

theorem sup (h : p.Below x x') (g : p.Below y y') : p.Below (x ⊔ y) (x' ⊔ y') :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_sup_le _ _ _ _)

theorem below_inf (h : p.Below x y) (g : p.Below x z) : p.Below x (y ⊓ z) := by
  simpa only [inf_idem] using h.inf g

theorem sup_below (h : p.Below x z) (g : p.Below y z) : p.Below (x ⊔ y) z := by
  simpa only [sup_idem] using h.sup g

end Below

namespace Near

@[refl] theorem refl (p : Scale) (x : ℕ → L) : p.Near x x := ⟨.refl _ _, .refl _ _⟩
@[symm] theorem symm (h : p.Near x y) : p.Near y x := ⟨h.2, h.1⟩
theorem trans (h : p.Near x y) (g : p.Near y z) : p.Near x z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem inf (h : p.Near x x') (g : p.Near y y') : p.Near (x ⊓ y) (x' ⊓ y') :=
  ⟨h.1.inf g.1, h.2.inf g.2⟩

theorem sup (h : p.Near x x') (g : p.Near y y') : p.Near (x ⊔ y) (x' ⊔ y') :=
  ⟨h.1.sup g.1, h.2.sup g.2⟩

theorem d1_pre (h : p.Near x y) : p.Pre (fun n => d1 (x n) (y n)) (fun _ => 0) :=
  h.1.gap_pre.add_err h.2.gap_pre

theorem of_d1_pre (h : p.Pre (fun n => d1 (x n) (y n)) (fun _ => 0)) : p.Near x y :=
  ⟨h.of_le_trans (fun _ => gap_le_d1 _ _),
   h.of_le_trans (fun _ => (gap_le_d1 _ _).trans_eq (d1_comm _ _))⟩

theorem of_lipschitz {M : Type*} [ValLat M] {u v : ℕ → M} (h : p.Near x y)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ n, d1 (u n) (v n) ≤ C * d1 (x n) (y n)) : p.Near u v :=
  of_d1_pre ((h.d1_pre.const_mul_zero hC).of_le_trans hle)

end Near
end Scale
end OAI.NumberTheory.BSD.RADCOM.Split
