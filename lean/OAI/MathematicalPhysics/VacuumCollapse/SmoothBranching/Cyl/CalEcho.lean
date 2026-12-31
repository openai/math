module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cylinder

We work on the punctured space (of dimension four), with global Cartesian
coordinates. Translation on the cylinder is simultaneous dilation of all
coordinates; for convenience in microlocal analysis, periods are measured
in dyadic steps. An echo-invariant metric here means one whose *coefficients*
in the Cartesian frame are invariant, so its pullback gains the square of
the dilation.

See manuscript Za3, Xa1.1 and the cited cylinder conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Topology ContDiff

/-- Domain of the two-chamber models, in physical coordinates. -/
def X : Set (V 4) := {0}ᶜ

@[simp] theorem mem_X {x : V 4} : x ∈ X ↔ x ≠ 0 := Iff.rfl
theorem isOpen_X : IsOpen X := isClosed_singleton.isOpen_compl

variable {n : ℕ} {x : V n} {α β : Type*}

/-- Logarithmic scale. -/
def ell (x : V n) : ℝ := Real.log (rad x)

/-- Dyadic translation, positive direction expanding. -/
def dy (k : ℤ) (x : V n) : V n := (2 ^ k : ℝ) • x

/-- Shift in log-scale. -/
def shift (k : ℤ) : ℝ := k * Real.log 2

/-- Echo invariance of components in physical frame (weight zero). -/
def Echo (p : ℕ) (f : V n → α) : Prop := ∀ x, f (dy p x) = f x

/-! ## Dilations -/

theorem contDiff_dy (k : ℤ) {m : ℕ∞ω} : ContDiff ℝ m (dy (n := n) k) :=
  by unfold dy; fun_prop

@[simp] theorem dy_zero (x : V n) : dy 0 x = x := by simp [dy]

theorem dy_add (k l : ℤ) (x : V n) : dy (k + l) x = dy k (dy l x) := by
  unfold dy
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_smul]

@[simp] theorem dy_neg_dy (k : ℤ) (x : V n) : dy (-k) (dy k x) = x := by
  rw [← dy_add, neg_add_cancel, dy_zero]

@[simp] theorem dy_dy_neg (k : ℤ) (x : V n) : dy k (dy (-k) x) = x := by
  rw [← dy_add, add_neg_cancel, dy_zero]

@[simp] theorem dy_of_zero (k : ℤ) : dy k (0 : V n) = 0 := smul_zero _

@[simp] theorem dy_eq_zero (k : ℤ) : dy k x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← dy_neg_dy k x, h, dy_of_zero]
  · rintro rfl
    rw [dy_of_zero]

theorem rad_dy (k : ℤ) (x : V n) : rad (dy k x) = 2 ^ k * rad x := by
  rw [dy, rad_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]

@[simp] theorem dir_dy (k : ℤ) (x : V n) : dir (dy k x) = dir x :=
  dir_smul (by positivity : (0 : ℝ) < 2 ^ k) x

/-! ## Scale -/

@[simp] theorem exp_shift (k : ℤ) : Real.exp (shift k) = 2 ^ k := by
  rw [shift, ← Real.log_zpow]
  exact Real.exp_log (by positivity)

@[simp] theorem shift_zero : shift 0 = 0 := by simp [shift]

theorem shift_add (k l : ℤ) : shift (k + l) = shift k + shift l := by
  simp only [shift, Int.cast_add, add_mul]

@[simp] theorem shift_neg (k : ℤ) : shift (-k) = -shift k := by simp [shift]

theorem shift_mul (k l : ℤ) : shift (k * l) = k * shift l := by
  simp only [shift, Int.cast_mul, mul_assoc]

theorem shift_pos {k : ℤ} (hk : 0 < k) : 0 < shift k :=
  mul_pos (Int.cast_pos.mpr hk) (Real.log_pos (by norm_num))

theorem contDiffAt_ell {m : ℕ∞ω} (hx : x ≠ 0) : ContDiffAt ℝ m ell x :=
  (contDiffAt_rad hx).log (rad_eq_zero.not.mpr hx)

theorem exp_ell (hx : x ≠ 0) : Real.exp (ell x) = rad x :=
  Real.exp_log (rad_pos_iff.mpr hx)

theorem ell_dy (hx : x ≠ 0) (k : ℤ) : ell (dy k x) = ell x + shift k := by
  apply Real.exp_injective
  rw [exp_ell ((dy_eq_zero k).not.mpr hx), rad_dy, Real.exp_add, exp_ell hx, exp_shift,
    mul_comm]

/-- A compact scale interval. -/
def band (a b : ℝ) : Set (V n) := {x | x ≠ 0 ∧ ell x ∈ Icc a b}

theorem band_subset_X (a b : ℝ) : band a b ⊆ X := fun _ h => h.1

theorem mem_band {a b : ℝ} : x ∈ band a b ↔ x ≠ 0 ∧ ell x ∈ Icc a b :=
  Iff.rfl

theorem mem_band_iff {a b : ℝ} : x ∈ band a b ↔ rad x ∈ Icc (Real.exp a) (Real.exp b) := by
  by_cases hx : x = 0
  · subst x
    simp [mem_band, (Real.exp_pos a).not_ge]
  rw [mem_band, and_iff_right hx, ← exp_ell hx]
  simp

theorem isCompact_band (a b : ℝ) : IsCompact (band (n := n) a b) := by
  refine (isCompact_rad_le (Real.exp b)).of_isClosed_subset ?_ ?_
  · rw [show band a b = rad ⁻¹' Icc (Real.exp a) (Real.exp b) by
      ext x
      exact mem_band_iff]
    exact isClosed_Icc.preimage continuous_rad
  · exact fun _ h => (mem_band_iff.mp h).2

theorem exists_dy_mem_band (hx : x ≠ 0) (a : ℝ) {k : ℤ} (hk : 0 < k) :
    ∃ m : ℤ, dy (m * k) x ∈ band a (a + shift k) := by
  obtain ⟨m, h⟩ := (existsUnique_add_zsmul_mem_Ico (shift_pos hk) (ell x) a).exists
  refine ⟨m, (dy_eq_zero _).not.mpr hx, ?_⟩
  rw [ell_dy hx, shift_mul, ← zsmul_eq_mul]
  exact Ico_subset_Icc_self h

/-! ## Repetition -/

variable {p : ℕ} {f : V n → α}

theorem Echo.neg (h : Echo p f) (x : V n) : f (dy (-p) x) = f x := by
  have e := (h (dy (-p) x)).symm
  rwa [dy_dy_neg] at e

theorem Echo.int_mul (h : Echo p f) (k : ℤ) (x : V n) : f (dy (k * p) x) = f x := by
  induction k using Int.induction_on with
  | zero => rw [zero_mul, dy_zero]
  | succ i ih => rw [add_mul, one_mul, add_comm, dy_add, h, ih]
  | pred i ih => rw [sub_mul, one_mul, sub_eq_add_neg, add_comm, dy_add, h.neg, ih]

theorem Echo.mul (h : Echo p f) (k : ℕ) : Echo (k * p) f := by
  intro x
  rw [Nat.cast_mul]
  exact h.int_mul k x

theorem Echo.of_dvd (h : Echo p f) {q : ℕ} (hq : p ∣ q) : Echo q f := by
  obtain ⟨k, rfl⟩ := hq
  rw [Nat.mul_comm]
  exact h.mul k

theorem Echo.post (h : Echo p f) (g : α → β) : Echo p (fun x => g (f x)) :=
  fun x => congrArg g (h x)

theorem Echo.prodMk {g : V n → β} (hf : Echo p f) (hg : Echo p g) :
    Echo p (fun x => (f x, g x)) :=
  fun x => Prod.ext (hf x) (hg x)

theorem Echo.congr {g : V n → α} (hf : Echo p f) (h : ∀ x ≠ 0, f x = g x) : Echo p g := by
  intro x
  by_cases hx : x = 0
  · rw [hx, dy_of_zero]
  rw [← h _ ((dy_eq_zero _).not.mpr hx), hf, h _ hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
