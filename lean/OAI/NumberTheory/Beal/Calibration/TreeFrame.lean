module

public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

variable {A A' J J' : Type}

/-- A matrix, increments in depth and log-scale, residual length
certificates, and marker rebates. -/
structure Frame (K : Type) [Field K] [NumberField K] (A J : Type) where
  mat : Matrix A A (𝓞 K)
  h : A → ℝ
  /-- Column log-scales. In the full frame, twice packet widths. -/
  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J → Rebate K A

namespace Frame

variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')

/-- Purely algebraic/archimedean certificate. -/
structure Sound : Prop where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(x.lo σ * x.mat.map (fun w => σ w)) a b‖ ^ 2 * exp (2 * x.scale b) ≤
      exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, (x.reb j).Valid x.mat x.h

/-- A slot propagated through the other factor on a tensor step is
witnessed by tensoring with this "passive" rebate, active everywhere. -/
def passive (z : Slot K) : Rebate K A where
  slot := z
  active := .univ
  f := x.h
  F := 1
  C := x.mat
  D := x.mat⁻¹

def tensorReb (l : Rebate K A) (r : Rebate K A') : Rebate K (A × A') where
  slot := l.slot -- always the common slot
  active := l.active ×ˢ r.active
  f a := l.f a.1 + r.f a.2
  F := l.F ⊗ₖ r.F
  C := l.C ⊗ₖ r.C
  D := l.D ⊗ₖ r.D

/-- Tensor step, retaining the slot labels from both factors. -/
def tensor : Frame K (A × A') (J ⊕ J') where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (fun j => tensorReb (x.reb j) (y.passive (x.reb j).slot))
    (fun j => tensorReb (x.passive (y.reb j).slot) (y.reb j))

variable {x y}

private theorem valid_passive (hx : x.Sound) (z : Slot K) :
    (x.passive z).Valid x.mat x.h where
  factor := one_mul _
  inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.unit)
  active_C := fun _ _ _ _ => Finset.mem_univ _
  active_D := fun _ _ _ _ => Finset.mem_univ _
  tri := by
    intro a _ b h
    have : a = b := by simpa [passive, Matrix.one_apply] using h
    cases this; exact le_rfl

private theorem valid_tensorReb {l : Rebate K A} {r : Rebate K A'}
    (hl : l.Valid x.mat x.h) (hr : r.Valid y.mat y.h) :
    (tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h := by
  constructor
  · simp only [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  · simp only [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv,
      Matrix.one_kronecker_one]
  all_goals
    rintro ⟨a,a'⟩ ha ⟨b,b'⟩ hab
    simp only [tensorReb, Matrix.kronecker_apply, mul_ne_zero_iff] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  · exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  · exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  · exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)

theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : (x.tensor y).Sound where
  unit := by
    simp only [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, Matrix.kronecker_apply, hx.diag, hy.diag, mul_one]
  tri := by
    rintro σ ⟨a,a'⟩ ⟨b,b'⟩ h
    simp only [tensor, Matrix.kronecker_apply, mul_ne_zero_iff] at h ⊢
    rcases hx.tri _ _ _ h.1 with rfl | ⟨hlt,hle⟩ <;>
      rcases hy.tri _ _ _ h.2 with rfl | ⟨hlt',hle'⟩
    · exact .inl rfl
    · exact .inr ⟨by omega, add_le_add le_rfl hle'⟩
    · exact .inr ⟨by omega, add_le_add hle le_rfl⟩
    · exact .inr ⟨by omega, add_le_add hle hle'⟩
  total := by
    intro σ
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    · exact valid_tensorReb (hx.rebate j) (valid_passive hy _)
    · exact valid_tensorReb (valid_passive hx _) (hy.rebate j)
  norm_sq := by
    rintro σ ⟨a,a'⟩
    have hmap :
        (x.mat ⊗ₖ y.mat).map (fun w => σ w) =
        x.mat.map (fun w => σ w) ⊗ₖ y.mat.map (fun w => σ w) := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      simp
    simp only [tensor, hmap, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hx.norm_sq σ a) (hy.norm_sq σ a')
      (by positivity) (exp_pos _).le)
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable (x y)
variable [Fintype J] [Fintype J']

/-- Marker slots on a packet. -/
def slots (a : A) : Multiset (Slot K) :=
  ∑ j, if a ∈ (x.reb j).active then {(x.reb j).slot} else 0

theorem slots_tensor (a : A × A') :
    (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]

omit [Fintype A] in
theorem card_slots (a : A) :
    (x.slots a).card = ∑ j, if a ∈ (x.reb j).active then 1 else 0 := by
  simp [slots, Multiset.card_sum, apply_ite]

omit [Fintype A] in
theorem card_slots_le (a : A) :
    (x.slots a).card ≤ Fintype.card J := by
  rw [x.card_slots, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_filter_le ..

omit [Fintype A] in
theorem of_mem_slots {a : A} {z : Slot K} (hz : z ∈ x.slots a) :
    ∃ j, z = (x.reb j).slot := by
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  split at h
  · exact ⟨j, Multiset.mem_singleton.mp h⟩
  · simp at h

def row (top : ℝ) (a : A) : ℝ :=
  x.h a * (∑ σ, x.len σ a) +
  ∑ j, if a ∈ (x.reb j).active then
    2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0

/-- Per-row effective length after active slot correction. -/
def slope (a : A) : ℝ :=
  (∑ σ, x.len σ a) -
  ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0

def pred (top : ℝ) : ℝ := 𝔼 a, x.row top a

theorem row_tensor (top : ℝ) (a : A × A') :
    (x.tensor y).row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have l (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (f + y.h a.2)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * y.h a.2 := by
    split <;> ring
  have r (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (x.h a.1 + f)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * x.h a.1 := by
    split <;> ring
  simp only [l, r, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem pred_tensor [Nonempty A] (top : ℝ) :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      (∑ i, y.row top i)
      + (𝔼 a, x.slope a) * (∑ i, y.h i)
      + (𝔼 a, x.h a) * (∑ i, y.slope i) := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [row_tensor, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.expect_add_distrib]
  rw [Fintype.expect_const]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  ring

omit [Fintype A] in
theorem active_const (a : A) (c : ℝ) :
    (∑ j, if a ∈ (x.reb j).active then c else 0) = c * (x.slots a).card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp [mul_ite]

theorem mean_slope (hx : x.Sound) (B : ℝ)
    (hb : ∀ j, (x.reb j).slot.band.len = B) :
    (𝔼 a, x.slope a) = Module.finrank ℚ K * (𝔼 a, x.scale a)
      - 2 * B * (𝔼 a, ((x.slots a).card : ℝ)) := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  apply congrArg (· - _)
  rw [Finset.expect_sum_comm]
  have hm (σ) : (𝔼 a, x.len σ a) = 𝔼 a, x.scale a := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]

/-- Delete all marker slots. -/
def erase : Frame K A Empty :=
  { x with reb := Empty.elim }

omit [Fintype A] [Fintype J] in
@[simp] theorem slots_erase (a : A) : x.erase.slots a = 0 := by simp [slots]

omit [Fintype J] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := fun j => Empty.elim j

theorem pred_erase (top B H : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, (x.reb j).slot.band.len = B)
    (hh : ∀ j a, (x.reb j).f a ≤ H) :
    x.erase.pred top ≤ x.pred top -
      2 * B * (top - H) * (𝔼 a, ((x.slots a).card : ℝ)) := by
  rw [le_sub_iff_add_le, Finset.mul_expect]
  unfold pred
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  rw [← x.active_const, row, row]
  simp only [Fintype.sum_empty, add_zero, erase]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum ?_
  intro j _
  rw [hb]
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hh _ _) _) (by positivity)
  · exact le_rfl

/-- Scalar frame, to start the process. -/
def root (H w : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := w
  len _ _ := w
  lo _ := 1
  rank _ := 0
  reb := Empty.elim

theorem sound_root (H w : ℝ) : (root (K := K) H w).Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl (Subsingleton.elim ..)
  total _ := rfl
  norm_sq σ a := by
    cases a
    simp [root]
  rebate := fun j => Empty.elim j

theorem pred_root (top H w : ℝ) :
    (root (K := K) H w).pred top = H * (Module.finrank ℚ K * w) := by
  simp [pred, row, root, Embeddings.card]

end Frame

end OAI.NumberTheory.Beal.Calibration.Tree
