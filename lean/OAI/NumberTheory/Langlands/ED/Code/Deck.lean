module

public import OAI.NumberTheory.Langlands.ED.Code.Phases
public import OAI.NumberTheory.Langlands.ED.Code.Vector

/-!
# Deck multiplier calculus in several variables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow

variable {m n : Type} [Phases]

/-- Vector phase pairing. -/
def pairing [Fintype n] (x y : n → P) : K0 :=
  ∏ i, phase (x i) (y i)

/-- The parity multiplier on periods. We split into the real and
imaginary coordinate lattices; the formula is intrinsic for integral
changes of variables on the index. Floors simply read the integers
when the argument is a vector of periods. -/
def parity [Fintype n] (B : Matrix n n ℤ) (l : n → P) : K0 :=
  let a : n → ℤ := fun i => ⌊(l i).re⌋
  let b : n → ℤ := fun i => ⌊(l i).im⌋
  delta 1 ^ deg B a * delta GaussRat.I ^ deg B b *
    phase 1 GaussRat.I ^ (a ⬝ᵥ B *ᵥ b)

/-- Multiplier when moving `x` by periods `l`, for width `B` and twist `u`. -/
def deck [Fintype n] (B : Matrix n n ℤ) (u l x : n → P) : K0 :=
  parity B l * pairing l (mp B *ᵥ x + u)

section

variable [Fintype n] [PhaseLaws]

lemma pairing_ne (x y : n → P) : pairing x y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne _ _

lemma pairing_swap (x y : n → P) : pairing x y = (pairing y x)⁻¹ := by
  rw [pairing, pairing, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl (fun _ _ => phase_swap ..)

@[simp] lemma pairing_self (x : n → P) : pairing x x = 1 := by simp [pairing]

lemma pairing_add_left (x y z : n → P) :
    pairing (x+y) z = pairing x z * pairing y z := by
  simp [pairing, phase_add_left, Finset.prod_mul_distrib]

@[simp] lemma pairing_zero_left (z : n → P) : pairing 0 z = 1 := by
  simp [pairing]

@[simp] lemma pairing_neg_left (x z : n → P) : pairing (-x) z = (pairing x z)⁻¹ := by
  simp [pairing]

lemma pairing_sub_left (x y z : n → P) :
    pairing (x-y) z = pairing x z / pairing y z := by
  rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, div_eq_mul_inv]

lemma pairing_single_left [DecidableEq n] (i : n) (x : P) (z : n → P) :
    pairing (Pi.single i x) z = phase x (z i) := by
  rw [pairing, Finset.prod_eq_single i] <;> simp +contextual

lemma pairing_add_right (x y z : n → P) :
    pairing z (x+y) = pairing z x * pairing z y := by
  simp [pairing, phase_add_right, Finset.prod_mul_distrib]

@[simp] lemma pairing_zero_right (z : n → P) : pairing z 0 = 1 := by
  simp [pairing]

@[simp] lemma pairing_neg_right (x z : n → P) : pairing z (-x) = (pairing z x)⁻¹ := by
  simp [pairing]

lemma pairing_sub_right (x y z : n → P) :
    pairing z (x-y) = pairing z x / pairing z y := by
  rw [sub_eq_add_neg, pairing_add_right, pairing_neg_right, div_eq_mul_inv]

lemma pairing_single_right [DecidableEq n] (i : n) (x : P) (z : n → P) :
    pairing z (Pi.single i x) = phase (z i) x := by
  rw [pairing, Finset.prod_eq_single i] <;> simp +contextual

lemma pairing_mulVec [Fintype m] (A : Matrix m n P) (x : n → P) (y : m → P) :
    pairing (A *ᵥ x) y = pairing x (Aᴴ *ᵥ y) := by
  unfold pairing mulVec dotProduct
  simp_rw [phase_sum_left, phase_sum_right]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => phase_balanced ..))

lemma pairing_mp_mulVec [Fintype m] (B : Matrix m n ℤ) (x : n → P) (y : m → P) :
    pairing (mp B *ᵥ x) y = pairing x ((mp B)ᵀ *ᵥ y) := by
  rw [pairing_mulVec, show (mp B)ᴴ = (mp B)ᵀ by ext i j : 1; simp]

lemma pairing_self_mulVec {A : Matrix n n P} (h : A.IsHermitian) (x : n → P) :
    pairing x (A *ᵥ x) = 1 := by
  obtain ⟨y,rfl⟩ : ∃ y, x = y + y :=
    ⟨(2⁻¹ : P) • x, by rw [← add_smul]; norm_num⟩
  have h₁ : pairing y (A *ᵥ y) * pairing y (A *ᵥ y) = 1 := by
    nth_rw 1 [pairing_swap]
    rw [pairing_mulVec, h.eq, inv_mul_cancel₀ (pairing_ne _ _)]
  rw [mulVec_add, pairing_add_left, pairing_add_right, h₁, one_mul]

lemma pairing_smul_vp_left (s : P) (p : n → ℤ) (y : n → P) :
    pairing (s • vp p) y = phase s (vp p ⬝ᵥ y) := by
  rw [dotProduct, phase_sum_right]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm s, phase_balanced, vp_apply, star_intCast]

lemma pairing_smul_vp_right (y : n → P) (s : P) (p : n → ℤ) :
    pairing y (s • vp p) = phase (vp p ⬝ᵥ y) s := by
  rw [pairing_swap, pairing_smul_vp_left, ← phase_swap]

lemma pairing_smul_vp (s t : P) (p q : n → ℤ) :
    pairing (s • vp p) (t • vp q) = phase s t ^ (p ⬝ᵥ q) := by
  rw [pairing_smul_vp_left, dotProduct_smul, ← cast_dot, smul_eq_mul, mul_comm t,
    ← zsmul_eq_mul, phase_zsmul_right]

lemma pairing_periods_symm {l k : n → P} (hl : Periods l) (hk : Periods k) :
    pairing l k = pairing k l :=
  Finset.prod_congr rfl (fun i _ => phase_period_symm (hl i) (hk i))

lemma pairing_periods_sq {l k : n → P} (hl : Periods l) (hk : Periods k) :
    pairing l k ^ 2 = 1 := by
  rw [sq]
  nth_rw 1 [pairing_swap]
  rw [pairing_periods_symm hk hl, inv_mul_cancel₀ (pairing_ne _ _)]

lemma parity_ne (B : Matrix n n ℤ) (l : n → P) :
    parity B l ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (delta_ne _)) (zpow_ne_zero _ (delta_ne _)))
    (zpow_ne_zero _ (phase_ne _ _))

omit [Phases] [PhaseLaws] in
lemma period_I : Period GaussRat.I :=
  (period_iff _).mpr ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩

lemma parity_sq (B : Matrix n n ℤ) (l : n → P) :
    parity B l ^ 2 = 1 := by
  have h (x : K0) (i : ℤ) : (x ^ i)^2 = (x^2)^i := by rw [sq, ← mul_zpow, ← sq]
  simp [parity, mul_pow, h, phase_period_sq period_one period_I]

lemma parity_mul (B C : Matrix n n ℤ) (l : n → P) :
    parity (B+C) l = parity B l * parity C l := by
  simp [parity, add_mulVec, dotProduct_add, zpow_add₀ (delta_ne _), zpow_add₀ (phase_ne _ _)]
  ring

omit [PhaseLaws] in
@[simp] lemma parity_zero (B : Matrix n n ℤ) : parity B 0 = 1 := by
  simp [parity, deg]

end

omit [Phases] in
lemma Periods.decompose {l : n → P} (hl : Periods l) :
    ∃ a b : n → ℤ, l = (1 : P) • vp a + GaussRat.I • vp b := by
  choose z hz using hl
  refine ⟨fun i => (z i).re, fun i => (z i).im, ?_⟩
  ext i : 1
  rw [← hz]
  ext <;> simp

section
variable [Fintype n]

lemma parity_formula (B : Matrix n n ℤ) (a b : n → ℤ) :
    parity B ((1 : P) • vp a + GaussRat.I • vp b) =
      delta 1 ^ deg B a * delta GaussRat.I ^ deg B b *
        phase 1 GaussRat.I ^ (a ⬝ᵥ B *ᵥ b) := by
  simp [parity]

lemma parity_pull [Fintype m] (B : Matrix m m ℤ) (S : Matrix m n ℤ)
    {l : n → P} (hl : Periods l) :
    parity B (mp S *ᵥ l) = parity (Sᵀ * B * S) l := by
  obtain ⟨a,b,rfl⟩ := hl.decompose
  rw [mulVec_add, mulVec_smul, mulVec_smul, ← vp_mulVec, ← vp_mulVec, parity_formula,
    parity_formula, deg_pull, deg_pull, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec a, vecMul_transpose]

variable [PhaseLaws]

lemma delta_power_deg_add {B : Matrix n n ℤ} (h : B.IsSymm)
    (x : P) (a b : n → ℤ) :
    delta x ^ deg B (a+b) = delta x ^ deg B a * delta x ^ deg B b := by
  have h₁ : b ⬝ᵥ B *ᵥ a = a ⬝ᵥ B *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  have hd : deg B (a+b) = deg B a + deg B b + 2 * (a ⬝ᵥ B *ᵥ b) := by
    simp only [deg, mulVec_add, add_dotProduct, dotProduct_add, h₁]
    ring
  rw [hd, zpow_add₀ (delta_ne _), zpow_mul, zpow_ofNat, delta_sq, one_zpow, mul_one,
    zpow_add₀ (delta_ne _)]

lemma parity_add {B : Matrix n n ℤ} (h : B.IsSymm) {l k : n → P}
    (hl : Periods l) (hk : Periods k) :
    parity B (l+k) = parity B l * parity B k * pairing l (mp B *ᵥ k) := by
  obtain ⟨a,b,rfl⟩ := hl.decompose
  obtain ⟨c,d,rfl⟩ := hk.decompose
  have h₁ : b ⬝ᵥ B *ᵥ c = c ⬝ᵥ B *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [add_add_add_comm, ← smul_add, ← smul_add, ← vp_add, ← vp_add]
  simp only [parity_formula, delta_power_deg_add h, mulVec_add, mulVec_smul, ← vp_mulVec,
    add_dotProduct, dotProduct_add, zpow_add₀ (phase_ne _ _), pairing_add_left,
    pairing_add_right, pairing_smul_vp, phase_self, phase_period_symm period_I period_one,
    one_zpow, h₁]
  ring

lemma parity_smul_vp (B : Matrix n n ℤ) (p : n → ℤ)
    {l} (hl : Period l) :
    parity B (l • vp p) = delta l ^ deg B p := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : ℤ, l = a • (1 : P) + b • GaussRat.I := by
    obtain ⟨z,rfl⟩ := hl
    exact ⟨z.re,z.im, by ext <;> simp⟩
  have hs (x : P) (c : ℤ) : (c • x) • vp p = x • vp (c • p) := by
    rw [smul_assoc, vp_smul, smul_comm]
  have hd (c : ℤ) : deg B (c • p) = c^2 * deg B p := by
    rw [deg, mulVec_smul, dotProduct_smul, smul_dotProduct, deg, sq, mul_assoc]
    rfl
  have hb : (a • p) ⬝ᵥ B *ᵥ (b • p) = (b*a) * deg B p := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, deg, mul_assoc]
    rfl
  rw [add_smul, hs, hs, parity_formula, hd, hd, hb, delta_add (period_one.zsmul _) (period_I.zsmul _),
    delta_zsmul period_one, delta_zsmul period_I, phase_zsmul_left, phase_zsmul_right]
  simp only [mul_zpow, zpow_mul, delta_zpow_sq]

lemma deck_ne (B : Matrix n n ℤ) (u l x) : deck B u l x ≠ 0 :=
  mul_ne_zero (parity_ne _ _) (pairing_ne _ _)

@[simp] lemma deck_zero (B : Matrix n n ℤ) (u x) : deck B u 0 x = 1 := by
  simp [deck]

lemma deck_mul (B C : Matrix n n ℤ) (u v l x) :
    deck (B+C) (u+v) l x = deck B u l x * deck C v l x := by
  rw [deck, parity_mul, mp_add, add_mulVec, add_add_add_comm, pairing_add_right]
  exact mul_mul_mul_comm ..

@[simp] lemma deck_zero_width (l x : n → P) : deck 0 0 l x = 1 := by
  apply mul_left_cancel₀ (deck_ne 0 0 l x)
  rw [← deck_mul]
  simp only [add_zero, mul_one]

lemma deck_neg (B : Matrix n n ℤ) (u l x) :
    deck (-B) (-u) l x = (deck B u l x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← deck_mul, neg_add_cancel, neg_add_cancel, deck_zero_width]

lemma deck_add {B : Matrix n n ℤ} (h : B.IsSymm) (u : n → P)
    {l k} (hl : Periods l) (hk : Periods k) (x) :
    deck B u (l+k) x = deck B u l (x+k) * deck B u k x := by
  unfold deck
  rw [parity_add h hl hk, pairing_add_left, mulVec_add, add_right_comm]
  conv_rhs => rw [pairing_add_right]
  ring

lemma deck_pull [Fintype m] (B : Matrix m m ℤ) (S : Matrix m n ℤ)
    (u : m → P) {l} (hl : Periods l) (x) :
    deck B u (mp S *ᵥ l) (mp S *ᵥ x) =
      deck (Sᵀ * B * S) ((mp S)ᵀ *ᵥ u) l x := by
  rw [deck, deck, parity_pull _ _ hl, pairing_mp_mulVec,
    mulVec_add, mp_mul, mp_mul, mp_transpose, ← mulVec_mulVec, ← mulVec_mulVec]

lemma deck_along (B : Matrix n n ℤ) (u p a) {l} (hl : Period l) (s) :
    deck B u (l • vp p) (along p a s) =
      multiplier (deg B p) (twist B u p a) l s := by
  rw [deck, multiplier, pairing_smul_vp_left, parity_smul_vp _ _ hl, ← twist,
    twist_along, add_comm (twist ..)]

end

end OAI.NumberTheory.Langlands.ED.Code
