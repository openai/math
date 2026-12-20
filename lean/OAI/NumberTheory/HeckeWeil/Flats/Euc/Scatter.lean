module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Word
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Gain

/-! Concentration for smoothed box prices. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset

variable {n b : ℕ}

/-- Scalar Lipschitz implies small translation energies by subadditivity. -/
lemma lip_step {g : Word n b → ℝ} {c : ℝ} (c0 : 0 ≤ c)
    (lip : ∀ x y, g x - g y ≤ c * H x y) (a : Word n b) :
    shift (jump g) a ≤ n * c ^ 2 := by
  obtain ⟨d, wt, rfl⟩ := partition a n 1 (by simpa using max_wt a)
  have one (i) : shift (jump g) (d i) ≤ c ^ 2 := by
    refine expect_le univ_nonempty (fun x _ => ?_)
    have h := lip x (x + d i)
    have h' := lip (x + d i) x
    rw [show H _ x = H x _ from hammingDist_comm ..] at h'
    rw [H_step] at h h'
    have : c * Box.wt (d i) ≤ c := mul_le_of_le_one_right c0 (by exact_mod_cast wt i)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg c0]; rw [abs_le]; constructor <;> linarith)
  apply ((square_jump g).grid bit d univ).trans
  simpa using sum_le_card_nsmul univ _ _ (fun i _ => one i)

/-- Small scatter for approximately Lipschitz functions via Lipschitz minorant. -/
lemma concentration {f : Word n b → ℝ} {e c : ℝ} (pos : 0 < e)
    (c0 : 0 ≤ c)
    (small : n * c ^ 2 ≤ e ^ 2 / 2)
    (modulus : ∀ x y, f x - f y ≤ c * H x y + e / 8) :
    scatter f ≤ e := by
  choose y _ low using fun x => univ.exists_min_image (fun y => f y + c * H x y) univ_nonempty
  let g x := f (y x) + c * H x (y x)
  have near x : g x ≤ f x ∧ f x ≤ g x + e / 8 :=
    ⟨by simpa [g, H] using low x x (mem_univ _), by unfold g; linarith [modulus x (y x)]⟩
  have lip x z : g x - g z ≤ c * H x z := by
    have t : (H x (y z) : ℝ) ≤ H x z + H z (y z) := by
      unfold H
      exact_mod_cast hammingDist_triangle x z (y z)
    unfold g
    linarith [low x (y z) (mem_univ _), mul_le_mul_of_nonneg_left t c0]
  refine scatter_le (fun a => ?_)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_expect]
  have cost x z : e * |f x - f z| ≤ jump g x z + e ^ 2 / 2 := by
    have t : |f x - f z| ≤ |g x - g z| + e / 8 := by
      rw [abs_le]
      constructor <;> linarith [near x, near z, abs_le.mp (le_refl |g x - g z|)]
    unfold jump
    linarith [sq_nonneg (|g x - g z| - e / 2), sq_abs (g x - g z),
      mul_le_mul_of_nonneg_left t pos.le, sq_nonneg e]
  apply (expect_le_expect (fun x _ => cost x _)).trans
  rw [expect_add_distrib, Fintype.expect_const]
  change shift (jump g) a + _ ≤ _
  linarith [lip_step c0 lip a]

/-- Distances bounded by scaled sqrt normalized Hamming. -/
def Smooth (A : ℝ) (p : Price ℚ (Word n b)) : Prop :=
  ∀ x y, hop p x y ≤ A ^ 2 / n * H x y

lemma diameter {A} {p : Price ℚ (Word n b)} (pos : 0 < A) (h : Smooth A p)
    (np : 0 < n) (x y) : p.d x y ≤ A := by
  refine le_of_sq_le_sq ((h x y).trans ?_) pos.le
  have t : (H x y : ℝ) ≤ n := by exact_mod_cast max_h x y
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (by field_simp; exact le_rfl)

lemma modulus [Laws] {A} {p : Price ℚ (Word n b)} (pos : 0 < A) (h : Smooth A p)
    (np : 0 < n) {e : ℝ} (ep : 0 < e) (a x y : Word n b) :
    hop p x (x + a) - hop p y (y + a) ≤
      (32 * A ^ 4 / e / n) * H x y + e / 8 := by
  have d (u v) : p.d u v * (2 * A) ≤ 16 * A ^ 4 / e / n * H u v + e / 16 := by
    have z := h u v
    unfold hop at z
    linear_combination (norm := skip) (16 * A ^ 2 / e) * z
      + (1 / (16 * e)) * sq_nonneg (16 * A * p.d u v - e)
    apply le_of_eq
    field_simp
    ring
  have z : p.d x (x + a) - p.d y (y + a) ≤ p.d x y + p.d (x + a) (y + a) := by
    linarith [d_rect p x y (y + a) (x + a), d_comm p (x + a) (y + a)]
  unfold hop
  rw [sq_sub_sq, mul_comm]
  apply (mul_le_mul z (show _ ≤ 2 * A from by
    linarith [diameter pos h np x (x + a), diameter pos h np y (y + a)])
    (add_nonneg (d_nn ..) (d_nn ..)) (add_nonneg (d_nn ..) (d_nn ..))).trans
  have d' := d (x + a) (y + a)
  rw [H_offset] at d'
  linear_combination d x y + d'

open Filter

/-- Squared distances concentrate uniformly at large `n`: for a fixed increment, this scalar
function of the starting point is approximately Lipschitz. -/
lemma calm [Laws] {A e : ℝ} (pos : 0 < A) (ep : 0 < e) :
    ∀ᶠ n in atTop, ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p → Concentrated p e := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((32 * A ^ 4 / e) ^ 2 / (e ^ 2 / 2))]
    with n np large b p h a
  apply concentration ep _ _ (modulus pos h np ep a)
  · positivity
  · rw [div_le_iff₀ (by positivity)] at large
    rw [div_pow, sq (n : ℝ), ← div_div, mul_div_cancel₀ _ (by positivity)]
    exact (div_le_iff₀' (by positivity)).mpr large

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
