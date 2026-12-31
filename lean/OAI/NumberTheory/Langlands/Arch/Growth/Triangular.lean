module

public import OAI.NumberTheory.Langlands.MGL.Height
public import OAI.NumberTheory.Langlands.WhittakerScale
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.LocalIwasawa

/-!
# Polynomial growth on GL by contraction

Any nonnegative submultiplicative function bounded on compacts has polynomial
growth in the local height. Via Iwasawa this reduces to upper triangular matrices.
When such a matrix has large height, we can halve it with diagonal adjustments
of bounded cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Growth

open MGL
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {K : Type} [NormedField K]

section Shrink

variable (x : Kˣ) (hx : ‖(x : K)‖ = 2)

include hx

/-- Choose small-cost diagonal adjustments, shrinking large entries or inverses. -/
private lemma adjust (a : Kˣ) {r : ℝ} (hr : 4 ≤ r)
    (ha : ‖(a : K)‖ ≤ r) (ha' : ‖(↑a⁻¹ : K)‖ ≤ r) :
    ∃ c : Kˣ, ‖(c : K)‖ ≤ 2 ∧ ‖(↑c⁻¹ : K)‖ ≤ 2 ∧
      ‖(a : K)‖ * ‖(c : K)‖ ≤ r / 2 ∧ ‖(↑c⁻¹ : K)‖ * ‖(↑a⁻¹ : K)‖ ≤ r / 2 := by
  have hx' : ‖(↑x⁻¹ : K)‖ = 2⁻¹ := by rw [Units.val_inv_eq_inv_val, norm_inv, hx]
  rcases le_total ‖(a : K)‖ 1 with h | h
  · refine ⟨x, ?_⟩
    rw [hx, hx']
    exact ⟨le_rfl, by norm_num, by linarith, by linarith⟩
  · have h' : ‖(↑a⁻¹ : K)‖ ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ h
    refine ⟨x⁻¹, ?_⟩
    rw [inv_inv, hx', hx]
    exact ⟨by norm_num, le_rfl, by linarith, by linarith⟩

omit hx in
private lemma diag_conj_diag (x : Kˣ) (b : MGL n K) (i : Fin n) :
    (scaleDiag n x * b * (scaleDiag n x)⁻¹).val i i = b.val i i := by
  rw [scaleDiag_apply, diag_conj_entry]
  simp

private lemma contract {b : MGL n K} (hb : b ∈ borel n K) {i j : Fin n} (hij : i ≠ j) :
    let d := scaleDiag n ((x ^ 2)⁻¹)
    ‖(d * b * d⁻¹).val i j‖ ≤ localHeight b / 4 := by
  dsimp only
  rw [scaleDiag_apply, diag_conj_entry, norm_mul]
  rcases hij.lt_or_gt with h | h
  · obtain ⟨k, hk⟩ : ∃ k, i.rev.val = (k+1) + j.rev.val := by
      exact ⟨j.val - i.val - 1, by simp [Fin.rev]; omega⟩
    rw [hk, pow_add, mul_div_cancel_right, Units.val_pow_eq_pow_val, norm_pow,
      Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, norm_pow, hx]
    norm_num

    rw [show localHeight b / 4 = 1 / 4 * localHeight b by ring]
    refine mul_le_mul ?_ (entry_le_localHeight ..) (norm_nonneg _) (by norm_num)
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [mem_borel.mp hb h, norm_zero, mul_zero]
    exact div_nonneg (localHeight_nonneg _) (by norm_num)

private lemma shrink (b : borel n K) (hb : 4 ≤ localHeight b.val) :
    let d := scaleDiag n ((x ^ 2)⁻¹)
    ∃ c : borel n K, localHeight c.val ≤ 2 ∧
      localHeight (d * b.val * d⁻¹ * c.val) ≤ localHeight b.val / 2 := by
  intro d
  have hd i : (diagProj b i).val = b.val.val i i := val_diagProj ..
  have hd' i : ((diagProj b i)⁻¹).val = (b.val⁻¹).val i i := by
    rw [← Pi.inv_apply, ← map_inv, val_diagProj]; rfl
  choose c hc hc' hb₁ hb₂ using fun i => adjust x hx (diagProj b i) hb
    (by rw [hd]; exact entry_le_localHeight ..)
    (by rw [hd', ← localHeight_inv]; exact entry_le_localHeight ..)
  refine ⟨⟨diag c, diag_mem_borel _⟩, ?_, ?_⟩
  · dsimp only
    rw [localHeight_diag, max_le_iff, max_le_iff]
    exact ⟨by norm_num, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hc,
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hc'⟩
  dsimp only
  rw [localHeight_le_iff]

  have hp : 0 ≤ localHeight b.val / 2 := by linarith
  refine ⟨by linarith, (Matrix.norm_le_iff hp).mpr fun i j => ?_,
    (Matrix.norm_le_iff hp).mpr fun i j => ?_⟩
  · rw [Units.val_mul, val_diag, Matrix.mul_diagonal, norm_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [diag_conj_diag, ← hd]
      exact hb₁ i
    · exact (mul_le_mul (contract x hx b.property hij) (hc j) (norm_nonneg _)
        (by linarith)).trans_eq (by ring)
  · rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc d,
      ← map_inv, Units.val_mul, val_diag, Matrix.diagonal_mul, norm_mul, Pi.inv_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [diag_conj_diag, ← hd']
      exact hb₂ i
    · have h := contract x hx ((borel n K).inv_mem b.property) hij
      rw [localHeight_inv] at h
      exact (mul_le_mul (hc' i) h (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Shrink

variable [ProperSpace K]
    (x : Kˣ) (hx : ‖(x : K)‖ = 2)
    {f : MGL n K → ℝ} (hf : ∀ g, 0 ≤ f g)
    (hm : ∀ g h, f (g*h) ≤ f g * f h)
    (hc : ∀ S : Set (MGL n K), IsCompact S → ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, f g ≤ C)

include hx hf hm hc

lemma moderate_borel :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ g ∈ borel n K, f g ≤ C * localHeight g ^ p := by
  let d := scaleDiag n ((x ^ 2)⁻¹)
  have hd : d ∈ borel n K := diag_mem_borel _
  obtain ⟨C,hC,hbound⟩ := hc _ (isCompact_localHeight_le 4)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (f d⁻¹ * C * f d)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨p,C,hC,fun g hg => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (localHeight g)
  induction N generalizing g with
  | zero =>
    rw [Nat.cast_zero] at hN
    exact (lt_asymm hN (localHeight_pos _)).elim
  | succ N ih =>
    by_cases hsmall : localHeight g ≤ 4
    · exact (hbound g hsmall).trans
        (le_mul_of_one_le_right hC (one_le_pow₀ (one_le_localHeight g)))
    obtain ⟨c,hc',hg'⟩ := shrink x hx ⟨g,hg⟩ (le_of_not_ge hsmall)
    let g' := d * g * d⁻¹ * c.val
    have hb := (borel n K).mul_mem ((borel n K).mul_mem
      ((borel n K).mul_mem hd hg) ((borel n K).inv_mem hd)) c.property
    change localHeight g' ≤ localHeight g / 2 at hg'
    rw [Nat.cast_succ] at hN
    have fg' : f g' ≤ C * localHeight g' ^ p := ih g' hb (by linarith)
    have fc : f c.val⁻¹ ≤ C := hbound _ (show localHeight c.val⁻¹ ≤ 4 by
      rw [localHeight_inv]; linarith)
    have he : d⁻¹ * (g' * (c.val⁻¹ * d)) = g := by simp [g', mul_assoc]
    calc
      f g ≤ f d⁻¹ * (f g' * (C * f d)) := by
        conv_lhs => rw [← he]
        exact (hm ..).trans (mul_le_mul_of_nonneg_left ((hm ..).trans
          (mul_le_mul_of_nonneg_left ((hm ..).trans
            (mul_le_mul_of_nonneg_right fc (hf d))) (hf g'))) (hf _))
      _ = (f d⁻¹ * C * f d) * f g' := by ring
      _ ≤ 2^p * (C * localHeight g' ^ p) := mul_le_mul hp.le fg' (hf _) (by positivity)
      _ ≤ C * localHeight g ^ p := by
        rw [mul_left_comm, ← mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := localHeight_pos g'; positivity) (by linarith) _) hC

lemma moderate {S : Set (MGL n K)} (hS : IsCompact S)
    (hi : ∀ g : MGL n K, ∃ b ∈ borel n K, ∃ k ∈ S, g = b*k) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, f g ≤ C * localHeight g ^ p := by
  obtain ⟨p,C,hC,hb⟩ := moderate_borel x hx hf hm hc
  obtain ⟨B,hB,hfB⟩ := hc S hS
  obtain ⟨M,hM⟩ := (hS.image continuous_localHeight).bddAbove
  let D := ((n : ℝ) + 1) * max M 0
  have hD : 0 ≤ D := mul_nonneg (by positivity) (le_max_right ..)
  refine ⟨p,C * D ^ p * B, by positivity, fun g => ?_⟩
  obtain ⟨b,hb',k,hk,hg⟩ := hi g
  have hl : localHeight b ≤ D * localHeight g := by
    dsimp [D]
    rw [mul_assoc, mul_comm _ (localHeight g), show b = g * k⁻¹ by simp [hg]]
    apply (localHeight_mul_le ..).trans
    rw [localHeight_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hM ⟨k,hk,rfl⟩).trans (le_max_left ..)) (localHeight_nonneg _)) (by positivity)
  have hfb := (hb b hb').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (localHeight_nonneg _) hl _) hC)
  conv_lhs => rw [hg]
  exact (hm ..).trans ((mul_le_mul hfb (hfB k hk) (hf _) ((hf _).trans hfb)).trans_eq
    (by rw [mul_pow]; ring))

end OAI.NumberTheory.Langlands.Arch.Growth

namespace OAI.NumberTheory.Langlands.Arch.Growth

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {f : MGL n K → ℝ}

/-- Polynomial growth of submultiplicative weights. -/
theorem moderate_arch (hf : ∀ g, 0 ≤ f g)
    (hm : ∀ g h, f (g*h) ≤ f g * f h)
    (hc : ∀ S : Set (MGL n K), IsCompact S → ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, f g ≤ C) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, f g ≤ C * localHeight g ^ d := by
  refine moderate (Units.mk0 (2 : K) (by norm_num)) ?_ hf hm hc (isCompact_maxK n K) ?_
  · simpa using (IsArch.norm_nat (K := K) 2)
  · intro g
    obtain ⟨b,k,h⟩ := iwasawa_borel g
    exact ⟨_, b.property, _, k.property, h⟩

theorem moderate_of_continuous (hf : ∀ g, 0 ≤ f g)
    (hm : ∀ g h, f (g*h) ≤ f g * f h) (hc : Continuous f) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, f g ≤ C * localHeight g ^ d := by
  refine moderate_arch hf hm fun S hS => ?_
  obtain ⟨C,hC⟩ := (hS.image hc).bddAbove
  exact ⟨|C|, abs_nonneg _, fun x hx => (hC ⟨x,hx,rfl⟩).trans (le_abs_self _)⟩

end OAI.NumberTheory.Langlands.Arch.Growth
