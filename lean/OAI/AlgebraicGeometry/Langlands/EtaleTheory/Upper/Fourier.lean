module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Frob
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Trace

/-!
# Artin–Schreier augmentation transform
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

variable {F : Type} [Field F] [Fintype F]
  (p : ℕ) [Fact p.Prime] [CharP F p]


attribute [local instance] ZMod.algebra

def kernel (x : F) : ℝ :=
  (if Algebra.trace (ZMod p) F x = 0 then p else 0) - 1

omit [Fintype F] in
private lemma sum_line (x y : F) :
    ∑ a : ZMod p, kernel p (x + a • y) = kernel p x * (kernel p y + 1) := by
  simp_rw [kernel, map_add, map_smul, smul_eq_mul, sub_add_cancel]
  by_cases h : Algebra.trace (ZMod p) F y = 0
  · simp [h, ZMod.card, mul_comm]
    split <;> ring
  · simp_rw [ite_eq_right h, add_comm (Algebra.trace (ZMod p) F x), ← eq_neg_iff_add_eq_zero, ← eq_div_iff h]
    simp [sum_sub_distrib, ZMod.card]

lemma sum_kernel : ∑ x : F, kernel p x = 0 := by
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod p) F 1
  have h (z : F) : ∑ x : F, kernel p x = ∑ x : F, kernel p (x + z) :=
    (Equiv.sum_comp (Equiv.addRight z) (kernel p)).symm
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  apply mul_left_cancel₀ hp
  calc
    _ = ∑ a : ZMod p, ∑ x : F, kernel p (x + a • y) := by
      simp_rw [← h]; simp [ZMod.card]
    _ = 0 := by rw [sum_comm]; simp_rw [sum_line]; simp [kernel, hy]
    _ = _ := by simp


lemma sum_kernel_mul {y : F} (hy : y ≠ 0) : ∑ t : F, kernel p (y * t) = 0 :=
  (Equiv.sum_comp (Equiv.mulLeft₀ y hy) (kernel p)).trans (sum_kernel _)

open Classical in
private lemma correlation (x y : F) :
    ∑ t : F, kernel p (x*t) * kernel p (y*t) =
      ∑ a ∈ (univ.erase 0 : Finset (ZMod p)),
        if x = -(a • y) then (Fintype.card F : ℝ) * (p-1) else 0 := by
  have h (t : F) : kernel p (x*t) * kernel p (y*t) =
      ∑ a ∈ (univ.erase 0 : Finset (ZMod p)), kernel p ((x + a • y) * t) := by
    simp_rw [add_mul, smul_mul_assoc]
    rw [sum_erase_eq_sub (h := mem_univ 0), sum_line, zero_smul, add_zero]
    ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [eq_neg_iff_add_eq_zero]
  split_ifs with he
  · simp [he, kernel, mul_sub]
  · exact sum_kernel_mul p he


lemma mean_square (f : F → ℂ) {D : ℝ} (h : ∀ u, ‖f u‖ ≤ D) :
    ∑ t : F, ‖∑ u : F, f u * (kernel p (u*t) : ℂ)‖^2 ≤
      (p * Fintype.card F * D)^2 := by
  classical
  have hD := (norm_nonneg _).trans (h 0)
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  calc
    _ = ∑ t : F, ∑ y : F, ∑ x : F, (f y * conj (f x)).re *
          (kernel p (x*t) * kernel p (y*t)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
      simp only [map_sum, sum_mul_sum, Complex.re_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      simp; ring
    _ ≤ ∑ _y : F, D^2 * ((p-1)^2 * Fintype.card F) := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm]
      simp_rw [← mul_sum, correlation]
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      refine (sum_le_sum (g := fun _ => D^2 * (Fintype.card F * (p-1))) fun a _ => ?_).trans ?_
      · gcongr
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, sq]
        gcongr <;> apply h
      · rw [sum_const, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_sub (Fact.out (p := p.Prime)).one_lt.le, Nat.cast_one]
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      calc
        _ = ((p-1) * Fintype.card F * D)^2 := by ring
        _ ≤ _ := by gcongr; exact sub_le_self _ zero_le_one


lemma separate {x y : F} (hy : y ≠ 0) (h : ∀ a : ZMod p, x ≠ -(a • y))
    (s : Finset F) (hs : #s * p^2 < Fintype.card F) :
    ∃ t ∉ s, kernel p (x*t) = p-1 ∧ kernel p (y*t) = -1 := by
  classical
  by_contra! hall
  have hx : x ≠ 0 := by simpa using h 0
  have hxy : ∑ t : F, kernel p (x*t) * kernel p (y*t) = 0 := by
    rw [correlation]; simp [h]
  have hp : 1 ≤ (p:ℝ)-1 := by
    have : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    linarith
  apply lt_irrefl (Fintype.card F : ℝ)
  calc
    _ ≤ (Fintype.card F : ℝ) * (p-1) := le_mul_of_one_le_right (by positivity) hp
    _ = ∑ t : F, (kernel p (x*t) + 1) * (p-1 - kernel p (y*t)) := by
      simp only [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
        sum_kernel_mul p hx, hxy, one_mul, sum_kernel_mul p hy, sum_const, card_univ,
        nsmul_eq_mul]; ring
    _ ≤ ∑ t : F, if t ∈ s then (p:ℝ)^2 else 0 := by
      refine sum_le_sum fun t _ => ?_
      specialize hall t
      clear hxy hx hs h hy hp
      unfold kernel at *
      split_ifs at * <;> simp_all; nlinarith
    _ < _ := by simpa using (show (#s:ℝ)*p^2 < Fintype.card F by exact_mod_cast hs)



variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] {n : ℕ}

open Classical in
lemma kernel_fixed (f : F →+* Ω) (hc : Fintype.card F = p^n)
    {x : F} {y : Ω} (hy : y^p-y = f x) :
    kernel p x = (if gFrob Ω p n y = y then (p:ℝ) else 0) - 1 := by
  have hr : Module.finrank (ZMod p) F = n := by
    apply pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt |>.injective
    dsimp only
    rw [← hc, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have h : ∑ i ∈ range n, (f x ^ p ^ i) = y ^ p ^ n - y := by
    simp_rw [← hy, sub_pow_char_pow, ← pow_mul]
    simpa [pow_succ'] using sum_range_sub (fun i => y ^ p ^ i) n
  suffices Algebra.trace (ZMod p) F x = 0 ↔ gFrob Ω p n y = y by simp [kernel, this]
  rw [← map_eq_zero (algebraMap (ZMod p) F), FiniteField.algebraMap_trace_eq_sum_pow,
    hr, Nat.card_eq_fintype_card, ZMod.card, ← map_eq_zero f, map_sum]
  simp_rw [map_pow]
  rw [h, sub_eq_zero, ← memGF', memGF]


omit [Fintype F] in
lemma kernel_split : kernel p (0:F) ≠ -1 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simp only [kernel, map_zero, ↓reduceIte]; linarith

lemma exists_nonsplit {y : F} (hy : y ≠ 0) : ∃ t, kernel p (y*t) = -1 := by
  obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod p) F 1
  exact ⟨z/y, by rw [mul_div_cancel₀ _ hy]; simp [kernel, hz]⟩

lemma separate' {x y : F} (hy : y ≠ 0)
    (h : ∀ a : ℕ, a < p → x ≠ -(a * y))
    (s : Finset F) (hs : #s * p^2 < Fintype.card F) :
    ∃ t ∉ s, kernel p (x*t) ≠ -1 ∧ kernel p (y*t) = -1 := by
  obtain ⟨t, ht, he, hn⟩ := separate (x := x) p hy (fun a => by
    rw [← ZMod.natCast_zmod_val a, Algebra.smul_def, map_natCast]
    exact h _ (ZMod.val_lt _)) s hs
  · have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
    exact ⟨t,ht,by rw [he]; linarith,hn⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
