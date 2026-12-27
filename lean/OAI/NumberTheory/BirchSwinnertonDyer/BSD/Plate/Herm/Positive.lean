module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm.Frame
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Hodge pairing and positivity

We show that the pointwise pairing defined via the Lefschetz Weyl operator
is positive definite, and develop Clifford-symbol identities needed later
for Dirac operators.

The key calculation moves a degree-one factor through the Weyl operator.
It gives a recurrence expressing the pairing via contractions (see `h_euler`).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm
open Blade VK
open Module (finrank End)
open Complex (I)
open scoped ComplexConjugate ComplexOrder

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {J : Turn E} (g : Herm J)

section Sesq
variable (z : ℂ) (a b c : Blade E)

lemma pair_add_left : g.pair (a+b) c = g.pair a c + g.pair b c := by
  simp [pair, add_mul]
lemma pair_add_right : g.pair a (b+c) = g.pair a b + g.pair a c := by
  simp [pair, mul_add]
lemma pair_smul_left : g.pair (z • a) b = z • g.pair a b := by simp [pair]
lemma pair_smul_right : g.pair a (z • b) = conj z • g.pair a b := by simp [pair]

@[simp] lemma pair_zero_left : g.pair 0 a = 0 := by simp [pair]
@[simp] lemma pair_zero_right : g.pair a 0 = 0 := by simp [pair]

lemma h_add_left : g.h (a+b) c = g.h a c + g.h b c := by simp [h, add_mul]
lemma h_add_right : g.h a (b+c) = g.h a b + g.h a c := by simp [h, mul_add]
lemma h_sub_left : g.h (a-b) c = g.h a c - g.h b c := by simp [h, sub_mul]
lemma h_sub_right : g.h a (b-c) = g.h a b - g.h a c := by simp [h, mul_sub]
lemma h_smul_left : g.h (z • a) b = z * g.h a b := by simp [h]
lemma h_smul_right : g.h a (z • b) = conj z * g.h a b := by simp [h]

@[simp] lemma h_zero_left : g.h 0 a = 0 := by simp [h]
@[simp] lemma h_zero_right : g.h a 0 = 0 := by simp [h]

lemma h_sum_left {ι : Type*} (s : Finset ι) (f : ι → Blade E) :
    g.h (∑ i ∈ s, f i) a = ∑ i ∈ s, g.h (f i) a := by simp [h, Finset.sum_mul]

end Sesq

variable [FiniteDimensional ℝ E]
variable {i j : ℤ} {a b : Blade E}

lemma pair_vol (a b) : g.pair a b = g.h a b • g.vol := g.part_top_eq _

@[simp] lemma h_one_one : g.h 1 1 = 1 := by simp [h]

lemma pair_zero_iff : g.pair a b = 0 ↔ g.h a b = 0 := by
  rw [pair_vol, smul_eq_zero, or_iff_left g.vol_ne_zero]

lemma h_zero_deg (ha : Deg i a) (hb : Deg j b) (hne : i ≠ j) : g.h a b = 0 := by
  rw [← pair_zero_iff, pair, rev_deg ha]
  exact ((ha.smul _).mul (g.deg_W (J.deg_tau hb))).zero_of_ne (by omega)

omit [FiniteDimensional ℝ E] in
lemma h_part_aux (t : Tint (Blade E))
    (ortho : ∀ i j a b, t.Deg i a → t.Deg j b → i ≠ j → g.h a b = 0)
    (k) (a b) :
    g.h (t.part k a) b = g.h a (t.part k b) := by
  induction a using t.induction with
  | add _ _ ha hb => rw [map_add, h_add_left, h_add_left, ha, hb]
  | deg i a ha =>
    induction b using t.induction with
    | add _ _ ha hb => rw [map_add, h_add_right, h_add_right, ha, hb]
    | deg j b hb =>
      rw [ha.part k, hb.part k]
      split <;> split
      · rfl
      · rw [h_zero_right, ortho _ _ _ _ ha hb (by omega)]
      · rw [h_zero_left, ortho _ _ _ _ ha hb (by omega)]
      · simp

lemma h_part (k) (a b) : g.h (part k a) b = g.h a (part k b) :=
  g.h_part_aux total (fun _ _ _ _ => g.h_zero_deg) k a b

/-- Move multiplication by a real degree-one covector across W τ. -/
lemma dual_W_tau (v : E) (b) :
    of (g.dual v) * g.W (J.tau b) = g.W (J.tau (cut v b)) := by
  let m := LinearMap.mulLeft ℂ (of (g.dual v))
  let u := cut (J.i v)
  have h₁ : g.L*u - u*g.L = m := by
    apply LinearMap.ext
    intro a
    change g.L (cut (J.i v) a) - cut (J.i v) (g.L a) = of (g.dual v) * a
    rw [g.cut_L, g.symp_I, map_neg, neg_mul]
    abel
  have h₂ : g.L*m = m*g.L := by
    apply LinearMap.ext
    intro a
    change g.L (_ * a) = _ * g.L a
    rw [L_apply, L_apply, ← mul_assoc, g.omega_comm, mul_assoc]
  have h₃ : level*u - u*level = -u := by
    have hu : ∀ k a, Deg k a → Deg (k + -1) (u a) := fun _ _ h ↦ deg_cut _ h
    rw [comm_level u (-1) hu, Int.cast_neg, Int.cast_one]
    exact neg_one_smul ℂ u
  rw [← J.cut_tau]
  exact DFunLike.congr_fun (g.triple.bridge _ _ h₁ h₂ h₃) (J.tau b)

lemma h_dual_mul (v : E) (a b) :
    g.h (of (g.dual v) * a) b = g.h a (cut v b) := by
  rw [h, h, rev_of_mul, mul_assoc, g.dual_W_tau]

lemma h_euler (ha : Deg i a) (b) :
    (i:ℂ) * g.h a b = ∑ k, g.h (cut (g.axis k) a) (cut (g.axis k) b) := by
  rw [← h_smul_left, ← g.euler ha, h_sum_left]
  simp only [h_dual_mul]

lemma h_of (l m : Cov E) :
    g.h (of l) (of m) = ∑ k, conj (m (g.axis k)) * l (g.axis k) := by
  simpa only [Int.cast_one, one_mul, cut_of, h_smul_right, h_smul_left, h_one_one, mul_one]
    using g.h_euler (deg_of l) (of m)

private lemma pos_deg (ha : Deg i a) (h0 : a ≠ 0) : 0 < g.h a a := by
  have hi : 0 ≤ i := le_of_not_gt fun h ↦ h0 (ha.eq_zero_of_neg h)
  lift i to ℕ using hi
  induction i generalizing a with
  | zero =>
    have he := ha.eq.symm
    rw [Nat.cast_zero, part_zero] at he
    have hn : scalar a ≠ 0 := fun hh ↦ h0 (he.trans (by rw [hh, zero_smul]))
    rw [he, h_smul_left, h_smul_right, h_one_one, mul_one, Complex.mul_conj]
    exact ⟨Complex.normSq_pos.mpr hn, rfl⟩
  | succ i ih =>
    have hi' : 0 < (↑(i+1 : ℕ) : ℤ) := by omega
    have hp : 0 < ((↑(i+1 : ℕ) : ℤ) : ℂ) := Int.cast_pos.mpr hi'
    refine pos_of_mul_pos_right ?_ hp.le
    rw [g.h_euler ha]
    have hc (k) : Deg i (cut (g.axis k) a) := (deg_cut _ ha).congr (by omega)
    apply Finset.sum_pos'
    · intro k _
      by_cases h : cut (g.axis k) a = 0
      · rw [h, h_zero_left]
      · exact (ih h (hc k)).le
    · have : ∃ k, cut (g.axis k) a ≠ 0 := by
        by_contra! hh
        apply smul_ne_zero hp.ne' h0
        rw [← g.euler ha]
        simp [hh]
      obtain ⟨k,hk⟩ := this
      exact ⟨k, Finset.mem_univ _, ih hk (hc k)⟩

/-- Positivity on all blades. -/
theorem h_pos (ha : a ≠ 0) : 0 < g.h a a := by
  obtain ⟨s,hs⟩ := total.fin a
  have h (k) : g.h (part k a) a = g.h (part k a) (part k a) := by
    rw [← h_part _ _ _ a, (deg_part k a).eq]
  conv_rhs => lhs; rw [←hs]
  rw [h_sum_left]
  apply Finset.sum_pos'
  · intro k _
    by_cases hk : part k a = 0
    · rw [hk, h_zero_left]
    · rw [h]
      exact (g.pos_deg (deg_part k a) hk).le
  · have : ∃ k ∈ s, part k a ≠ 0 := by
      by_contra! hz
      exact ha (hs.symm.trans (Finset.sum_eq_zero hz))
    obtain ⟨k,hk,hne⟩ := this
    exact ⟨k,hk, by rw [h]; exact g.pos_deg (deg_part k a) hne⟩

lemma h_nonneg (a) : 0 ≤ g.h a a := by
  by_cases h : a = 0
  · simp [h]
  · exact (g.h_pos h).le

@[simp] lemma h_im (a) : (g.h a a).im = 0 := (g.h_nonneg a).2.symm

lemma conj_h (a b) : conj (g.h a b) = g.h b a := by
  have h (x y) : (g.h x y).im + (g.h y x).im = 0 := by
    have hv := g.h_im (x+y)
    rw [h_add_left, h_add_right, h_add_right] at hv
    simpa using hv
  apply Complex.ext
  · have e := h (I • a) b
    rw [h_smul_left, h_smul_right, Complex.conj_I, neg_mul, Complex.neg_im] at e
    apply sub_eq_zero.mp
    simpa [sub_eq_add_neg] using e
  · exact (eq_neg_of_add_eq_zero_right (h a b)).symm

lemma bar_pair (a b) : bar (g.pair a b) = g.pair b a := by
  rw [pair_vol, pair_vol, bar_smul, conj_h, bar_vol]

lemma h_bar (a b) : g.h (bar a) (bar b) = conj (g.h a b) := by
  have r (x : Blade E) : rev (bar x) = bar (rev x) := by
    induction x using total.induction with
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | deg k x hx => rw [rev_deg hx, rev_deg (deg_bar hx), bar_smul]; simp [revSign]
  have : g.pair (bar a) (bar b) = bar (g.pair a b) := by
    rw [pair, pair, bar_part, map_mul bar, bar_W, r, J.tau_apply, J.tau_apply, pull_bar]
  rw [pair_vol, pair_vol, bar_smul, bar_vol] at this
  exact (smul_left_injective ℂ g.vol_ne_zero) this

/-! ### Creation, annihilation, and symbol -/

/-- Adjoint of exterior multiplication by a covector. -/
def erase (l : Cov E) : End ℂ (Blade E) :=
  ∑ k, conj (l (g.axis k)) • cut (g.axis k)

variable (l : Cov E)

/-- Weyl identity for a complex covector. -/
lemma of_W_tau (b) :
    of l * g.W (J.tau b) = g.W (J.tau (g.erase l b)) := by
  rw [erase, LinearMap.sum_apply, map_sum, map_sum]
  conv_lhs => rw [← g.sum_dual l, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_mul_assoc, dual_W_tau,
    LinearMap.smul_apply, Turn.tau_smul, map_smul, starRingEnd_self_apply]

lemma h_of_mul (a b) : g.h (of l * a) b = g.h a (g.erase l b) := by
  rw [h, h, rev_of_mul, mul_assoc, of_W_tau]

lemma h_erase (a b) : g.h (g.erase l a) b = g.h a (of l * b) := by
  rw [← conj_h, ← h_of_mul, conj_h]

lemma through_injective : Function.Injective (fun a ↦ g.W (J.tau a)) :=
  Function.Injective.comp (Function.LeftInverse.injective g.Wi_W) J.tau_injective

lemma erase_erase (a) : g.erase l (g.erase l a) = 0 := by
  apply g.through_injective
  dsimp only
  rw [← of_W_tau, ← of_W_tau, ← mul_assoc, of_sq]
  simp

lemma erase_of_mul (m : Cov E) (a) :
    g.erase l (of m * a) =
      g.h (of m) (of l) • a - of m * g.erase l a := by
  rw [h_of, erase, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, cut_of_mul, smul_sub,
    smul_smul, mul_smul_comm]

/-- Skew Clifford action. The principal symbol of `d̄ + d̄*` at a real
covector will be this operator for the (0,1)-part. -/
def symbol : End ℂ (Blade E) := LinearMap.mulLeft ℂ (of l) - g.erase l

lemma symbol_eq (a) : g.symbol l a = of l * a - g.erase l a := by rfl

lemma symbol_sq (a) :
    g.symbol l (g.symbol l a) = -(g.h (of l) (of l) • a) := by
  rw [symbol_eq, symbol_eq, mul_sub, ← mul_assoc, of_sq, zero_mul,
    map_sub, erase_of_mul, erase_erase]
  abel

lemma h_symbol_left (a b) :
    g.h (g.symbol l a) b = -g.h a (g.symbol l b) := by
  rw [symbol_eq, symbol_eq, h_sub_left, h_sub_right, h_of_mul, h_erase, neg_sub]

lemma h_symbol (a b) :
    g.h (g.symbol l a) (g.symbol l b) = g.h (of l) (of l) * g.h a b := by
  rw [← neg_neg (g.h _ _), ← h_symbol_left, symbol_sq,
    ← neg_smul, h_smul_left, neg_mul, neg_neg]

lemma pair_symbol (a b) :
    g.pair (g.symbol l a) (g.symbol l b) = g.h (of l) (of l) • g.pair a b := by
  rw [pair_vol, pair_vol, h_symbol, smul_smul]

lemma erase_eq_comm (s) (hs : J.tau s = of l) (a) :
    g.erase l a = g.lam (s * a) - s * g.lam a := by
  apply g.through_injective
  dsimp only
  rw [← of_W_tau, map_sub, tau_lam, map_mul J.tau, map_mul J.tau, tau_lam, hs]
  let m := LinearMap.mulLeft ℂ (of l)
  have hL : g.L * m = m * g.L := by
    apply LinearMap.ext
    intro a
    change g.L (_ * a) = _ * g.L a
    rw [L_apply, L_apply, ← mul_assoc, g.omega_comm, mul_assoc]
  have hm : level * m - m * level = m := by
    rw [comm_level m 1, Int.cast_one]
    · exact one_smul ℂ m
    · exact fun _ _ h ↦ ((deg_of l).mul h).congr (add_comm _ _)
  exact DFunLike.congr_fun (g.triple.trick m hL hm) (J.tau a)

/-! ### Length -/

/-- Pointwise metric length. -/
@[expose] def length (a) := Real.sqrt (g.h a a).re

omit [FiniteDimensional ℝ E] in
lemma length_nonneg (a) : 0 ≤ g.length a := Real.sqrt_nonneg _

lemma length_sq (a) : g.length a ^ 2 = (g.h a a).re :=
  Real.sq_sqrt (g.h_nonneg a).1

lemma h_self (a) : g.h a a = ((g.length a ^ 2 : ℝ) : ℂ) := by
  rw [length_sq]
  exact Complex.ext rfl (g.h_im a)

omit [FiniteDimensional ℝ E] in
@[simp] lemma length_zero : g.length 0 = 0 := by simp [length]

lemma length_pos (ha : a ≠ 0) : 0 < g.length a := Real.sqrt_pos.mpr (g.h_pos ha).1

@[simp] lemma length_eq_zero_iff : g.length a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contradiction fun ha ↦ (g.length_pos ha).ne' h, by rintro rfl; simp⟩

lemma length_smul (z : ℂ) (a) : g.length (z • a) = ‖z‖ * g.length a := by
  apply (sq_eq_sq₀ (g.length_nonneg _) (mul_nonneg (norm_nonneg _) (g.length_nonneg _))).mp
  rw [length_sq, h_smul_left, h_smul_right, ← mul_assoc, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq, mul_pow, length_sq]

lemma length_symbol (a) :
    g.length (g.symbol l a) = g.length (of l) * g.length a := by
  apply (sq_eq_sq₀ (g.length_nonneg _) (mul_nonneg (g.length_nonneg _) (g.length_nonneg _))).mp
  rw [length_sq, h_symbol, h_self g (of l), Complex.re_ofReal_mul,
    mul_pow, length_sq g a]

lemma h_le_of_proj (ha : g.h a b = g.h a a) : g.h a a ≤ g.h b b := by
  have h' : g.h b a = g.h a a := by rw [← conj_h, ha, conj_h]
  have h := g.h_nonneg (b-a)
  rw [h_sub_left, h_sub_right, h_sub_right, h', ha, sub_self, sub_zero] at h
  exact sub_nonneg.mp h

lemma h_part_le (k) (a) : g.h (part k a) (part k a) ≤ g.h a a := by
  apply g.h_le_of_proj
  rw [← h_part g _ _ a, (deg_part k a).eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm
