module
public import OAI.NumberTheory.BirchSwinnertonDyer.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Cutoff on prime powers
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

open Nat (Primes)
open MeasureTheory

private def major (a j : ℕ) (x : ℝ) :=
    (2 * a^j / j.factorial) * (Real.log x ^ j / x^((a:ℝ)+1/2))

private theorem major_nonneg (a j : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ major a j x := by
  unfold major
  have := Real.log_nonneg hx
  have : 0 < x := by linarith
  positivity

private theorem anti (a j : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (hj : j ≤ ((a:ℝ)+1/2) * Real.log x) : AntitoneOn (major a j) (Ici x) := by
  let c : ℝ := a + 1/2
  suffices h : AntitoneOn (fun t => Real.log t ^ j / t ^ c) (Ici x) from
    fun _ h₁ _ h₂ e => mul_le_mul_of_nonneg_left (h h₁ h₂ e) (by positivity)
  have hc : 0 < c := by unfold c; positivity
  have hx0 : 0 < x := by linarith
  rcases j with _|j
  · intro y hy z hz h
    have : 0 < y := lt_of_lt_of_le hx0 hy
    simp only [pow_zero]; gcongr
  let d (t : ℝ) :=
    (↑(j+1) - c*Real.log t) * (Real.log t)^j / (t * t^c)
  have hd (t) (ht : t ∈ Ici x) :
      HasDerivAt (fun t => Real.log t ^ (j+1) / t ^ c) (d t) t := by
    have ht0 : 0 < t := hx0.trans_le ht
    convert! ((Real.hasDerivAt_log ht0.ne').pow (j+1)).div
      (Real.hasDerivAt_rpow_const (p := c) (.inl ht0.ne')) (by positivity) using 1
    dsimp [d]
    rw [Real.rpow_sub_one ht0.ne']
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have hxt : x ≤ t := interior_subset ht
  have ht0 := hx0.trans_le hxt
  refine div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hj.trans ?_))
      (pow_nonneg (Real.log_nonneg (hx.trans hxt)) _)) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxt) hc.le

private theorem major_integral {a j X : ℕ} (ha : 0 < a) (hx : 0 < X) :
    IntegrableOn (major a j) (Ioi (X:ℝ)) ∧
    (∫ x in Ioi (X:ℝ), major a j x) = error a j X := by
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have ha1 : (0:ℝ) < a - 1/2 := by linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]
  obtain ⟨hi,h⟩ := log_tail ha1 hx1 j
  rw [show (a:ℝ)-1/2+1 = a+1/2 by ring] at hi h
  refine ⟨hi.const_mul _, ?_⟩
  unfold major
  rw [integral_const_mul, h, Real.rpow_sub (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  dsimp [error]
  field_simp

private def size (i : Primes × ℕ) := i.1.val ^ (i.2+1)

private theorem size_inj : Function.Injective size := by
  rintro ⟨p,k⟩ ⟨q,l⟩ h
  change p.val^(k+1) = q.val^(l+1) at h
  have hd : p.val ∣ q.val^(l+1) := h ▸ dvd_pow_self _ (by omega)
  have hpq : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
    (p.prop.dvd_of_dvd_pow hd))
  subst q
  rw [pow_right_strictMono₀ p.prop.one_lt |>.injective.eq_iff] at h
  congr 1; omega

private def primes (X : ℕ) : Finset Primes := (Finset.range (X+1)).subtype Nat.Prime

private def cut (X : ℕ) :=
    (primes X ×ˢ Finset.range X).filter fun i => size i ≤ X

private theorem mem_cut (X : ℕ) (i : Primes × ℕ) :
    i ∈ cut X ↔ size i ≤ X := by
  rcases i with ⟨p,k⟩
  rw [cut, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  change p.val^(k+1) ≤ X at h
  have hp : p.val ≤ X := (le_self_pow₀ p.prop.pos (by omega : k+1 ≠ 0)).trans h
  have hk : k+1 < X := (Nat.lt_pow_self p.prop.one_lt).trans_le h
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by dsimp; omega)⟩
  change p ∈ primes X
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))

variable (E : EC ℚ)

private theorem cut_sum (a j X : ℕ) :
    E.page.estimate a E.ap j X =
      E.page.arch a j + ∑ i ∈ cut X, E.chunk a j i := by
  rw [cut, Finset.sum_filter, Finset.sum_product, estimate]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k => k+1) (fun k => k-1) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp; omega
  · simp
  · simp; omega
  · intros; rfl

private theorem chunk_major (a j : ℕ) (i : Primes × ℕ) :
    |E.chunk a j i| ≤ major a j (size i) := by
  rcases i with ⟨p,k⟩
  dsimp [size, major, chunk, part]
  rw [Nat.cast_pow]
  have hpk := E.power_bound p (k+1) (by omega)
  generalize he : (p.val:ℝ)^(k+1) = q at hpk ⊢
  have hq1 : 1 ≤ q := by
    rw [← he]; exact one_le_pow₀ (by exact_mod_cast p.prop.pos)
  have hq : 0 < q := by linarith
  have hl := Real.log_nonneg hq1
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((a:ℝ)*Real.log q)^j),
    abs_of_nonneg (by positivity : 0 ≤ (↑(k+1):ℝ)*_ * j.factorial)]
  apply le_trans (b := 2*Real.sqrt q * (a*Real.log q)^j / (1*q^(a+1)*j.factorial))
  · gcongr
    exact_mod_cast Nat.succ_pos _
  · apply le_of_eq
    rw [mul_pow, Real.rpow_add hq, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring

theorem page_bounds : E.page.Bounds E.ap := by
  intro a j X ha hx hj
  rw [cut_sum, ← sub_sub]
  apply le_of_tendsto ((E.chunk_sum ha j).sub_const _).abs
  filter_upwards [eventually_ge_atTop (cut X)] with S hS
  rw [← Finset.sum_sdiff_eq_sub hS]
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have nn x (hx : x ∈ Ioi (X:ℝ)) := major_nonneg a j (hx1.trans (le_of_lt hx))
  obtain ⟨hi,he⟩ := major_integral (j := j) ha hx
  have ht := anti a j hx1 hj
  have hs := ht.summable_of_integrableOn_Ioi hi nn
  have hs' : Summable (fun n => major a j ↑(n+X+1)) := by
    simpa only [← add_assoc] using (summable_nat_add_iff (X+1)).mpr hs
  let s := S \ cut X
  let b i := size i - (X+1)
  have e (i) (hi : i ∈ s) : b i + X + 1 = size i := by
    have := (Finset.mem_sdiff.mp hi).2
    rw [mem_cut] at this
    unfold b; omega
  rw [← he]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum fun i _ => E.chunk_major a j i).trans
  apply le_trans _ (ht.tsum_comp_add_le_integral X hi nn)
  refine le_trans ?_ (hs'.sum_le_tsum (s.image b) fun n _ => nn _ (by
    apply mem_Ioi.mpr; exact_mod_cast (show X < n+X+1 by omega)))
  rw [Finset.sum_image]
  · exact Finset.sum_le_sum fun i hi => by rw [e i hi]
  · intro i hi j hj h
    apply size_inj
    rw [← e i hi, ← e j hj, h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
