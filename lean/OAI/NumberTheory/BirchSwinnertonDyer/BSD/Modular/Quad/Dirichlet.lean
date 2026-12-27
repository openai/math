module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Quadratic twists as periodic residual signs
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common
open Topology Filter

namespace Quad

variable (D : Quad) (q : Nat.Primes)

open scoped Classical in
private def localChar : ℤ_[q] →* ℤ where
  toFun x := if h : IsUnit x then (D.χ q h.unit).val else 0
  map_one' := by simp
  map_mul' := by
    intro x y
    by_cases h : IsUnit (x*y)
    · obtain ⟨hx,hy⟩ := IsUnit.mul_iff.mp h
      rw [_root_.dite_eq_left h,_root_.dite_eq_left hx,_root_.dite_eq_left hy,
        show h.unit = hx.unit * hy.unit by ext; rfl, map_mul]; rfl
    · rw [_root_.dite_eq_right h]
      by_cases hx : IsUnit x
      · rw [_root_.dite_eq_right (show ¬IsUnit y from fun hy => h (hx.mul hy)),mul_zero]
      · rw [_root_.dite_eq_right hx,zero_mul]

private lemma localUnit (u : ℤ_[q]ˣ) : localChar D q u.val = (D.χ q u).val := by
  simp [localChar]

private lemma localNonunit {x : ℤ_[q]} (hx : ¬ IsUnit x) : localChar D q x = 0 := by
  simp [localChar,hx]

private lemma localPeriod :
    ∃ k : ℕ, Function.Periodic (localChar D q) ((q.val : ℤ_[q]) ^ k) := by
  let s : Set ℤ_[q] := Units.val '' {u | D.χ q u = 1}
  have hs : IsOpen s := Units.isOpenEmbedding_val.isOpenMap _
    ((isOpen_discrete ({1}:Set ℤˣ)).preimage (D.χ q).continuous)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hs (1 : ℤ_[q]) ⟨1,map_one _,rfl⟩
  have hq : ‖(q.val : ℤ_[q])‖ < 1 := by
    change ‖((q.val : ℤ_[q]) : ℚ_[q])‖ < _
    rw [PadicInt.coe_natCast,Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min hε zero_lt_one) hq
  rw [← norm_pow,lt_min_iff] at hk
  let z := (q.val : ℤ_[q]) ^ k
  refine ⟨k,fun x => ?_⟩
  change localChar D q (x + z) = _
  by_cases hx : IsUnit x
  · let y := hx.unit⁻¹.val
    have hy : x * y = 1 := hx.unit.mul_inv
    have hh : 1 + y * z ∈ s := by
      apply hball
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact (norm_mul_le ..).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one y)).trans_lt hk.1)
    obtain ⟨u,hu,e⟩ := hh
    change D.χ q u = 1 at hu
    rw [show x + z = x * (1 + y*z) by rw [mul_add,mul_one,← mul_assoc,hy,one_mul],
      map_mul,← e,localUnit,hu,Units.val_one,mul_one]
  · have h' : ¬IsUnit (x+z) := PadicInt.not_isUnit_iff.mpr
      ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (PadicInt.not_isUnit_iff.mp hx) hk.2))
    rw [localNonunit _ _ hx,localNonunit _ _ h']

/-- As a periodic arithmetic function. May be 1 even at zero if empty conductor. -/
def a : ℕ →* ℤ where
  toFun n := ∏ q ∈ D.S, localChar D q n
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

lemma periodic :
    ∃ k : ℕ, 0 < k ∧ Function.Periodic D.a k ∧
      ∀ r : Nat.Primes, r ∉ D.S → ¬ r.val ∣ k := by
  choose n h using D.localPeriod
  let k := ∏ q ∈ D.S, q.val ^ n q
  refine ⟨k,Finset.prod_pos (fun q _ => pow_pos q.2.pos _),fun x => ?_,?_⟩
  · apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨m,hm⟩ : q.val ^ n q ∣ k := Finset.dvd_prod_of_mem _ hq
    rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_comm _ (m : ℤ_[q]),←nsmul_eq_mul]
    exact (h q).nsmul m _
  intro r hr hd
  obtain ⟨q,hq,d⟩ := (r.2.prime.dvd_finsetProd_iff _).mp hd
  exact hr ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.2 q.2).mp
    (r.2.dvd_of_dvd_pow d))) ▸ hq)

lemma a_Frob (hq : q ∉ D.S) : D.a q.val = (D.gal (Frob q)).val := by
  change ∏ r ∈ D.S, localChar D r q.val =
    Units.coeHom ℤ (∏ r ∈ D.S, D.χ r (cyc ℚ r (Frob q)))
  rw [map_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← cyc_Frob (show q ≠ r by rintro rfl; exact hq hr),localUnit]
  rfl

lemma a_sq (n : ℕ) :
    D.a n ^ 2 = if (∀ q ∈ D.S, ¬ q.val ∣ n) then 1 else 0 := by
  change (∏ q ∈ D.S, localChar D q n) ^ 2 = _
  have hu (q : Nat.Primes) : IsUnit (n : ℤ_[q]) ↔ ¬ q.val ∣ n := by
    rw [PadicInt.isUnit_iff]
    change ‖((n : ℤ_[q]):ℚ_[q])‖ = 1 ↔ _
    rw [PadicInt.coe_natCast,Padic.norm_natCast_eq_one_iff,q.2.coprime_iff_not_dvd]
  split
  next h =>
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun q hq => ?_
    let u := ((hu q).mpr (h q hq)).unit
    change localChar D q u.val ^ 2 = 1
    rw [localUnit]
    rcases Int.units_eq_one_or (D.χ q u) with e|e <;> rw [e] <;> simp
  next h =>
    push Not at h
    obtain ⟨q,hq,d⟩ := h
    rw [Finset.prod_eq_zero hq (localNonunit D q (((hu q).not).mpr (not_not.mpr d)))]
    norm_num

end Quad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
