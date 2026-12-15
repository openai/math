module

public import OAI.NumberTheory.Beal.TwoCubes.Data
import OAI.NumberTheory.Beal.TwoCubes.Factor
import OAI.NumberTheory.Beal.TwoCubes.Sieve
import OAI.NumberTheory.Beal.Pair.SieveProof
import Mathlib.Tactic.Linarith

/-!
Correctness and application of the split-modulus sieve;
see `OAI.NumberTheory.Beal.TwoCubes.Sieve` for background.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Sieve

open Pair

private theorem pool_bit {i k len : ℕ} {f : ℕ → ℕ}
    (lt : i < len) (bit : (f i).testBit k) : (pool len f).testBit k := by
  apply unionBit (show i/32 < len/32+1 by omega)
  apply unionBit (show i%32 < 32 by omega)
  change (f (i%32 + 32*(i/32))).testBit k = true
  rwa [Nat.mod_add_div]

variable (S : Solution)

private theorem doubled :
    sqrtm3^S.e *
      (((S.A : Eisenstein) + S.B * sqrtm3)^S.n +
        (-1)^S.e * ((S.A : Eisenstein) - S.B * sqrtm3)^S.n) =
      (-1) * 3^(S.e*(S.n-1)) * (2 * S.s)^S.n := by
  rw [S.polar, S.polar', mul_pow, mul_pow, mul_left_comm ((-1)^S.e),
    ← mul_add, ← star_pow, mul_left_comm, S.eqn, mul_pow]
  ring

variable (q : Modulus)

private theorem residue (valid : q.valid) {a b t : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B)
    (ht : (t : ZMod q.p) = 2 * S.s) :
    q.lhs S.n S.e a b = q.target S.n S.e t := by
  simp only [Modulus.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  have root : (q.w : ZMod q.p)^2 + q.w + 1 = 0 := by
    simpa using congrArg (Nat.cast (R := ZMod q.p)) valid.2
  obtain ⟨f,hf⟩ := lift_omega root
  have fr : f sqrtm3 = 1 + 2*q.w := by rw [expand f sqrtm3, hf]; simp [sqrtm3]
  let D := q.p - 1
  let r := 1 + 2*q.w
  have d : (D : ZMod q.p) = -1 := by simp [D, Nat.cast_sub valid.1]
  change (r^S.e * ((a + b*r)^S.n + D^S.e * (a + D*(b*r))^S.n)) % q.p =
    (D * 3^(S.e*(S.n-1)) * t^S.n) % q.p
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold r
  push_cast
  simpa [d, ha, hb, ht, fr, map_ofNat, sub_eq_add_neg] using congrArg f (doubled S)

private theorem pos (v : q.valid) : 0 < q.p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp v).1

private theorem target_bit (v : q.valid) {a b : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B) :
    (q.targets S.n S.e).testBit (q.lhs S.n S.e a b) := by
  have : NeZero q.p := ⟨(pos q v).ne'⟩
  rw [residue S q v ha hb (ZMod.natCast_zmod_val _)]
  apply pool_bit (ZMod.val_lt _)
  exact show (1 <<< _).testBit _ = true from by
    rw [Nat.one_shiftLeft]
    exact Nat.testBit_two_pow_self

private theorem inserted {n i k : ℕ} (h : n.testBit i) :
    ((1 &&& (n >>> i)) <<< k).testBit k := by
  simpa [Nat.testBit_shiftLeft, Nat.testBit_shiftRight] using h

private theorem copied {p k L w : ℕ} (hp : 0 < p) (le : k ≤ L)
    (bit : w.testBit (k%p)) :
    (copies p (L / p + 1) (w &&& low p)).testBit k := by
  have lt : k < p * (L/p+1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div L p
    have := Nat.mod_lt L hp
    omega
  rw [copies_bit hp _ lt, Nat.testBit_and, bit, testBit_low (Nat.mod_lt k hp)]
  · rfl
  · refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [low_eq]
    exact Nat.sub_lt (by positivity) (by decide)

private def sparseCoord := if S.e = 0 then S.A.natAbs else S.B.natAbs
private def freeCoord := if S.e = 0 then S.B.natAbs else S.A.natAbs

variable (ha : 0 ≤ S.A) (hb : 0 ≤ S.B)
include ha hb

private theorem mask_bit (v : q.valid) {L : ℕ} (le : freeCoord S ≤ L) :
    (q.mask S.n S.e L (sparseCoord S)).testBit (freeCoord S) := by
  have hp := pos q v
  apply copied hp le
  apply pool_bit (show freeCoord S % q.p < min (L+1) q.p from
    lt_min (Nat.lt_succ_of_le ((Nat.mod_le ..).trans le)) (Nat.mod_lt _ hp))
  apply inserted
  apply target_bit S q v
  · have eq : (S.A.natAbs : ZMod q.p) = S.A := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]
  · have eq : (S.B.natAbs : ZMod q.p) = S.B := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]

private theorem reject {L : ℕ} (fle : freeCoord S ≤ L) (sle : sparseCoord S ≤ L)
    {qs : List Modulus} (valid : ∀ q ∈ qs, Modulus.valid q)
    (ok : checkRow S.n S.e L qs (sparseCoord S)) : False := by
  have ne : freeCoord S ≠ sparseCoord S := by
    have := S.off_diag
    unfold freeCoord sparseCoord
    split <;> omega
  have init : (low (L+1) ^^^ (1 <<< sparseCoord S)).testBit (freeCoord S) := by
    rw [Nat.testBit_xor, testBit_low (Nat.lt_succ_of_le fle),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [ne.symm]
  have bit := sift_bit (fun q h => mask_bit S q ha hb (valid q h) fle) init
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  rw [ok.resolve_left (not_lt.mpr sle)] at bit
  simp at bit

variable (small : S.α.norm ^ S.n ≤ 2^177)
include small

private theorem bounds {L : ℕ} (large : 4^S.n * 2^177 ≤ L^(2*S.n)) :
    freeCoord S ≤ L ∧ sparseCoord S ≤ L := by
  have pn := S.prime.pos
  have norm : 4*S.α.norm ≤ (L:ℤ)^2 := by
    apply le_of_pow_le_pow_left₀ pn.ne' (by positivity)
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (by exact_mod_cast large)
  have a2 : S.A^2 ≤ 4*S.α.norm := by linarith only [S.circle, sq_nonneg S.B]
  have b2 : S.B^2 ≤ 4*S.α.norm := by
    linarith only [S.circle, sq_nonneg S.A, sq_nonneg S.B]
  have a := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (a2.trans norm)
  have b := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (b2.trans norm)
  unfold freeCoord sparseCoord
  split <;> omega

private theorem reject_check {L : ℕ} {qs : List Modulus} (ok : check S.n L qs) :
    False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨large, capi⟩, capd⟩, valid⟩, rows⟩ := ok
  obtain ⟨fle,sle⟩ := bounds S ha hb small large
  obtain ⟨i,d,pos,sparse⟩ := S.sparse
  change sparseCoord S = _ at sparse
  have pn := S.prime.pos
  have le : S.n^i * d^S.n ≤ L := by
    rw [sparse] at sle
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) sle
  have ile : i < 9 := by
    by_contra! ge
    apply capi.not_ge
    calc
      _ ≤ S.n^i := Nat.pow_le_pow_right pn ge
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans le
  have dle : d < 16 := by
    by_contra! ge
    apply capd.not_ge
    calc
      _ ≤ d^S.n := Nat.pow_le_pow_left ge _
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (pow_pos pn _)).trans le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply reject S ha hb fle sle valid
  rw [sparse]
  exact rows S.e (by simpa using S.case_e) i ile d (by omega)

/-- The normalized Eisenstein equation is impossible in the given range. -/
public theorem impossible : False := by
  have lt : S.n < 64 := by
    by_contra! ge
    have : (7:ℤ)^64 ≤ 2^177 :=
      (pow_le_pow_right₀ (by decide) ge).trans
        ((pow_le_pow_left₀ (by decide) S.big _).trans small)
    exact (by decide : ¬ (7:ℤ)^64 ≤ 2^177) this
  have ok := (List.all_eq_true.mp verified) S.n (List.mem_range.mpr lt)
  simp only [decide_eq_true (And.intro S.five S.prime), Bool.not_true, Bool.false_or] at ok
  exact reject_check S ha hb small ok

end Sieve
end OAI.NumberTheory.Beal.TwoCubes
