module

public import OAI.NumberTheory.Beal.Klein.SieveBoxes
import OAI.NumberTheory.Beal.Klein.SieveCommonProof

/-! # Soundness of the box sieve -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes
open OAI.NumberTheory.Beal.Pair

private theorem wpos : 0 < width := by decide

private theorem index_lt {i j n : ℕ} (hi : i < width) (hj : j < n) :
    width*j + i < width*n := by
  calc width*j + i < width*j + width := by omega
       _ = width * (j+1) := (Nat.mul_succ ..).symm
       _ ≤ width*n := Nat.mul_le_mul_left _ hj

private theorem plane_bit {p : ℕ} (hp : 0 < p) {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (plane p A z).testBit (width*j + i) := by
  have hj' := Nat.mod_lt j hp
  rw [plane, memo_eq]
  dsimp only
  apply tile_bit (Nat.mul_pos wpos hp) (index_lt hi hj)
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (index_lt hi hj')]
  apply unionBit hj'
  apply shift_test
  apply tile_bit hp hi
  rw [line_eq, lineSlow]
  apply bits_bit (Nat.mod_lt i hp)
  rw [beq_iff_eq, ← ZMod.val_natCast]
  have h := congrArg (fun n : ℤ => (n : ZMod p)) hq
  refine Eq.trans ?_ (@ZMod.val_zero p)
  apply congrArg ZMod.val
  simpa [Form.q, Form.map, cast_res hp, coord, sub_eq_add_neg] using h

private theorem sieve_bit {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (sieve A z).testBit (width*j + i) := by
  unfold sieve
  apply sift_bit _ (testBit_low (index_lt hi hj))
  intro p _
  exact plane_bit (by omega) hi hj hq

private theorem ifQuot_ok {x d y : ℤ} {k : ℤ → Bool} (h : ifQuot x d k)
    (hy : y ≠ 0) (he : x = y*d) : k y := by
  rw [ifQuot, Bool.and_eq_true] at h
  have hd : d ≠ 0 := by simpa using h.1
  simpa [he, hy, hd, Int.mul_ediv_cancel y hd] using h.2

private theorem reject_ok {b : Box} {P : Vec ℤ} (s : Solution)
    (h : reject b P)
    (hd : (P.content : ℤ) ∣ b.d)
    (hq : b.A.q P = 0)
    (hz : b.A.h P * b.d ^ 2 = s.z * b.g ^ 3)
    (hv : b.A.t9 P * b.d ^ 6 = 9 * s.v * b.g ^ 8) : False := by
  rw [reject, Int.emod_eq_zero_of_dvd hd, hq] at h
  simp only [bne_self_eq_false, Bool.false_or] at h
  have h' := ifQuot_ok h s.z0 hz
  rw [mul_comm 9, mul_assoc] at hv
  have h'' := ifQuot_ok h' s.v0 hv
  have hu : (s.u.natAbs : ℤ)^4 = s.z^7 - s.v^3 := by
    have he : Even (4 : ℕ) := ⟨2,rfl⟩
    rw [Int.natCast_natAbs, he.pow_abs]
    exact eq_sub_of_add_eq s.eqn
  have hf := ifPower_ok h'' (by decide) hu
  have hc : s.u.natAbs.gcd s.v.natAbs = 1 := s.gcd
  simp [s.u0, hc] at hf

private theorem index_exists {x : ℤ} (hx : x.natAbs ≤ 100) :
    ∃ i < width, coord i = x :=
  ⟨(x+100).toNat, by unfold width; omega, by unfold coord; omega⟩

public theorem sound (hr : Run) : BoxGoal := by
  rintro b hb s ⟨x,y,z⟩
  dsimp only
  intro hx hy hz hd hq hh ht
  obtain ⟨i,hi,rfl⟩ := index_exists hx
  obtain ⟨j,hj,rfl⟩ := index_exists hy
  obtain ⟨k,hk,rfl⟩ := index_exists hz
  apply reject_ok s _ hd hq hh ht
  unfold Run at hr
  have hc := tasks_ok hr hb
  unfold check at hc
  have hc' := loop_ok hc hk
  unfold checkPlane at hc'
  have hp := allBits_ok hc' (sieve_bit hi hj hq)
  rwa [zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div wpos,
    Nat.div_eq_of_lt hi, add_zero] at hp

end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
