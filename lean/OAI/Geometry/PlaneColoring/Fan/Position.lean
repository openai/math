module

import Mathlib.Tactic.IntervalCases

public import OAI.Geometry.PlaneColoring.Fan.Model
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Fan positions

Arithmetic of base-16 signed-coordinate storage. A safe vertex
can always take one step in any valid direction, with no carry.
-/

open OAI.Tactic

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open FiniteModel

variable {H : Cover} {s : Stage} {l : Lot}

private def digit (x : ℤ) (n : ℕ) : ℤ := x / 16^n % 16

private lemma digit_succ (x : ℤ) (n : ℕ) :
    digit x (n+1) = digit (x/16) n := by
  rw [digit, digit, pow_succ', Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 16)]

private lemma digit_update {x y : ℤ} {n : ℕ}
    (hs : 0 ≤ digit x n + y ∧ digit x n + y < 16) (k : ℕ) :
    digit (x + 16^n * y) k = digit x k + if k = n then y else 0 := by
  induction n generalizing x k with
  | zero =>
    simp only [digit, pow_zero, Int.ediv_one] at hs
    cases k with
    | zero =>
      simp only [digit, pow_zero, Int.ediv_one, one_mul, ↓reduceIte]
      omega
    | succ k =>
      rw [digit_succ, digit_succ, pow_zero, one_mul, ite_eq_right (by omega), add_zero,
        show (x+y)/16 = x/16 by omega]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero => simp [digit]
    | succ k =>
      rw [digit_succ] at hs
      rw [digit_succ, digit_succ, Int.add_mul_ediv_left _ _ (by decide), ih hs]
      simp

private lemma digit_congr {x y : ℤ} (e : x ≡ y [ZMOD 2^40]) {n} (hn : n < 10) :
    digit x n = digit y n := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp e
  rw [digit, digit, show (2:ℤ)^40 = 16^(n+(1+(9-n))) by rw [show _ + _ = 10 by omega]; rfl,
    pow_add, mul_assoc, Int.add_mul_ediv_left _ _ (by positivity), pow_add, pow_one,
    mul_assoc, Int.add_mul_emod_self_left]

private def da (k : J) : ℤ := if k = 0 ∨ k = 5 then 1 else if k = 2 ∨ k = 3 then -1 else 0
private def db (k : J) : ℤ := if k = 1 ∨ k = 2 then 1 else if k = 4 ∨ k = 5 then -1 else 0

private lemma step_mod {d : D} (hd : d < 48) (v : V) :
    ((v.step d).toNat : ℤ) ≡
      v.toNat + 16^(2*d.j.toNat) * da d.k + 16^(2*d.j.toNat+1) * db d.k [ZMOD 2^40] := by
  have bits (j : J) : (j ++ 0#3).toNat = 4*(2*j.toNat) := by revert j; decide +kernel
  rw [V.step, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bits]
  push_cast
  rw [add_assoc]
  apply (Int.mod_modEq _ _).trans
  apply Int.ModEq.add (Int.ModEq.refl _)
  apply (Int.mod_modEq _ _).trans
  rw [pow_mul, show (2:ℤ)^4 = 16 by decide, pow_succ, mul_assoc, ← mul_add, mul_comm]
  apply Int.ModEq.mul (Int.ModEq.refl _)
  revert d; decide +kernel

private lemma digit_extract (v : V) (n : ℕ) :
    ((v.extractLsb' (4*n) 4).toNat : ℤ) = digit v.toNat n := by
  rw [digit, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_mul]
  push_cast; rfl

private lemma v_a (v : V) (i) : ((v.a i).toNat : ℤ) = digit v.toNat (2*i) := by
  rw [V.a, ← digit_extract, ← mul_assoc]; rfl
private lemma v_b (v : V) (i) : ((v.b i).toNat : ℤ) = digit v.toNat (2*i+1) := by
  rw [V.b, ← digit_extract, mul_add, mul_one, ← mul_assoc]; rfl

private lemma safe_add {v : BitVec 4} (hv : SafeCoeff v) {y : ℤ} (hy : -1 ≤ y ∧ y ≤ 1) :
    0 ≤ v.toNat + y ∧ v.toNat + y < 16 := by
  have h : 1 ≤ v.toNat ∧ v.toNat ≤ 14 := by unfold SafeCoeff at hv; revert v; decide +kernel
  omega

lemma V.safe.atIndex {v : V} (hv : v.safe) {i : ℕ} (hi : i < 5) : v.safeAt i := by
  obtain ⟨_,_,_,_,_⟩ := hv
  interval_cases i <;> assumption

private lemma step_coeff {v : V} {d : D} (hd : d < 48) (hs : v.safeAt d.j.toNat)
    {i : ℕ} (hi : i < 5) :
    (((v.step d).a i).toNat : ℤ) = (v.a i).toNat + (if i = d.j.toNat then da d.k else 0) ∧
    (((v.step d).b i).toNat : ℤ) = (v.b i).toNat + (if i = d.j.toNat then db d.k else 0) := by
  have ha := safe_add hs.1 (y := da d.k) (by generalize d.k = k; revert k; decide +kernel)
  have hb := safe_add hs.2 (y := db d.k) (by generalize d.k = k; revert k; decide +kernel)
  rw [v_a] at ha
  rw [v_b] at hb
  have he := digit_update ha (2*d.j.toNat+1)
  rw [ite_eq_right (by omega), add_zero] at he
  rw [← he] at hb
  rw [v_a, v_b, v_a, v_b]
  constructor <;>
    rw [digit_congr (step_mod hd v) (by omega), digit_update hb, digit_update ha] <;>
    omega

lemma ray_add_two (t : ℝ) : ray (t+2) = ray (t+1) - ray t := by
  apply mul_right_cancel₀ (b := ray 1 + 1)
  · intro h
    have : ray 1 = ray 3 := by rw [ray_three]; exact eq_neg_of_add_eq_zero_left h
    exact (by norm_num : (1:ℝ) ≠ 3) (ray_inj (by norm_num) this)
  · rw [sub_mul, mul_add, mul_add, mul_add, ← ray_add, ← ray_add, ← ray_add,
      add_assoc, add_assoc, show (2:ℝ)+1 = 3 by norm_num, show (1:ℝ)+1 = 2 by norm_num,
      ray_add_three]
    simp only [mul_one]; abel

private lemma delta (t : ℝ) {k : J} (hk : k < 6) :
    (da k : ℝ) • ray t + (db k : ℝ) • ray (t+1) = ray (t + k.toNat) := by
  have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide +kernel
  have h4 : t+4 = t+1+3 := by ring
  have h5 : t+5 = t+2+3 := by ring
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [da, db, h4, h5, ray_add_two] <;> abel

lemma displacement_step (α : J → ℝ) {v : V} {d : D} (hl : h l ≤ 5)
    (hv : v.safe) (hd : d.ok l) :
    displacement l α (v.step d) = displacement l α v + ray (α d.j + d.k.toNat) := by
  have hl' : (h l).toNat ≤ 5 := hl
  have hj : d.j.toNat < (h l).toNat := hd.2
  rw [displacement, displacement, ← Finset.sum_ite_eq' (Finset.range (h l).toNat)
    d.j.toNat (fun _ => ray (α d.j + d.k.toNat)) |>.trans (ite_eq_left (Finset.mem_range.mpr hj)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  have ⟨ha,hb⟩ := step_coeff hd.1 (hv.atIndex (hj.trans_le hl')) ((Finset.mem_range.mp hi).trans_le hl')
  have a := congrArg (fun x : ℤ => (x : ℝ)) ha
  have b := congrArg (fun x : ℤ => (x : ℝ)) hb
  push_cast at a b
  rw [a,b]
  split
  next h =>
    subst i
    have hk : d.k < 6 := by exact (by decide +kernel : ∀ d : D, d < 48 → d.k < 6) d hd.1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← delta _ hk]
    simp only [sub_smul, add_smul]; abel
  next => simp

lemma displacement_root (α : J → ℝ) (hl : h l ≤ 5) : displacement l α rootV = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : i < 5 := (Finset.mem_range.mp hi).trans_le hl
  have vals : rootV.a i = 8 ∧ rootV.b i = 8 := by interval_cases i <;> decide
  simp [vals]

lemma V.fixed.atIndex {v : V} (hv : v.fixed l) {i : ℕ} (hi : i < 5) : v.fixedAt l i := by
  obtain ⟨_,_,_,_,_⟩ := hv
  interval_cases i <;> assumption

lemma displacement_fixed (α α' : J → ℝ) {v : V} (hl : h l ≤ 5) (hv : v.fixed l)
    (agree : ∀ j, j < h l → fixedPhase l j → α j = α' j) :
    displacement l α v = displacement l α' v := by
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  have hi' : i < 5 := (Finset.mem_range.mp hi).trans_le hl
  rcases hv.atIndex hi' with hfix | hzero
  · rw [agree]
    · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Finset.mem_range.mp hi
    · unfold fixedPhase
      revert hfix
      generalize moving l = k
      interval_cases i <;> revert k <;> decide +kernel
  · have both : v.b i ++ v.a i = 0x88#8 := by
      rw [V.a, V.b, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]
      exact hzero
    have vals : v.a i = 8 ∧ v.b i = 8 := by
      revert both
      generalize v.a i = a
      generalize v.b i = b
      revert a b; decide +kernel
    simp [vals]

lemma Frame.displ_step (f : Frame H l) {v : V} {d : D} (hl : h l ≤ 5)
    (hv : v.safe) (hd : d.ok l) : f.displ (v.step d) = f.displ v + ray (f.angle d) :=
  displacement_step _ hl hv hd

namespace Model

variable (m : Model H s)

@[simp] lemma point_root (i : s.Slot) : m.point i rootV = m.base := by
  rw [point, Frame.displ, displacement_root _ m.valid.2.1, add_zero]

lemma point_step (i : s.Slot) {v : V} {d : D} (hv : v.safe) (hd : d.ok s.lot) :
    m.point i (v.step d) = m.point i v + ray ((m.frame i).angle d) := by
  rw [point, point, Frame.displ_step _ m.valid.2.1 hv hd, add_assoc]

lemma point_fixed (i i' : s.Slot) {v : V} (hv : v.fixed s.lot) :
    m.point i v = m.point i' v := by
  rw [point, point, Frame.displ, Frame.displ]
  congr 1
  exact displacement_fixed _ _ m.valid.2.1 hv
    fun j h h' => congrArg Phase.α (m.agree i i' j h h')

end Model

end OAI.Geometry.PlaneColoring.Fan
