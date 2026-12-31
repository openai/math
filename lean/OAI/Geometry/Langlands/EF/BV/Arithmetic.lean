module

public import OAI.Geometry.Langlands.EF.DSLOps
public import OAI.Geometry.Langlands.EF.Word
import Mathlib.Tactic.Ring

/-!
# Trivalent volumes: elementary fixed-width unsigned arithmetic

Rules for `tvolume`. Carry-vector representation via prefix states;
products and unsigned quotient/remainder using stock Lean's bit recurrences.
For EF pure tensor-volume estimates only.
-/

public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.BV

open BitVec
variable {w v : ℕ}

private lemma reads (i : ℕ) : Reads (fun x : BitVec w ↦ x.getLsbD i) := by
  by_cases hi : i < w
  · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
  · exact Or.inr ⟨false, funext fun x ↦ getLsbD_of_ge x i (by omega)⟩

@[tv_rule] lemma tc_getLsbD (i : ℕ) : TC 0 (fun x : BitVec w ↦ x.getLsbD i) :=
  .rewire (fun _ ↦ reads i)

private lemma tc_wire {A : Type} [Bits A] {f : A → BitVec w}
    (h : ∀ i, i < w → Reads (fun x ↦ (f x).getLsbD i)) :
    TC 0 f :=
  .rewire (fun i ↦ h i.val i.isLt)

@[tv_rule] lemma tc_ofBool : TC 0 BitVec.ofBool := by
  refine tc_wire fun i hi ↦ Or.inl ⟨(), funext fun b ↦ ?_⟩
  rw [getLsbD_ofBool, show i = 0 by omega]
  rfl

@[tv_rule] lemma tc_setWidth : TC 0 (fun x : BitVec w ↦ x.setWidth v) := by
  refine tc_wire fun i hi ↦ ?_
  simp only [getLsbD_setWidth, hi, decide_true, Bool.true_and]
  exact reads i

@[tv_rule] lemma tc_append : TC 0 (fun x : BitVec w × BitVec v ↦ x.1 ++ x.2) := by
  refine tc_wire fun i hi ↦ ?_
  simp only [getLsbD_append]
  by_cases h : i < v
  · simp only [ite_eq_left h]
    exact Or.inl ⟨Sum.inr ⟨i, h⟩, rfl⟩
  · simp only [ite_eq_right h]
    exact Or.inl ⟨Sum.inl ⟨i-v, by omega⟩, rfl⟩

@[tv_rule] lemma tc_shiftLeft (n : ℕ) : TC 0 (fun x : BitVec w ↦ x <<< n) := by
  refine tc_wire fun i hi ↦ ?_
  by_cases h : i < n
  · exact Or.inr ⟨false, funext fun x ↦ by rw [getLsbD_shiftLeft]; simp [h]⟩
  · simp only [getLsbD_shiftLeft, hi, h, decide_true, decide_false, Bool.not_false, Bool.true_and]
    exact reads _

@[tv_rule] lemma tc_ushiftRight (n : ℕ) : TC 0 (fun x : BitVec w ↦ x >>> n) := by
  refine tc_wire fun i hi ↦ ?_
  simp only [getLsbD_ushiftRight]
  exact reads _

@[expose] def ofBits (x : Fin w → Bool) : BitVec w := bits.symm x

lemma ofBits_eq {x : Fin w → Bool} {y : BitVec w} (hy : ∀ i, x i = y.getLsbD i.val) :
    ofBits x = y :=
  bits.symm_apply_eq.mpr (funext hy)

@[tv_rule] lemma tc_ofBits : TC 0 (@ofBits w) :=
  TC.ofBits

@[tv_rule] lemma tc_not : TC (2*w) (fun x : BitVec w ↦ ~~~x) := by
  refine TC.congr (f := fun x ↦ ofBits fun i ↦ !x.getLsbD i) ?_ ?_
  · tvolume
    simp [finsum_eq_sum_of_fintype, mul_comm]
  · intro x
    exact ofBits_eq fun i ↦ by rw [getLsbD_not]; simp only [i.isLt, decide_true, Bool.true_and]

private def carries (c : Bool) (x y : BitVec w) (i : Fin (w+1)) :=
  carry i x y c

private lemma tc_carries (c : Bool) :
    TC (w*10) (fun x : BitVec w × BitVec w ↦ carries c x.1 x.2) := by
  rw [← zero_add (w*10)]
  let f (x : BitVec w × BitVec w) (b : Bool) (i : Fin w) :=
    Bool.atLeastTwo (x.1.getLsbD i) (x.2.getLsbD i) b
  have h (i : Fin w) : TC 10 (fun y : (BitVec w × BitVec w) × Bool ↦ f y.1 y.2 i) := by
    unfold f Bool.atLeastTwo
    tvolume
    decide
  refine (TC.states (f := f) (.rewire (.const c)) h).congr fun x ↦ ?_
  ext i
  induction i using Fin.induction with
  | zero =>
    rw [states_zero]; exact carry_zero.symm
  | succ i ih =>
    rw [states_succ, ih]
    exact (carry_succ ..).symm

@[tv_rule] lemma tc_add :
    TC (14*w) (fun x : BitVec w × BitVec w ↦ x.1 + x.2) := by
  refine TC.congr (f := fun x ↦
    let c := carries false x.1 x.2
    ofBits fun i ↦ x.1.getLsbD i ^^ (x.2.getLsbD i ^^ c i.castSucc)) ?_ ?_
  · tvolume [@tc_carries]
    simp [finsum_eq_sum_of_fintype]
    omega
  · intro x
    exact ofBits_eq fun i ↦ (getLsbD_add i.isLt _ _).symm

@[tv_rule] lemma tc_neg : TC (16*w) (fun x : BitVec w ↦ -x) := by
  simp only [neg_eq_not_add]
  tvolume
  omega

@[tv_rule] lemma tc_sub : TC (30*w) (fun x : BitVec w × BitVec w ↦ x.1 - x.2) := by
  simp only [BitVec.sub_eq_add_neg]
  tvolume
  omega

@[tv_rule] lemma tc_ule : TC (12*w) (fun x : BitVec w × BitVec w ↦ x.1.ule x.2) := by
  simp only [ule_eq_carry]
  change TC _ (fun x : BitVec w × BitVec w ↦ carries true x.2 (~~~x.1) (Fin.last w))
  tvolume [@tc_carries]
  omega

@[tv_rule] lemma tc_ult : TC (12*w + 2) (fun x : BitVec w × BitVec w ↦ x.1.ult x.2) := by
  simp only [ult_eq_not_carry, ← ule_eq_carry]
  tvolume
  omega

private lemma tc_mulRec (s : ℕ) :
    TC (3*w + 17*w*s) (fun x : BitVec w × BitVec w ↦ x.1.mulRec x.2 s) := by
  induction s with
  | zero =>
    simp only [mulRec_zero_eq, ← Bool.cond_eq_ite]
    tvolume
    simp
  | succ s ih =>
    rw [Nat.mul_succ]
    simp only [mulRec_succ_eq, ← Bool.cond_eq_ite]
    tvolume [ih]
    rw [width_bitVec]
    omega

@[tv_rule] lemma tc_mul :
    TC (17*(w+1)^2) (fun x : BitVec w × BitVec w ↦ x.1 * x.2) := by
  simp only [mul_eq_mulRec]
  refine (tc_mulRec w).mono ?_
  ring_nf
  omega

@[tv_rule] lemma tc_shiftConcat : TC 0 (fun x : BitVec w × Bool ↦ x.1.shiftConcat x.2) := by
  change TC 0 (fun x : BitVec w × Bool ↦ (x.1 ++ ofBool x.2).setWidth w)
  tvolume
  decide

local notation "W" => BitVec w

private def loop (m i j : ℕ) (x : (W × W) × W × W) : W × W :=
  let t := divRec m ⟨x.1.1, x.1.2⟩ ⟨i, j, x.2.1, x.2.2⟩
  (t.q, t.r)

private lemma tc_loop (m i j : ℕ) : TC (m * (48*w + 2)) (@loop w m i j) := by
  induction m generalizing i j with
  | zero =>
    rw [Nat.zero_mul]
    exact TC.snd
  | succ m ih =>
    refine TC.congr (f := fun x ↦
      let d := x.1.2
      let q := x.2.1
      let r := x.2.2.shiftConcat (x.1.1.getLsbD (i-1))
      loop m (i-1) (j+1) (x.1, bif r.ult d then (q.shiftConcat false, r)
                                       else (q.shiftConcat true, r-d))) ?_ ?_
    · tvolume [ih]
      rw [width_prod, width_bitVec, Nat.succ_mul m]
      omega
    · intro x
      simp only [loop, divRec_succ', Bool.cond_eq_ite, ult_iff_lt]
      split <;> rfl

private lemma tc_quot_rem :
    TC (48*(w+1)^2) (fun x : BitVec w × BitVec w ↦ (x.1 / x.2, x.1 % x.2)) := by
  refine TC.congr (f := fun x ↦
    bif (0#w).ult x.2 then loop w w 0 (x, 0#w, 0#w) else (0#w, x.1)) ?_ ?_
  · tvolume [@tc_loop]
    rw [width_prod, width_bitVec]
    ring_nf
    omega
  · intro x
    simp only [Bool.cond_eq_ite, ult_iff_lt]
    split
    next h =>
      exact Prod.ext (udiv_eq_divRec h).symm (umod_eq_divRec h).symm
    next h =>
      have e : x.2 = 0#w := by
        apply BitVec.eq_of_toNat_eq
        change ¬ 0 < x.2.toNat at h
        exact Nat.eq_zero_of_not_pos h
      rw [e, udiv_zero, umod_zero]

@[tv_rule] lemma tc_div :
    TC (48*(w+1)^2) (fun x : BitVec w × BitVec w ↦ x.1 / x.2) :=
  (TC.fst.comp tc_quot_rem).mono (by omega)

@[tv_rule] lemma tc_mod :
    TC (48*(w+1)^2) (fun x : BitVec w × BitVec w ↦ x.1 % x.2) :=
  (TC.snd.comp tc_quot_rem).mono (by omega)

end OAI.Geometry.Langlands.EF.BV
