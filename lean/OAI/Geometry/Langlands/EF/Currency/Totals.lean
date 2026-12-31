module

public import OAI.Geometry.Langlands.EF.Currency.Parallel
public import OAI.Geometry.Langlands.EF.CurrencyVolume
import OAI.Geometry.Langlands.EF.BV.Arithmetic
import Mathlib.Algebra.BigOperators.Fin
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Ring

/-!
Checking bin and shift totals by threshold comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

private lemma tv_threshold {d : ℕ} {lo hi : BitVec d} (hd : 0 < d) :
    TV (26*d) (fun x : BitVec d => iv (lo.toNat ≤ x.toNat ∧ x.toNat < hi.toNat)) := by
  have check (k : BitVec d) (b : Bool) :
      TV (13*d) (fun x => iv (k.ule x = b)) :=
    (tv_eq (tc_pre BV.tc_ule (.pair (.const k) .id)) (.const b)).mono
      (by rw [width_bool]; omega)
  rw [show 26*d = 13*d + 13*d by omega]
  exact (tv_and (check lo true) (check hi false)).congr (fun x => by
    rw [← Bool.not_eq_true, BitVec.ule_iff_le, BitVec.le_def,
      BitVec.ule_iff_le, BitVec.le_def, not_le])

private lemma tv_bin {d n b : ℕ} (hd : 0 < d) (hn : 0 < n) (h : b*n < 2^d) :
    TV (26*d) (fun x : BitVec d => iv (b = x.toNat / n + 2)) := by
  by_cases hb : b < 2
  · refine (TV.zero.mono (by omega)).congr (fun x => ?_)
    exact (ite_eq_right (Nat.ne_of_lt (hb.trans_le (Nat.le_add_left ..)))).symm
  let lo := BitVec.ofNatLT (w := d) ((b-2)*n)
    ((Nat.mul_le_mul_right _ (by omega : b-2 ≤ b)).trans_lt h)
  let hi := BitVec.ofNatLT (w := d) ((b-1)*n)
    ((Nat.mul_le_mul_right _ (by omega : b-1 ≤ b)).trans_lt h)
  refine (tv_threshold (lo := lo) (hi := hi) hd).congr
    (fun x => congrArg iv (propext ?_))
  change (b-2)*n ≤ _ ∧ _ < (b-1)*n ↔ _
  rw [← Nat.div_lt_iff_lt_mul hn, ← Nat.le_div_iff_mul_le hn]
  omega

private lemma tc_acc (r d : ℕ) {m : ℕ} (f : BitVec m → ℕ) :
    TC ((14 + lookBit m) * (r*d))
      (fun μ : MetaRows r m => BitVec.ofNat d (∑ᶠ i, f (μ i))) := by
  induction r with
  | zero =>
    simp only [finsum_eq_sum_of_fintype, Fin.sum_univ_zero, zero_mul, mul_zero]
    exact .rewire (.const _)
  | succ r ih =>
    have step := BV.tc_add.comp (.pair
      (tc_pre (tc_lookup (fun x => BitVec.ofNat d (f x)))
        (.eval (A := fun _ : Fin (r+1) => BitVec m) 0))
      (tc_pre ih (.pi fun i => .eval i.succ)))
    refine (step.mono (by rw [width_bitVec, width_bitVec]; exact le_of_eq (by ring))).congr ?_
    intro μ
    rw [← BitVec.ofNat_add]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [Fin.sum_univ_succ]

namespace Pattern.Batch

variable {V D J : Type} {p : Pattern V D J} {U m : ℕ} {ε : ℝ}
    (a : p.Batch U ε m) {r d : ℕ}

def markCost (V J : Type) (m : ℕ) : ℕ :=
  2 * (15 + lookBit m) + Nat.card (Links V J) * (40 + lookBit m)

structure Fits (r d : ℕ) : Prop where
  pos : 0 < r*m
  dpos : 0 < d
  bound : (U+2) * (r*m) < 2^d
  level (μ : MetaRows r m) : level (a.totalShift μ) < 2^d

lemma tv_check [Finite V] [Finite J] (c : p.Bin U) (h : a.Fits r d) :
    TV (markCost V J m * (r*d))
      (fun x : Shift d × MetaRows r m => iv (a.Check c x.1 x.2)) := by
  have hr : d ≤ r*d := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h.pos)
  rw [markCost, add_mul, mul_assoc (Nat.card _)]
  refine tv_and ?_ (tv_all fun e => ?_)
  · -- Compute shift at word width.
    let shift (μ : MetaRows r m) : Shift d :=
      (.ofNat d (a.totalShift μ).1, .ofNat d (a.totalShift μ).2)
    have tc : TC ((14 + lookBit m)*(r*d) + (14 + lookBit m)*(r*d)) shift := by
      simp only [shift, totalShift, FS.fst_sum, FS.snd_sum]
      exact .pair (tc_acc _ _ (fun x => (a.ticket x).shift.1))
        (tc_acc _ _ (fun x => (a.ticket x).shift.2))
    refine ((tv_eq (tc_pre tc .snd) (.fst (α := Shift d))).mono ?_).congr ?_
    · simp only [Shift, width_prod, width_bitVec]
      refine (Nat.add_le_add_left (Nat.add_le_add hr hr) _).trans ?_
      exact le_of_eq (by ring)
    · intro x
      apply congrArg iv
      have hx := h.level x.2
      unfold level at hx
      apply propext
      rw [Prod.ext_iff, Prod.ext_iff (x := a.totalShift x.2), ← BitVec.toNat_inj,
        ← BitVec.toNat_inj (x := (shift x.2).2)]
      simp only [shift, offset, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have tc := tc_acc r d (fun x => (a.ticket x).load e)
    have test := tv_bin h.dpos h.pos
      ((Nat.mul_le_mul_right _ (c.le e)).trans_lt h.bound)
    refine ((test.comp tc).rewire Rewire.snd |>.mono ?_).congr ?_
    · refine (Nat.add_le_add_right (Nat.mul_le_mul_left 26 hr) _).trans ?_
      exact le_of_eq (by ring)
    · intro x
      have small : a.total x.2 e < 2^d :=
        ((a.fits x.2).width e).trans_lt (by
          rw [mul_comm _ U]
          exact (Nat.mul_le_mul_right _ (Nat.le_add_right U 2)).trans_lt h.bound)
      unfold total at small ⊢
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

end Pattern.Batch

end OAI.Geometry.Langlands.EF.Currency
