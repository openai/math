module

public import OAI.NumberTheory.Beal.Klein.SieveSyzygy
import OAI.NumberTheory.Beal.Klein.SieveCommonProof

/-! # Soundness of the syzygy sieve -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
open OAI.NumberTheory.Beal.Pair

variable {q h t j : ℤ}

private theorem residue_eq {p : ℕ} {x y : ℤ} (he : (x : ZMod p) = y) :
    residue p x = residue p y :=
  congrArg Int.toNat ((ZMod.intCast_eq_intCast_iff x y p).mp he)

private theorem local_bit {n k mask i : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hi : i < width) (hm : maskTest n k mask q h (tval i)) :
    (localRow n k mask q h).testBit i := by
  have hh : residue n (residue n h) = residue n h :=
    residue_eq (by rw [Int.cast_natCast, cast_res hn])
  have ht : residue k (tval (i%k)) = residue k (tval i) :=
    residue_eq (by simp [tval])
  rw [localRow, memo_eq]
  apply tile_bit hk hi
  apply bits_bit (Nat.mod_lt i hk)
  rw [maskTest, hh, ht]
  exact hm

private theorem initial_bit {i : ℕ} (hi : i < width)
    (ha : allowed q h (tval i)) : (initial q h).testBit i := by
  simp only [initial, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact local_bit (by decide) (by decide) hi ha.1
  · exact local_bit (by decide) (by decide) hi ha.2.1
  · exact local_bit (by decide) (by decide) hi ha.2.2

private theorem square_bit {p a : ℕ} (hp : 0 < p)
    (he : (a : ZMod p) = (j : ZMod p)^2) : (squares p).testBit (a%p) := by
  have : NeZero p := ⟨hp.ne'⟩
  let r := (j : ZMod p).val
  have hr : r < p := ZMod.val_lt _
  have hr' : (r : ZMod p) = j := ZMod.natCast_zmod_val _
  have h : a%p = r^2 % p := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, he, Nat.cast_pow, hr']
  unfold squares
  apply unionBit hr
  rw [h, Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

private theorem row_bit {p i : ℕ} (hp : 0 < p) (hi : i < width)
    (he : j^2 = InvData.rhs q h (tval i)) : (row p q h).testBit i := by
  rw [row, memo_eq]
  apply tile_bit hp hi
  rw [cell_eq]
  unfold cellSlow
  apply bits_bit (Nat.mod_lt i hp)
  apply square_bit (j := j) hp
  rw [← Int.cast_pow, he]
  simp [poly, cast_res hp, InvData.rhs, tval, sub_eq_add_neg]

private theorem sieve_bit {i : ℕ} (hi : i < width) (ha : allowed q h (tval i))
    (he : j^2 = InvData.rhs q h (tval i)) : (sieve q h).testBit i := by
  unfold sieve
  apply sift_bit _ (initial_bit hi ha)
  intro p _
  exact row_bit (by omega) hi he

private theorem lookup_ok {a : InvData ℤ} {t : Tree (InvData ℤ)}
    (hl : lookup a t) : a ∈ t := by
  change t.has a
  induction t with
  | leaf b =>
    change decide (a = b) = true at hl
    rw [Tree.has]
    exact of_decide_eq_true hl
  | node l r il ir =>
    change (if key a ≤ pivot l then lookup a l else lookup a r) = true at hl
    rw [Tree.has]
    split at hl
    · exact .inl (il hl)
    · exact .inr (ir hl)

private theorem known_ok {a : InvData ℤ} (hk : known a) :
    a ∈ candidates ∨ a ∈ exceptions := by
  rw [known, Bool.or_eq_true, decide_eq_true_eq] at hk
  exact hk.imp_left lookup_ok

public theorem sound (hr : Run) : SiftGoal := by
  rintro ⟨q,h,t,j⟩
  dsimp only
  intro hq hh ht₀ ht₁ hj he ha

  have hc : checkRow q h = true := by
    let k := (q+6).toNat
    let l := (h+124).toNat
    have hk : k ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hl : l < 249 := by omega
    unfold Run at hr
    have hr' := tasks_ok hr hk
    unfold checkQ at hr'
    have hr'' := loop_ok hr' hl
    rw [show (k : ℤ) - 6 = q by omega, show (l : ℤ) - 124 = h by omega] at hr''
    exact hr''

  obtain ⟨i,hi,rfl⟩ : ∃ i < width, tval i = t :=
    ⟨(t+163840).toNat, by unfold width; omega, by unfold tval; omega⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k : ℤ) = j :=
    ⟨j.toNat, Int.toNat_of_nonneg hj⟩
  have hb := sieve_bit hi ha he
  unfold checkRow at hc
  have hp := allBits_ok hc hb
  rw [zero_add] at hp
  unfold exactTest at hp
  exact known_ok (ifPower_ok hp (by decide) he)

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
