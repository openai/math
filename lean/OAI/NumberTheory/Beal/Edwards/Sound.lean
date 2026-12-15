module

public import OAI.NumberTheory.Beal.Edwards.Spec

import OAI.NumberTheory.Beal.Edwards.Verify
import OAI.NumberTheory.Beal.Pair.SieveProof
import Mathlib.Tactic.Ring

/-!
# Exclusion of obstructions by the checker

See Form for context/credits.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

lemma preserves : Preserves Diff.val :=
  ⟨Diff.val_zero, Diff.val_add, Diff.val_neg, Diff.val_sub,
    Diff.val_mul, Diff.val_pow, Diff.val_smul⟩

lemma loop_ok {n i : ℕ} {p : ℕ → Bool} (h : loop n p) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) false (loop n p) (p n) = true at h
    cases e : p n
    · rw [e] at h
      contradiction
    rw [e] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih h lt
    · exact e

lemma both_ok {x : ℤ} {p : Diff → Bool} (h : both x.natAbs p) :
    ∃ a : Diff, a.val = x ∧ p a := by
  simp only [both, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  by_cases hx : 0 ≤ x
  · exact ⟨_, by rw [Diff.val_nat, Int.natAbs_of_nonneg hx], h.1⟩
  · exact ⟨-Diff.nat x.natAbs, by rw [preserves.neg, Diff.val_nat]; omega, h.2.resolve_left (by omega)⟩

lemma no_gap {x e r : ℕ} (h : r^e < x^e) (h' : x^e < (r+1)^e) : False := by
  rcases le_or_gt x r with le | lt
  · exact (Nat.pow_le_pow_left le _).not_gt h
  · exact (Nat.pow_le_pow_left lt _).not_gt h'

/-! ## Final tests -/

def decode (v : Form Diff) : Form ℤ := v.map Diff.val

lemma content_dvd (v : Form Diff) (i : Slot) :
    (content v : ℤ) ∣ (decode v).get i := by
  rw [decode, Form.get_map]
  suffices hd : content v ∣ (v.get i).mag by
    rw [Diff.mag_eq] at hd
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd
  have mem : i ∈ slots := by cases i <;> simp [slots]
  unfold content
  generalize slots = xs at mem ⊢
  induction xs with
  | nil => simp at mem
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|hm
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hm)

lemma eval_empty {R : Type} [CommRing R] (m : R) (n : ℕ) :
    (Form.ofFn (fun _ => 0)).eval m n = (0,0) := by
  simp [Form.eval, Form.ofFn, Form.hor10]

lemma content_one (v : Form Diff) (l : Last (decode v)) : content v = 1 := by
  obtain ⟨m,n,_,_,_,b⟩ := l.represents
  let d := content v
  have empty : (decode v).map (Int.cast (R := ZMod d)) = Form.ofFn (fun _ => 0) := by
    refine Form.ext fun i => ?_
    rw [Form.get_map, Form.get_ofFn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact content_dvd v i
  have ee := (intCast_preserves (ZMod d)).eval (decode v) m n
  rw [empty, eval_empty, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at ee
  have hd := Int.dvd_gcd ee.1 ee.2
  rw [b.primitive] at hd
  exact Nat.eq_one_of_dvd_one hd

lemma val_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ((eval v m n).1.val, (eval v m n).2.val) = (decode v).eval m.val n := by
  rw [eval_eq, decode, preserves.eval]

lemma ht_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ht (eval v m n) = height ((decode v).eval m.val n) := by
  rw [← val_eval]
  simp only [ht, Diff.mag_eq, height]

lemma reject_ok (zy : Diff × Diff) (h : reject zy) (b : Bad zy.1.val zy.2.val) : False := by
  obtain ⟨u,hu,eqn⟩ := b.equation
  have hd : (-(zy.1^5 + zy.2^3)).pos = u^4 := by
    rw [Diff.pos_eq, preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow,
      neg_eq_of_add_eq_zero_right eqn, ← Nat.cast_pow, Int.toNat_natCast]
  have hp : zy.1.val.natAbs.gcd zy.2.val.natAbs = 1 := b.primitive
  rw [reject_eq] at h
  simp only [rejectBody, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.ble_eq, not_le, Diff.mag_eq, hd] at h
  rcases h with (((g | e) | e) | e) | gap
  · exact g hp
  · exact b.nonzeroZ (by omega)
  · exact b.nonzeroY (by omega)
  · exact (pow_pos hu _).ne' e
  · exact no_gap gap.1 gap.2

lemma finish_ok (v : Form Diff) (h : finish v) (l : Last (decode v)) : False := by
  simp only [finish, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ht_eval,
    preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_one] at h
  rcases h with (((ne | lt) | lt) | lt) | scan
  · exact ne (content_one v l)
  · exact l.small1.not_gt lt
  · exact l.small2.not_gt lt
  · exact l.small3.not_gt lt
  obtain ⟨m,n,bm,bn,cp,b⟩ := l.represents
  let k := (m+25).toNat
  let t : Diff := ⟨k,25⟩
  have hk : k < 51 := by dsimp [k]; omega
  have et : t.val = m := by dsimp only [t,k,Diff.val]; omega
  have row := loop_ok scan hk
  change loop 16 _ = true at row
  have hh := loop_ok row (show n < 16 by omega)
  change ((t.mag.gcd n != 1) || reject (eval v t n)) = true at hh
  rw [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | r
  · apply ne
    rw [Diff.mag_eq, et]
    exact cp
  · apply reject_ok _ r
    have ee := val_eval v t n
    rw [et] at ee
    rw [← ee] at b
    exact b

/-! ## Recovery -/

lemma recover_ok {w : Form Diff} {d k : Diff} {v : Form ℤ}
    (h : recover w d k) (hd : d.val ≠ 0)
    (eqn : v.scale d.val = (decode w).shear k.val) (l : Last v) : False := by
  let u := shear w k
  have ee : u.map Diff.val = v.scale d.val := by
    simp only [u, shear_eq, preserves.shear, eqn, decode]
  have ev (i : Slot) : (u.get i).val = d.val^i.deg * v.get i := by
    rw [← Form.get_map Diff.val, ee, Form.get_scale]
  have ex (i : Slot) : (u.get i).mag % d.mag^i.deg = 0 := by
    rw [Diff.mag_eq, ev, Int.natAbs_mul, Int.natAbs_pow, Diff.mag_eq, Nat.mul_mod_right]
  simp only [recover, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with (ne | ne) | f
  · exact ne (ex .i11)
  · exact ne (ex .i12)

  have eu : decode (unscale u d) = v := by
    refine Form.ext fun i => ?_
    rw [decode, Form.get_map, unscale, Form.get_ofFn]
    refine Diff.val_quot (by rw [Diff.val_pow]; exact pow_ne_zero _ hd) ?_
    rw [Diff.val_pow, ev]
  apply finish_ok _ f
  show Last (decode (unscale u d))
  rwa [eu]

lemma loop_positive {n : ℕ} {p : ℕ → Bool}
    (h : loop n (fun i => p (i+1))) {i : ℕ} (hi : 0 < i) (bi : i ≤ n) : p i := by
  cases i with
  | zero => omega
  | succ k =>
    have hh := loop_ok h (show k < n from bi)
    exact hh

/-! ## z = 0 -/

lemma zero_impossible {v : Form ℤ} {x y : ℤ} (o : Obstruction v x y 0) : False := by
  have hy := o.nonzero.resolve_left (by simp)
  have ey : y = -v.a1^2 := by simpa using o.hessian
  have ex : x = v.a1^3 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [o.jacobian, ey]
    ring
  have hb : 0 < v.a1 := by
    have nx := o.nonneg
    rw [ex] at nx
    have nn : 0 ≤ v.a1 := (show Odd 3 from ⟨1,rfl⟩).pow_nonneg_iff.mp nx
    exact lt_of_le_of_ne nn fun e => hy (by simp [ey, ← e])

  let b := v.a1.natAbs
  have eb : (b:ℤ) = v.a1 := Int.natAbs_of_nonneg hb.le
  have hz : zeroCase b :=
    loop_positive (p := zeroCase) zero_verified (by omega)
      (by have := o.boundB; dsimp [b]; omega)

  have ed : (-Diff.nat (2*b^2)).val = 2*y := by
    rw [preserves.neg, Diff.val_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, eb, ey, mul_neg]
  have cw : decode (frameY b) = (chartY x y 0).scale 2 := by
    rw [decode, frameY_eq, frameYBody, preserves.scale, preserves.map_chartY]
    simp only [preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_pow, Nat.cast_ofNat,
      eb, ex, ey]

  have bc : v.a2.natAbs < b+1 := by have := o.boundC; dsimp [b]; omega
  simp only [zeroCase] at hz
  have hh := loop_ok hz bc
  simp only [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | s
  · apply ne
    rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
    refine ⟨v.a3, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, eb]
    norm_num
    have rel := o.transvectant
    rw [zero_mul] at rel
    omega
  obtain ⟨k,ek,hk⟩ := both_ok s
  refine recover_ok hk (by rw [ed]; omega) ?_ o.last
  rw [ed, cw, o.recoverY, preserves.neg, preserves.smul, ek, nsmul_eq_mul,
    eb, zero_mul, zero_sub]

/-! ## z ≠ 0 -/

lemma candidates_ok {x : ℕ} {y z : Diff} {v : Form ℤ}
    (h : candidates x y z) (hz : z.val ≠ 0)
    (o : Obstruction v (x:ℤ) y.val z.val) : False := by
  have cw : decode (frameZ (.nat x) y z) = chartZ (x:ℤ) y.val z.val := by
    rw [decode, frameZ_eq, preserves.map_chartZ, Diff.val_nat]
  have bb : v.a1.natAbs < (600+z.mag)/2+1 := by
    rw [Diff.mag_eq]
    have := o.boundB
    omega
  have et : (y + Diff.nat (v.a1.natAbs^2)).mag = z.mag * v.a2.natAbs := by
    rw [Diff.mag_eq, preserves.add, Diff.val_nat, Nat.cast_pow, Int.natAbs_sq, o.hessian,
      sub_add_cancel, Int.natAbs_mul, Diff.mag_eq]
  simp only [candidates_eq, candidatesBody] at h
  have hh := loop_ok h bb
  simp only [et, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.ble_eq] at hh
  rcases hh with (ne | gt) | s
  · exact ne (Nat.mul_mod_right _ _)
  · apply gt
    rw [Diff.mag_eq]
    exact Nat.mul_le_mul_left _ o.boundC
  obtain ⟨b,eb,hb⟩ := both_ok s
  refine recover_ok hb hz ?_ o.last
  rw [cw, eb, o.recoverZ]

lemma test_ok {y z : Diff} {v : Form ℤ} {x : ℤ}
    (h : test y z) (hz : z.val ≠ 0) (o : Obstruction v x y.val z.val) : False := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, x = u := ⟨x.toNat, (Int.toNat_of_nonneg o.nonneg).symm⟩
  have ea : (-(z^5 + y^3)).val = ((u^2 : ℕ):ℤ) := by
    rw [preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow, Nat.cast_pow,
      neg_eq_of_add_eq_zero_right o.syzygy]
  have en : (-(z^5 + y^3)).neg = 0 := by rw [Diff.neg_eq, ea]; omega
  have ep : (-(z^5 + y^3)).pos = u^2 := by rw [Diff.pos_eq, ea, Int.toNat_natCast]
  simp only [test, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ep] at h
  rcases h with (ne | gap) | ⟨eq, hc⟩
  · exact ne en
  · exact no_gap gap.1 gap.2
  rw [(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq] at hc
  exact candidates_ok hc hz o

lemma via_sieve {z : ℕ} {y : ℤ}
    (scan : nonzeroCase z) (hy : y.natAbs ≤ 90000)
    (hp : Pair.HasPower 2 3 (z^5) y) :
    ∃ a : Diff, a.val = y ∧ test a (-Diff.nat z) ∧ test (-a) (.nat z) := by
  let t := (y+90000).toNat
  have ht : t < 180001 := by dsimp [t]; omega
  have ey : y = (t:ℤ) - (90000:ℕ) := by dsimp [t]; omega
  have bit : (mask z).testBit t := by
    unfold mask
    apply Pair.sift_bit _ (Pair.testBit_low ht)
    intro q _
    apply Pair.basic_bit' hp (by omega) ht
    rw [ey]
    simp
  unfold nonzeroCase at scan
  have tests := Pair.allBits_ok scan bit
  rw [zero_add] at tests
  simp only [bothTests, Bool.and_eq_true] at tests
  exact ⟨⟨t,90000⟩, ey.symm, tests⟩

public theorem impossible {v : Form ℤ} {x y z : ℤ} (o : Obstruction v x y z) : False := by
  by_cases hz : z = 0
  · subst z
    exact zero_impossible o
  have scan := loop_positive (p := nonzeroCase) nonzero_verified
    (Int.natAbs_pos.mpr hz) o.boundZ
  rcases le_total 0 z with pos | neg
  · have ez := Int.natAbs_of_nonneg pos
    have p : Pair.HasPower 2 3 (z.natAbs^5) (-y) := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-y)^3 = -(y^3) by ring, sub_neg_eq_add,
        eq_neg_of_add_eq_zero_left o.syzygy, Int.natAbs_neg, Int.natAbs_pow]
    obtain ⟨a,ea,_,h⟩ := via_sieve scan (by simpa using o.boundY) p
    apply test_ok (v := v) (x := x) h (by rwa [Diff.val_nat,ez])
    rwa [Diff.val_nat, ez, preserves.neg, ea, neg_neg]
  · have ez : (z.natAbs : ℤ) = -z := by omega
    have p : Pair.HasPower 2 3 (z.natAbs^5) y := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-z)^5-y^3 = -(z^5+y^3) by ring,
        neg_eq_of_add_eq_zero_right o.syzygy, Int.natAbs_pow]
    obtain ⟨a,ea,h,_⟩ := via_sieve scan o.boundY p
    apply test_ok (v := v) (x := x) h (by rwa [preserves.neg, Diff.val_nat, ez, neg_neg])
    rwa [ea, preserves.neg, Diff.val_nat, ez, neg_neg]

end OAI.NumberTheory.Beal.Edwards.Search
