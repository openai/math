module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refund
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Drop.DropOp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open P2 Pole

namespace Drop

lemma funds : ∃ r, Refund.Frugal r ∧ ∀ k, 1 ≤ k → (r k).Pays k k 0 := by
  simpa using Refund.bulk (A:=1) le_rfl (p:=0) (by intro; simp) le_rfl

/-- Refund used by the drop at ratio k. The dyadic loss and gain scales
both use multiplier 4c. -/
def refund := funds.choose

lemma frugal : Refund.Frugal refund := funds.choose_spec.1

lemma pays {k : ℕ} (hk : 1 ≤ k) : (refund k).Pays k k 0 := funds.choose_spec.2 k hk

def loss (k) := 4 * (refund k).c

lemma one_le_loss (k) : 1 ≤ loss k := by
  unfold loss; linarith [(refund k).one_le]

variable (d : Drop) (i : Fin (d.k-1))

def center := d.point Qbar (refund d.k).n (loss d.k) i

lemma center_ne : d.center i ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr (refund d.k).pos.ne') (Nat.cast_ne_zero.mpr (by positivity))

def amt := loss d.k * d.a

lemma amt_pos : 0 < d.amt := mul_pos (zero_lt_one.trans_le (one_le_loss _)) d.a_pos

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

def Z := atBase (.finite two)

def fee := (32*d.amt) • Z

def lag := d.fee - d.amt • H

lemma fee_nonneg : 0 ≤ d.fee :=
  smul_nonneg (mul_nonneg (by norm_num) d.amt_pos.le) (atBase_nonneg _)

lemma lag_le_fee : d.lag ≤ d.fee :=
  sub_le_self _ (smul_nonneg d.amt_pos.le H_nonneg)

private lemma dyad (j : ℕ) : growth ((2 ^ j : Qbar)⁻¹) =
    (j * Real.log 2 : ℝ) • (Z - H) := by
  rw [growth_inv, growth_pow,
    show growth 2 = Real.log 2 • (H - Z) from by simpa [Z,two] using growth_prime two,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← smul_neg,neg_sub]

lemma tariff_le :
    d.r.tariff (d.target i) (d.center i) ≤ (16*d.amt) • Z - d.amt • H := by
  have hd := one_le_loss d.k
  have h := pays (k:=d.k) d.r.m_pos d.r rfl _ (d.target_le i)
  rw [smul_zero,add_zero,d.mul_s] at h
  rw [center,point,div_eq_mul_inv]
  push_cast
  apply (d.r.tariff_mul (Nat.cast_ne_zero.mpr (refund d.k).pos.ne')
    (inv_ne_zero (pow_ne_zero _ (by norm_num))) _).trans
  apply (add_le_add_left h _).trans
  rw [Ruler.chargePole,dyad,Z]
  rintro (x|t)
  · simp only [Pole.add_apply, smul_apply, sub_apply, map_apply, H_inl, atBase_inl]
    split
    · rename_i hx
      have := d.charge_arch i (D := loss d.k) (C := (refund d.k).c) (N:=0)
        (by linarith) (by unfold loss; linarith) (by linarith)
      simpa [show x.base = _ from hx, amt] using this
    · split
      · simpa [amt,mul_assoc] using d.charge_two i hd le_rfl
      · simp
  · simp [H]

open CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {W : Pole ⥤ C} (O : Marker.Ops Qbar (Motion W W))

def factor (k) := (refund k).n ^ 2

lemma factor_pos (k) : 0 < factor k := pow_pos (refund k).pos _

/-- The inner jump operator. -/
def jump := d.lower O (refund d.k).n (loss d.k)

/-- How it differs from a multiple of the identity. -/
def laggard := d.delayed O (refund d.k).n (loss d.k)

lemma laggard_eq : d.laggard O = factor d.k - d.jump O := (sub_sub_cancel ..).symm

variable {O} (c : Marker.Costs O Motion.Admits)
include c

lemma laggard_admits : (d.laggard O).Admits d.lag := by
  have h (b) : (d.hueOp O (refund d.k).n (loss d.k) b).Admits
      ((16*d.amt) • Z - d.amt • H) :=
    Motion.Admits.sum (fun j _ => ((d.r.dial_admits c (d.target_le j) (d.center_ne j)).mono
      (d.tariff_le j)).nsmul _)
  rw [lag,fee]
  refine .sub (((h false).nsmul _ |>.add ((h true).nsmul _)).mono ?_)
    (((h true).mul (h false)).mono ?_)
  · exact sub_le_sub_right (smul_le_smul_of_nonneg_right (by linarith [d.amt_pos])
      (atBase_nonneg _)) _
  · rw [sub_add_sub_comm, ← add_smul, show 16*d.amt+16*d.amt = 32*d.amt by ring]
    exact sub_le_sub_left (le_add_of_nonneg_right (smul_nonneg d.amt_pos.le H_nonneg)) _

lemma jump_admits : (d.jump O).Admits d.fee := by
  refine .sub (.mono ?_ d.fee_nonneg) ((d.laggard_admits c).mono d.lag_le_fee)
  simpa only [factor,nsmul_one] using
    (Motion.Admits.one (F:=W)).nsmul (factor d.k)

lemma plays_jump {good : Qbar → Prop} (rat : ∀ z : ℚ, good z) :
    O.Plays good (d.jump O) d.interval 0 := by
  refine d.plays_lower _ _ c.laws c.full (refund d.k).pos ?_
  intro i
  simpa [point] using rat ((refund d.k).n / 2^d.power i (loss d.k))

end Drop

/-- Outer exchange constants. -/
structure Recoup where
  F : Pole
  K : ℝ
  pin : F.IsPin
  nonneg : 0 ≤ F
  one_le : 1 ≤ K

/-- Separation tolerance parameter. -/
structure Thin where
  δ : ℝ
  pos : 0 < δ
  le : δ ≤ 1/2

namespace Recoup

variable (r : Recoup)

def samples (k : ℕ) := ⌈r.K⌉₊ * k

lemma funds : ∃ f, Refund.Frugal f ∧ ∀ k, 1 ≤ k → (f k).Pays k (r.samples k) r.F :=
  Refund.bulk (Nat.ceil_pos.mpr (zero_lt_one.trans_le r.one_le)) r.pin r.nonneg

def refund := r.funds.choose
lemma frugal : Refund.Frugal r.refund := r.funds.choose_spec.1
lemma pays {k : ℕ} (hk : 1 ≤ k) : (r.refund k).Pays k (r.samples k) r.F :=
  r.funds.choose_spec.2 k hk

variable (d : Drop) (t : Thin)

def ruler : Ruler where
  m := r.samples d.k
  s := d.a / d.k
  e := d.a / d.k * t.δ
  m_pos := Nat.mul_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le r.one_le)) (by exact d.r.m_pos)
  e_pos := mul_pos d.ratio_pos t.pos
  e_le := by linarith [mul_le_mul_of_nonneg_left t.le d.ratio_pos.le]

lemma reach : r.K * d.a ≤ (r.ruler d t).band.snd := by
  let s := r.ruler d t
  have : r.K * d.a ≤ s.m * s.s := by
    apply (mul_le_mul_of_nonneg_right (Nat.le_ceil _) d.a_pos.le).trans
    change _ ≤ ((↑(⌈r.K⌉₊ * d.k) : ℝ) * d.r.s)
    rw [Nat.cast_mul, mul_assoc, d.mul_s]
  change _ ≤ (s.m+1:ℝ)*s.s - s.e
  linarith [s.e_le,s.s_pos]

def low : NonemptyInterval ℝ :=
  ⟨(d.a/d.k,(1-t.δ)*d.a), by
    apply le_trans (b := d.a/2)
    · exact div_le_div_of_nonneg_left d.a_pos.le (by norm_num) (by exact_mod_cast d.k_ge)
    · linarith [mul_le_mul_of_nonneg_right t.le d.a_pos.le]⟩

def high : NonemptyInterval ℝ :=
  ⟨(d.a,r.K*d.a), le_mul_of_one_le_left d.a_pos.le r.one_le⟩

lemma low_le : low d t ≤ (r.ruler d t).band :=
  ⟨le_rfl,(mul_le_mul_of_nonneg_right (by linarith [r.one_le,t.pos]) d.a_pos.le).trans
    (r.reach d t)⟩

lemma high_le : r.high d ≤ (r.ruler d t).band := ⟨d.ratio_le, r.reach d t⟩

lemma away : (r.ruler d t).Away (low d t) (r.high d) := by
  left
  change (1-t.δ)*d.a + d.a/d.k*t.δ ≤ d.a
  linarith [mul_le_mul_of_nonneg_right d.ratio_le t.pos.le]

def base := ((r.refund d.k).c * d.a) • H
def fee := r.base d - d.a • r.F

lemma base_nonneg : 0 ≤ r.base d :=
  smul_nonneg (mul_nonneg (zero_le_one.trans (r.refund d.k).one_le) d.a_pos.le) H_nonneg

lemma fee_le : r.fee d ≤ r.base d := sub_le_self _ (smul_nonneg d.a_pos.le r.nonneg)

lemma center_ne : ((r.refund d.k).n : Qbar) ≠ 0 :=
  Nat.cast_ne_zero.mpr (r.refund d.k).pos.ne'

lemma tariff_le : (r.ruler d t).tariff (low d t) (r.refund d.k).n ≤ r.fee d := by
  have h := r.pays (k:=d.k) d.r.m_pos _ rfl _ (r.low_le d t)
  rw [show (d.k:ℝ)*(r.ruler d t).s = d.a from d.mul_s] at h
  rw [fee, le_sub_iff_add_le, base, mul_comm]
  exact h

open CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {W : Pole ⥤ C} (O : Marker.Ops Qbar (Motion W W))

def highOp := (r.ruler d t).dial O (low d t) (r.refund d.k).n
def lowOp := (r.refund d.k).n - r.highOp d t O

variable {O} (c : Marker.Costs O Motion.Admits)
include c

lemma high_admits : (r.highOp d t O).Admits (r.fee d) :=
  ((r.ruler d t).dial_admits c (r.low_le d t) (r.center_ne d)).mono (r.tariff_le d t)

lemma low_admits : (r.lowOp d t O).Admits (r.base d) := by
  refine .sub (.mono ?_ (r.base_nonneg d)) ((r.high_admits d t c).mono (r.fee_le d))
  rw [← nsmul_one]
  exact .nsmul .one _

variable {good : Qbar → Prop}

lemma high_plays : O.Plays good (r.highOp d t O) (r.high d) 0 :=
  (r.ruler d t).plays_away c.laws c.full _ (r.high_le d t) (r.away d t) _

lemma low_plays (hn : ∀ n : ℕ, good n) : O.Plays good (r.lowOp d t O) (low d t) 0 := by
  have play := (r.ruler d t).plays c.laws c.full _ (r.low_le d t) _ (r.center_ne d) (hn _)
  simpa [lowOp, highOp] using (Marker.Ops.Plays.natCast (r.refund d.k).n).sub play

end Recoup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
