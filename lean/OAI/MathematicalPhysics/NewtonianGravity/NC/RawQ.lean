module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds

/-!
# Unreduced fractions for NC arithmetic

We use this representation instead of encoding reduced rationals
to avoid needing a parallel algorithm for gcd. Equality of
`RawQ` means the representations are equal; algebraic laws in
general apply only after `RawQ.toRat`. No automatic coercion to ℚ.

Also defines `RunsQ`: computing an exact answer, via some such representation.
See `RawQRuns` for computations on representatives; `RunsQ` for exact answers.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

/-- An integer numerator and a strictly positive denominator. -/
@[ext]
structure RawQ where
  num : ℤ
  den : ℕ
  pos : 0 < den
  deriving DecidableEq, Repr

namespace RawQ

def toRat (q : RawQ) : ℚ := q.num / (q.den : ℚ)

/-- Reduced representative; useful for constants. -/
def ofRat (q : ℚ) : RawQ := ⟨q.num, q.den, q.den_pos⟩

@[simp] theorem toRat_ofRat (q : ℚ) : (ofRat q).toRat = q := q.num_div_den

noncomputable instance : Encode RawQ where
  code q := code (q.num, q.den)
  inj _ _ h :=
    let he := Encode.inj h
    RawQ.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2

theorem code_eq (x : RawQ) : code x = code (x.num, x.den) := rfl

instance : IntCast RawQ := ⟨fun x => ⟨x, 1, Nat.zero_lt_one⟩⟩
instance : NatCast RawQ := ⟨fun x => ((x : ℤ) : RawQ)⟩
instance : Zero RawQ := ⟨((0 : ℤ) : RawQ)⟩
instance : One RawQ := ⟨((1 : ℤ) : RawQ)⟩
instance : Inhabited RawQ := ⟨0⟩

instance : Neg RawQ where
  neg x := ⟨-x.num, x.den, x.pos⟩

instance : InvolutiveNeg RawQ where
  neg_neg _ := RawQ.ext (neg_neg _) rfl

instance : Add RawQ where
  add x y := ⟨x.num * y.den + x.den * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

instance : Sub RawQ := ⟨fun x y => x + -y⟩

instance : Mul RawQ where
  mul x y := ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

instance : Pow RawQ ℕ where
  pow x k := ⟨x.num ^ k, x.den ^ k, pow_pos x.pos k⟩

instance : Inv RawQ where
  inv x := if h : x.num = 0 then 0 else
    ⟨if x.num < 0 then -(x.den : ℤ) else x.den, x.num.natAbs, Int.natAbs_pos.mpr h⟩

instance : Div RawQ := ⟨fun x y => x * y⁻¹⟩

variable (x y : RawQ) (k : ℕ)

@[simp] theorem num_zero : (0 : RawQ).num = 0 := rfl
@[simp] theorem den_zero : (0 : RawQ).den = 1 := rfl

@[simp] theorem num_one : (1 : RawQ).num = 1 := rfl
@[simp] theorem den_one : (1 : RawQ).den = 1 := rfl

@[simp] theorem num_ofNat (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : RawQ).num = ofNat(k) := rfl
@[simp] theorem den_ofNat (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : RawQ).den = 1 := rfl

@[simp] theorem num_natCast (k : ℕ) : (↑k : RawQ).num = k := rfl
@[simp] theorem den_natCast (k : ℕ) : (↑k : RawQ).den = 1 := rfl

@[simp] theorem num_intCast (k : ℤ) : (↑k : RawQ).num = k := rfl
@[simp] theorem den_intCast (k : ℤ) : (↑k : RawQ).den = 1 := rfl

@[simp] theorem num_neg : (-x).num = -x.num := rfl
@[simp] theorem den_neg : (-x).den = x.den := rfl

@[simp] theorem num_add : (x + y).num = x.num * y.den + x.den * y.num := rfl
@[simp] theorem den_add : (x + y).den = x.den * y.den := rfl

@[simp] theorem num_mul : (x * y).num = x.num * y.num := rfl
@[simp] theorem den_mul : (x * y).den = x.den * y.den := rfl

@[simp] theorem num_pow : (x ^ k).num = x.num ^ k := rfl
@[simp] theorem den_pow : (x ^ k).den = x.den ^ k := rfl

theorem sub_def : x - y = x + -y := rfl

theorem div_def : x / y = x * y⁻¹ := rfl

theorem inv_def :
    x⁻¹ = if h : x.num = 0 then 0 else
      ⟨if x.num < 0 then -(x.den : ℤ) else x.den, x.num.natAbs, Int.natAbs_pos.mpr h⟩ := rfl

@[simp] theorem toRat_intCast (n : ℤ) : (n : RawQ).toRat = n := by
  rw [toRat, num_intCast, den_intCast, Nat.cast_one, div_one]

@[simp] theorem toRat_natCast : (k : RawQ).toRat = k :=
  (toRat_intCast k).trans (Int.cast_natCast k)

@[simp] theorem toRat_zero : (0 : RawQ).toRat = 0 := toRat_intCast 0

@[simp] theorem toRat_one : (1 : RawQ).toRat = 1 := toRat_intCast 1

@[simp] theorem toRat_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : RawQ).toRat = ofNat(n) :=
  toRat_natCast n

@[simp] theorem toRat_neg : (-x).toRat = -x.toRat := by
  rw [toRat, toRat, num_neg, den_neg, Int.cast_neg, neg_div]

@[simp] theorem toRat_add : (x + y).toRat = x.toRat + y.toRat := by
  rw [toRat, num_add, den_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Nat.cast_mul, Int.cast_natCast, Int.cast_natCast]
  exact (div_add_div _ _ (Nat.cast_ne_zero.mpr x.pos.ne') (Nat.cast_ne_zero.mpr y.pos.ne')).symm

@[simp] theorem toRat_sub : (x - y).toRat = x.toRat - y.toRat := by
  rw [sub_def, toRat_add, toRat_neg, sub_eq_add_neg]

@[simp] theorem toRat_mul : (x * y).toRat = x.toRat * y.toRat := by
  rw [toRat, num_mul, den_mul, Int.cast_mul, Nat.cast_mul]
  exact (div_mul_div_comm ..).symm

@[simp] theorem toRat_pow : (x ^ k).toRat = x.toRat ^ k := by
  rw [toRat, num_pow, den_pow, Int.cast_pow, Nat.cast_pow]
  exact (div_pow ..).symm

@[simp] theorem toRat_inv : x⁻¹.toRat = x.toRat⁻¹ := by
  rw [inv_def]
  split
  · rename_i h0
    rw [toRat_zero, toRat, h0, Int.cast_zero, zero_div, inv_zero]
  rw [toRat, toRat, inv_div]
  dsimp only
  rw [← Int.cast_natCast x.num.natAbs]
  split
  · rename_i hneg
    rw [show (x.num.natAbs : ℤ) = -x.num by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (neg_nonneg.mpr hneg.le)],
      Int.cast_neg, Int.cast_neg, Int.cast_natCast, neg_div_neg_eq]
  · rename_i hneg
    rw [Int.natAbs_of_nonneg (not_lt.mp hneg), Int.cast_natCast]

@[simp] theorem toRat_div : (x / y).toRat = x.toRat / y.toRat := by
  rw [div_def, toRat_mul, toRat_inv, div_eq_mul_inv]

theorem toRat_le_toRat :
    x.toRat ≤ y.toRat ↔ x.num * y.den ≤ y.num * x.den := by
  refine (div_le_div_iff₀ (Nat.cast_pos.mpr x.pos) (Nat.cast_pos.mpr y.pos)).trans ?_
  refine Iff.trans ?_ (Int.cast_le (R := ℚ))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

theorem toRat_lt_toRat :
    x.toRat < y.toRat ↔ x.num * y.den < y.num * x.den := by
  rw [← not_le, toRat_le_toRat, not_le]

theorem toRat_eq_toRat :
    x.toRat = y.toRat ↔ x.num * y.den = y.num * x.den := by
  rw [le_antisymm_iff, toRat_le_toRat, toRat_le_toRat, ← le_antisymm_iff]

/-- Max bit length. -/
def height : ℕ := max x.num.natAbs.size x.den.size

theorem num_size_le : x.num.natAbs.size ≤ x.height := le_max_left ..

theorem den_size_le : x.den.size ≤ x.height := le_max_right ..

theorem height_pos : 0 < x.height := (Nat.size_pos.mpr x.pos).trans_le x.den_size_le

theorem size_code_le : (code x).size ≤ 2 * (x.height + 1) :=
  (size_code_pair x.num x.den).trans <| Nat.mul_le_mul_left _ <| max_le
    ((size_code_int x.num).trans (Nat.succ_le_succ x.num_size_le))
    (x.den_size_le.trans (Nat.le_succ _))

theorem height_le_size_code : x.height ≤ (code x).size :=
  (max_le_max_right _ (Nat.size_le_size (natAbs_le_code x.num))).trans
    (both_size_le_weave _ _)

theorem height_neg : (-x).height = x.height := by
  rw [height, num_neg, den_neg, Int.natAbs_neg]; rfl

theorem height_zero : (0 : RawQ).height = 1 := rfl

private theorem den_mul_size :
    (x.den * y.den).size ≤ x.height + y.height :=
  (size_mul ..).trans (Nat.add_le_add x.den_size_le y.den_size_le)

theorem height_mul : (x * y).height ≤ x.height + y.height := by
  apply max_le _ (den_mul_size x y)
  rw [num_mul, Int.natAbs_mul]
  exact (size_mul ..).trans (Nat.add_le_add x.num_size_le y.num_size_le)

theorem height_add : (x + y).height ≤ x.height + y.height + 1 := by
  apply max_le _ ((den_mul_size x y).trans (Nat.le_succ _))
  rw [num_add]
  apply (Nat.size_le_size (Int.natAbs_add_le ..)).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (size_add ..).trans <| Nat.succ_le_succ <| max_le
    ((size_mul ..).trans (Nat.add_le_add x.num_size_le y.den_size_le))
    ((size_mul ..).trans (Nat.add_le_add x.den_size_le y.num_size_le))

theorem height_sub : (x - y).height ≤ x.height + y.height + 1 := by
  have h := height_add x (-y)
  rw [height_neg] at h
  exact h

theorem height_inv : x⁻¹.height ≤ x.height := by
  rw [inv_def]
  split
  · rw [height_zero]; exact x.height_pos
  apply max_le _ x.num_size_le
  dsimp only
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact x.den_size_le
  · rw [Int.natAbs_natCast]; exact x.den_size_le

theorem height_div : (x / y).height ≤ x.height + y.height :=
  (height_mul x y⁻¹).trans (Nat.add_le_add_left y.height_inv _)

theorem height_pow : (x ^ k).height ≤ x.height * k + 1 := by
  rw [height, num_pow, den_pow, Int.natAbs_pow]
  exact max_le
    ((size_pow ..).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ x.num_size_le)))
    ((size_pow ..).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ x.den_size_le)))

end RawQ

/-! ## Exact answers by way of representatives -/

open Filter

/-- Producing an exact rational answer, with some choice of unreduced fraction. -/
def RunsQ {α : Type*} (m : Mode) (C : Ctx α) (x : α → ℝ) : Prop :=
  ∃ q : α → RawQ, Runs m C q ∧ x =ᶠ[C.l] (fun a => ((q a).toRat : ℝ))

end OAI.MathematicalPhysics.NewtonianGravity.NC
