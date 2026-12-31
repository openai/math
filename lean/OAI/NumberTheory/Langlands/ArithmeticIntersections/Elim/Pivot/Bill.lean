module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Grading bills

Adding syntactic intersection bonuses to the grading budget.
A child inherits a book whose references contain the grades of the
references (cylindrically). Thus bonuses in the grading bill
may be paid by the inherited bonuses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot

open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} [W.Complete] {A B : C} {T : Trial S I W}

section Bonus

variable (p : Pivot T B) (J : CutTilt (W.pred A)) (z : W.pred (B ⊗ₒ A))

/-- Bin's share of bonuses. -/
def bonus (s : Slab) : ℝ :=
  (J.map fun r => r.1 * p.bin s (z ⊓ W.ten.lcyl B r.2)).sum

@[simp] theorem bonus_nil (s) : p.bonus [] z s = 0 := by simp [bonus]

@[simp] theorem bonus_cons (r : ℝ≥0 × W.pred A) (s) :
    p.bonus (r :: J) z s = r.1 * p.bin s (z ⊓ W.ten.lcyl B r.2) + p.bonus J z s := by
  simp [bonus]

@[simp] theorem bonus_concat (s t : Slab) (h) :
    p.bonus J z (s.concat t h) = p.bonus J z s + p.bonus J z t := by
  induction J with
  | nil => simp
  | cons r J ih =>
    simp only [bonus_cons, bin_concat, ih]
    ring

theorem bonus_zero (s) (h : p.mass s = 0) : p.bonus J z s = 0 := by
  induction J with
  | nil => simp
  | cons r J ih => simp [ih, p.bin_zero _ _ h]

theorem bonus_whole :
    p.bonus J z Slab.whole = (J.refMap (W.ten.lcyl B)).bonus z := by
  induction J with
  | nil => simp
  | cons r J ih => simp [ih]

theorem bonus_whole_lcyl (u : W.pred A) :
    p.bonus J (W.ten.lcyl B u) Slab.whole = W.mass B * J.bonus u := by
  induction J with
  | nil => simp
  | cons r J ih =>
    rw [CutTilt.bonus_cons, bonus_cons, ← W.ten.lcyl_inf, bin_whole, W.rk_lcyl, ih]
    ring

end Bonus

variable {p : Pivot T B}

namespace Budget

variable (d : p.Budget) (x : S.sym A) (J : CutTilt (W.pred A))
  (z : W.pred (B ⊗ₒ A))

/-- Bin's bill, in unnormalized units: grade earnings required. -/
def bill (s : Slab) : ℝ :=
  s.diff (d.reserve x z) + p.bonus J z s

@[simp] theorem bill_concat (s t : Slab) (h) :
    d.bill x J z (s.concat t h) = d.bill x J z s + d.bill x J z t := by
  unfold bill
  rw [Slab.diff_concat, bonus_concat, add_add_add_comm]

theorem bill_null (s) (hz : T.price.Rational z) (hs : p.mass s = 0) :
    d.bill x J z s ≤ 0 := by
  rw [bill, bonus_zero _ _ _ _ hs, add_zero]
  exact d.null s hs x z hz

theorem le_bill (hz : T.price.Rational z) :
    T.price.pay (S.tensor p.label x) z +
      CutTilt.bonus (p.tilt.refMap (W.ten.cyl A) ++ J.refMap (W.ten.lcyl B)) z -
        p.pair z ≤ d.bill x J z Slab.whole := by
  have h := d.total x z hz
  rw [p.cylDegree_toReal _ _ hz] at h
  rw [bill, bonus_whole, CutTilt.bonus_append, Pricing.pay, ← add_assoc,
    add_sub_right_comm]
  exact add_le_add h le_rfl

theorem le_bill_lcyl (u : W.pred A) (hu : T.price.Rational u) :
    W.mass B * (T.price.pay x u + J.bonus u) + p.gain u ≤
      d.bill x J (W.ten.lcyl B u) Slab.whole := by
  rw [bill, bonus_whole_lcyl, mul_add, add_right_comm]
  exact add_le_add (d.total_lcyl x u hu) le_rfl

end Budget

variable {d : p.Budget} {s : Slab}

namespace Child

variable {V : WireSys C} [V.Complete] {T' : Trial S I V}
    (c : Child d s T') (b : Book T)

/-- The induced book. -/
def book : Book T' where
  pick q := c.grade (W.ten.lcyl B (b.pick q))
  mem_pick q := c.mem (b.mem_pick q)

theorem le_read (r : Ref S I A) :
    c.grade (W.ten.lcyl B (b.read r)) ≤ (c.book b).read r := by
  cases r with
  | seed i => exact c.seed i
  | direct => exact le_rfl
  | pre f q => exact c.pre f (b.get q) (b.mem q)
  | cyl q A => exact c.cyl A (b.get q) (b.mem q)

theorem bonus_le (J : CutTilt (Ref S I A)) (z : W.pred (B ⊗ₒ A))
    (hz : T.price.Rational z) :
    p.bonus (J.refMap b.read) z s ≤
      p.mass s * (J.refMap (c.book b).read).bonus (c.grade z) := by
  induction J with
  | nil => simp
  | cons r J ih =>
    rw [CutTilt.refMap_cons, CutTilt.refMap_cons, bonus_cons, CutTilt.bonus_cons, mul_add,
      mul_left_comm (p.mass s)]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ r.1.2) ih
    have hr := (T.rational (b.mem_read r.2)).lcyl B
    have hz' := hz.inf hr
    rw [← c.rank _ hz']
    refine mul_le_mul_of_nonneg_left (rk_mono ?_) (p.mass_nonneg _)
    exact le_inf (c.mono hz' hz inf_le_left)
      ((c.mono hz' hr inf_le_right).trans (c.le_read b r.2))

theorem bill_le (x : S.sym A) (J : CutTilt (Ref S I A)) (z : W.pred (B ⊗ₒ A))
    (hz : T.price.Rational z) :
    d.bill x (J.refMap b.read) z s ≤
      p.mass s * (T'.price.pay x (c.grade z) +
        (J.refMap (c.book b).read).bonus (c.grade z)) := by
  rw [mul_add]
  exact add_le_add (c.pay x z hz) (c.bonus_le b J z hz)

end Child
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot
