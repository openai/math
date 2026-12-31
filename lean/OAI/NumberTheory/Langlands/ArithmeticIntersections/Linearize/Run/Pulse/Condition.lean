module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.Pulse
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.Linarith

/-!
# Conditioning on an interval in the slope filtration

Under stability, a bin between two optimizing prefixes gives a subquotient
trial, of tolerance their slope separation. Cuts can be graded in this bin;
we bound the degree of the grade from below using supermodularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

namespace Run.Pulse

variable {T : Run I 0} (a : T.Pulse A)

/-- Center the pulse at a slope. -/
def atCost (t : ℝ) : T.Offer A :=
  ⟨a.label, a.tilt, t⟩

theorem atCost_eq (t : ℝ) (p : T.V.pred A) :
    (a.atCost t).D p = a.degree.net t p := by rw [Degree.net_eq]; rfl

theorem proj_eq (t : ℝ) (y : S.sym B) (q : T.V.pred (A ⊗ₒ B)) :
    ((a.atCost t).proj y).D q = (a.up y).net t q := by rw [Degree.net_eq]; rfl

theorem ok (y : S.sym B) (q : T.V.pred (A ⊗ₒ B)) :
    a.up y q ≠ ⊥ ↔ T.price.Rational q := by
  rw [← Degree.net_ne_bot _ 0, ← proj_eq, Offer.ok, T.price.rational_iff (S.tensor a.label y)]
  rfl

section Prefix

variable {t : ℝ} {p : T.V.pred A}
  (hp : a.degree.net t p = ↑(a.degree.profit t))

include hp

theorem cyl_eq (hu : a.Upper) (y : S.sym B) :
    (a.up y).net t (T.V.ten.cyl B p) =
      ↑(W.mass B * a.degree.profit t + rk p * (I.P.degree y).total) := by
  have f : (a.atCost t).D p ≠ ⊥ := by rw [atCost_eq, hp]; exact EReal.coe_ne_bot _
  apply le_antisymm
  · obtain ⟨z, hz⟩ := I.N_exists B
    have k := (a.atCost t).variation_cyl z y f
    rw [proj_eq, proj_eq, I.N_total hz, mul_zero, sub_zero] at k
    rw [EReal.coe_add]
    exact k.trans (add_le_add (hu hz _ _) le_rfl)
  · have k := (a.atCost t).cyl y f
    rwa [proj_eq, atCost_eq, hp, EReal.toReal_coe] at k

theorem cyl_atCost (hu : a.Upper) (y : S.sym B) (s : ℝ) :
    ((a.atCost s).proj y).D (T.V.ten.cyl B p) =
      ↑(W.mass B * (a.degree.profit t + (t-s) * rk p) + rk p * (I.P.degree y).total) := by
  rw [proj_eq, (a.up y).net_shift s t, a.cyl_eq hp hu, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, T.V.rk_cyl, T.mass_eq]
  ring

theorem lower_profit (s : ℝ) :
    a.degree.profit t + (t-s) * rk p ≤ a.degree.profit s := by
  have k := a.degree.net_le_profit s p
  rwa [a.degree.net_shift s t, hp, ← EReal.coe_add, EReal.coe_le_coe_iff] at k

end Prefix

theorem bound_atCost (hu : a.Upper) {y : S.sym B} (hy : I.N y)
    (p : T.V.pred A) (q : T.V.pred (A ⊗ₒ B)) (s t : ℝ) :
    ((a.atCost s).proj y).D q ≤
      ↑((t-s) * (rk q - rk (T.V.ten.cyl B p)) +
        W.mass B * (a.degree.profit t + (t-s) * rk p)) := by
  rw [proj_eq, (a.up y).net_shift s t]
  refine (add_le_add (hu hy _ _) le_rfl).trans (le_of_eq ?_)
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff, T.V.rk_cyl, T.mass_eq]
  ring

/-- Interval between optimizing cuts. -/
structure Band (ε : ℝ) where
  upper : a.Upper
  c : T.V.Corner A
  /-- Lower slope. -/
  s : ℝ
  /-- Upper slope. -/
  t : ℝ
  le : t ≤ s + ε
  lo : a.degree.net t c.lo = ↑(a.degree.profit t)
  hi : a.degree.net s c.hi = ↑(a.degree.profit s)

namespace Band

variable {a} (b : a.Band ε)

/-- Centering amount (average slope). -/
def center : ℝ :=
  ((a.degree.profit b.s + b.s * rk b.c.hi) -
    (a.degree.profit b.t + b.t * rk b.c.lo)) / b.c.width

def v : ℝ :=
  a.degree.profit b.t + (b.t - b.center) * rk b.c.lo

theorem v_hi : a.degree.profit b.s + (b.s - b.center) * rk b.c.hi = b.v := by
  have e : b.center * b.c.width = _ := div_mul_cancel₀ _ b.c.width_pos.ne'
  rw [WireSys.Corner.width] at e
  unfold v
  linarith

theorem s_le : b.s ≤ b.center := by
  rw [center, le_div_iff₀ b.c.width_pos, WireSys.Corner.width]
  linarith only [a.lower_profit b.lo b.s]

theorem le_t : b.center ≤ b.t := by
  rw [center, div_le_iff₀ b.c.width_pos, WireSys.Corner.width]
  linarith only [a.lower_profit b.hi b.t]

/-- Bin of the given tolerance. -/
def bin : T.Bin A ε where
  a := a.atCost b.center
  c := b.c
  v := b.v
  lo y := a.cyl_atCost b.lo b.upper y b.center
  hi y := by rw [← b.v_hi]; exact a.cyl_atCost b.hi b.upper y b.center
  gap hy p := by
    constructor
    · refine (a.bound_atCost b.upper hy b.c.lo _ _ b.t).trans (EReal.coe_le_coe_iff.mpr ?_)
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl
      · linarith only [b.le, b.s_le]
      · exact sub_nonneg.mpr (rk_mono (b.c.lower p))
    · refine (a.bound_atCost b.upper hy b.c.hi _ _ b.s).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [b.v_hi, ← neg_mul_neg (b.s - b.center), neg_sub, neg_sub]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl
      · linarith only [b.le, b.le_t]
      · exact sub_nonneg.mpr (rk_mono (b.c.upper p))

theorem obj (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) :
    (b.bin.a.proj y).D z = (a.up y).net b.center z :=
  a.proj_eq b.center y z

theorem obj_value (y : S.sym B) (z : T.V.pred (A ⊗ₒ B))
    (hz : (b.bin.a.proj y).D z ≠ ⊥) :
    (b.bin.a.proj y).D z = ↑((a.up y z).toReal - b.center * rk z) := by
  rw [obj, Degree.net_ne_bot] at hz
  rw [obj, Degree.net, EReal.coe_sub, (a.up y).coe_of_ne_bot hz]

theorem pay (y : S.sym B) (z : T.V.pred (A ⊗ₒ B)) (hz : T.price.Rational z) :
    b.bin.D y (b.bin.c.grade z) ≠ ⊥ ∧
      (a.up y (z ⊓ T.V.ten.cyl B b.bin.c.hi)).toReal -
        (a.up y (z ⊓ T.V.ten.cyl B b.bin.c.lo)).toReal -
        b.center * (rk (z ⊓ T.V.ten.cyl B b.bin.c.hi) - rk (z ⊓ T.V.ten.cyl B b.bin.c.lo)) ≤
      b.bin.c.width * (b.bin.D y (b.bin.c.grade z)).toReal := by
  let D := (b.bin.a.proj y).D
  let l := T.V.ten.cyl B b.bin.c.lo
  let u := T.V.ten.cyl B b.bin.c.hi
  have dl : D l = ↑(b.bin.base y) := b.bin.bot y
  have okL : D l ≠ ⊥ := dl.symm ▸ EReal.coe_ne_bot _
  have okU : D u ≠ ⊥ := by
    change (b.bin.a.proj y).D (b.bin.c.raw ⊤) ≠ ⊥
    rw [Bin.top]; exact EReal.coe_ne_bot _
  have okZ : D z ≠ ⊥ := by
    unfold D
    rwa [obj, Degree.net_ne_bot, a.ok]
  have okU' := (D.finite_sup_inf okZ okU).2
  have okL' := (D.finite_sup_inf okZ okL).2
  have ok : b.bin.D y (b.bin.c.grade z) ≠ ⊥ :=
    (b.bin.ok_raw _ _).mp (D.finite_sup_inf okU' okL).1
  refine ⟨ok, ?_⟩
  have lu : l ≤ u := T.V.ten.cyl_mono _ b.bin.c.lt.le
  have e : z ⊓ u ⊔ l = b.bin.c.raw (b.bin.c.grade z) := rfl
  have k := D.supermod (z ⊓ u) l
  rw [e, inf_assoc, inf_eq_right.mpr lu, dl] at k
  unfold D at k
  rw [b.bin.value_raw y ok, b.obj_value y _ okU', b.obj_value y _ okL',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at k
  unfold l u at k
  linarith only [k]

end Band
end Run.Pulse
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
