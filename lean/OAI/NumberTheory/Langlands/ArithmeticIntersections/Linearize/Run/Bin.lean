module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.Offer
public import OAI.NumberTheory.Langlands.WireSys.CornerEven
import OAI.NumberTheory.Langlands.WireSys.CornerProd
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# A subquotient for an offer

We assume a corner in which the degree (on products with another wire)
has known endpoint values. On neutral labels we require a gap bound
in this interval, of slope tolerance ε. These hypotheses will come from
conditioning in a bin of slopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

namespace Run

/-- Conditions for restricting an exact trial to a bin. -/
structure Bin (T : Run I 0) (A : C) (ε : ℝ) where
  /-- Offer (already centered). -/
  a : T.Offer A
  /-- Positive-width interval. -/
  c : T.V.Corner A
  /-- Centered value at endpoints. -/
  v : ℝ
  lo {B : C} (y : S.sym B) :
    (a.proj y).D (T.V.ten.cyl B c.lo) = ↑(W.mass B * v + rk c.lo * (I.P.degree y).total)
  hi {B : C} (y : S.sym B) :
    (a.proj y).D (T.V.ten.cyl B c.hi) = ↑(W.mass B * v + rk c.hi * (I.P.degree y).total)
  gap {B : C} {y : S.sym B} (hy : I.N y) (p : c.sys.pred B) :
    (a.proj y).D (c.raw p) ≤
      ↑(ε * (rk (c.raw p) - rk (T.V.ten.cyl B c.lo)) + W.mass B * v) ∧
    (a.proj y).D (c.raw p) ≤
      ↑(ε * (rk (T.V.ten.cyl B c.hi) - rk (c.raw p)) + W.mass B * v)

namespace Bin

open scoped NNReal

variable {T : Run I 0} (b : T.Bin A ε)

def base (y : S.sym B) : ℝ :=
  W.mass B * b.v + rk b.c.lo * (I.P.degree y).total

theorem bot (y : S.sym B) : (b.a.proj y).D (b.c.raw ⊥) = ↑(b.base y) :=
  b.lo y

theorem top (y : S.sym B) :
    (b.a.proj y).D (b.c.raw ⊤) = ↑(b.c.width * (I.P.degree y).total + b.base y) := by
  rw [b.c.raw_top, b.hi, EReal.coe_eq_coe_iff, base, WireSys.Corner.width]
  ring

/-- Degree above base. -/
def above (y : S.sym B) : Degree (b.c.sys.pred B) where
  toFun p := (b.a.proj y).D (b.c.raw p) - ↑(b.base y)
  bot := by rw [b.bot, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  top_ne_bot := by rw [b.top, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  bounded := by
    obtain ⟨m, hm⟩ := (b.a.proj y).D.bounded
    refine ⟨m - b.base y, fun p => ?_⟩
    rw [EReal.coe_sub]
    exact add_le_add (hm _) le_rfl
  supermod := by
    intro p q
    simp only [b.c.raw_sup, b.c.raw_inf, sub_eq_add_neg]
    rw [add_add_add_comm, add_add_add_comm ((b.a.proj y).D (b.c.raw p ⊔ b.c.raw q))]
    exact add_le_add ((b.a.proj y).D.supermod _ _) le_rfl
  usc :=
    ((b.a.proj y).D.upperSemicontinuous.comp
      b.c.isUniformInducing_raw.uniformContinuous.continuous).add'
      upperSemicontinuous_const fun p =>
      EReal.continuousAt_add (.inl ((b.a.proj y).D.ne_top _)) (.inr (by simp))

/-- Corner degree (normalized by bin width). -/
def D (y : S.sym B) : Degree (b.c.sys.pred B) :=
  let w : ℝ≥0 := ⟨b.c.width⁻¹, inv_nonneg.mpr b.c.width_pos.le⟩
  w • b.above y

/-- Amplification from corner units, including base value. -/
def amp (y : S.sym B) (t : EReal) : EReal :=
  ↑b.c.width * t + ↑(b.base y)

theorem amp_coe (y : S.sym B) (t : ℝ) :
    b.amp y ↑t = ↑(b.c.width * t + b.base y) := by
  rw [amp, EReal.coe_add, EReal.coe_mul]

theorem amp_D (y : S.sym B) (p : b.c.sys.pred B) :
    b.amp y (b.D y p) = (b.a.proj y).D (b.c.raw p) := by
  change (b.c.width : EReal) * (↑(b.c.width⁻¹) *
    ((b.a.proj y).D (b.c.raw p) - ↑(b.base y))) + ↑(b.base y) = _
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ b.c.width_pos.ne', EReal.coe_one, one_mul,
    EReal.sub_add_cancel]

theorem amp_le (y : S.sym B) {s t : EReal} (h : b.amp y s ≤ b.amp y t) : s ≤ t := by
  have k : (b.c.width : EReal) * s ≤ ↑b.c.width * t :=
    (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h
  have i := mul_le_mul_of_nonneg_left k (EReal.coe_nonneg.mpr (inv_nonneg.mpr b.c.width_pos.le))
  rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ b.c.width_pos.ne',
    EReal.coe_one, one_mul, one_mul] at i

theorem amp_injective (y : S.sym B) : Function.Injective (b.amp y) :=
  fun _ _ h => le_antisymm (b.amp_le _ h.le) (b.amp_le _ h.ge)

theorem total (y : S.sym B) : (b.D y).total = (I.P.degree y).total := by
  rw [← EReal.coe_eq_coe_iff, (b.D y).coe_total]
  apply b.amp_injective y
  rw [b.amp_D, b.top, b.amp_coe]

theorem value_raw (y : S.sym B) {p : b.c.sys.pred B} (hp : b.D y p ≠ ⊥) :
    (b.a.proj y).D (b.c.raw p) = ↑(b.c.width * (b.D y p).toReal + b.base y) := by
  rw [← b.amp_coe, (b.D y).coe_of_ne_bot hp, b.amp_D]

theorem ok_raw (y : S.sym B) (p : b.c.sys.pred B) :
    (b.a.proj y).D (b.c.raw p) ≠ ⊥ ↔ b.D y p ≠ ⊥ := by
  have h : b.amp y ⊥ = ⊥ := by rw [amp, EReal.coe_mul_bot_of_pos b.c.width_pos, EReal.bot_add]
  rw [← b.amp_D]
  apply not_congr
  nth_rw 1 [← h]
  exact (b.amp_injective y).eq_iff

theorem narrow {y : S.sym B} (hy : I.N y) (p : b.c.sys.pred B) :
    b.D y p ≤ ↑(ε * rk p) ∧ b.D y p ≤ ↑(ε * (b.c.sys.mass B - rk p)) := by
  constructor
  · apply b.amp_le y
    rw [b.amp_D, b.amp_coe, mul_left_comm, b.c.width_mul_rk,
      base, I.N_total hy, mul_zero, add_zero]
    exact (b.gap hy p).1
  · apply b.amp_le y
    rw [← b.c.sys.rk_top, b.amp_D, b.amp_coe, mul_left_comm,
      mul_sub b.c.width, b.c.width_mul_rk, b.c.width_mul_rk, b.c.raw_top,
      sub_sub_sub_cancel_right, base, I.N_total hy, mul_zero, add_zero]
    exact (b.gap hy p).2

variable {Z : C}

theorem base_match {y : S.sym B} {z : S.sym Z} {i : IsoA B Z} (h : S.Match i y z) :
    b.base y = b.base z := by
  rw [← EReal.coe_eq_coe_iff, ← b.bot, ← b.bot, ← b.a.proj_match h, ← b.c.raw_map_iso,
    b.c.sys.map_bot]

theorem D_match {y : S.sym B} {z : S.sym Z} {i : IsoA B Z} (h : S.Match i y z)
    (p : b.c.sys.pred B) :
    b.D z (b.c.sys.map i.hom p) = b.D y p := by
  apply b.amp_injective z
  rw [b.amp_D, b.c.raw_map_iso, b.a.proj_match h, ← b.amp_D, amp, amp, b.base_match h]

theorem base_sum (y : S.sym B) (z : S.sym Z) :
    b.base (S.sum y z) = b.base y + b.base z := by
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, ← b.bot, ← b.bot, ← b.bot]
  apply b.a.proj_sum
  exact T.V.cyl_bip b.c.lo B Z

private theorem scale_add (s t : EReal) :
    (b.c.width : EReal) * (s + t) = ↑b.c.width * s + ↑b.c.width * t :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr b.c.width_pos.le)
    (EReal.coe_ne_top _) _ _

theorem D_prod (y : S.sym B) (z : S.sym Z) (p : b.c.sys.pred B) (q : b.c.sys.pred Z) :
    b.D (S.sum y z) (b.c.sys.prod p q) = b.D y p + b.D z q := by
  apply b.amp_injective (S.sum y z)
  rw [b.amp_D, b.a.proj_sum _ _ _ (b.c.raw_prod p q), ← b.amp_D, ← b.amp_D,
    amp, amp, amp, b.scale_add, b.base_sum, EReal.coe_add]
  ac_rfl

theorem base_tensor (y : S.sym B) (z : S.sym Z) :
    b.base (S.tensor y z) =
      W.mass Z * b.base y + rk (T.V.ten.cyl B b.c.lo) * (I.P.degree z).total := by
  rw [base, base, W.mass_tensor, I.total_tensor, T.V.rk_cyl, T.mass_eq]
  ring

/-- Transport affine inequality (used for label changes). -/
theorem amp_add (x y : S.sym B) (t : EReal) (r : ℝ) :
    b.amp y (t + ↑r) = b.amp x t + ↑(b.c.width * r + b.base y - b.base x) := by
  rw [amp, amp, b.scale_add, add_assoc, ← EReal.coe_mul, ← EReal.coe_add,
    add_assoc, ← EReal.coe_add, add_sub_cancel]

-- The one-sided grid and variation rules.

theorem even_T : T.e.IsEven := by
  intro B q X
  exact T.even q

/-- Old embedding restricted to this bin. -/
def e : W.Emb b.c.sys := b.c.castEmb T.e even_T

/-- Raw cut with left bracketing. -/
def left (p : b.c.sys.pred (B ⊗ₒ Z)) : T.V.pred ((A ⊗ₒ B) ⊗ₒ Z) :=
  T.V.map (tAssoc A B Z).inv (b.c.raw p)

theorem left_edge (p p' : b.c.sys.pred B) (q : W.pred Z) :
    b.left (b.c.sys.ten.edge p p' (b.e q)) = T.V.ten.edge (b.c.raw p) (b.c.raw p') (T.e q) := by
  rw [left, e, b.c.castEmb_app, b.c.raw_edge_cast, T.V.map_inv_hom]

theorem amp_left (y : S.sym B) (z : S.sym Z) (p : b.c.sys.pred (B ⊗ₒ Z)) :
    b.amp (S.tensor y z) (b.D (S.tensor y z) p) = ((b.a.proj y).proj z).D (b.left p) := by
  rw [b.amp_D, ← b.a.proj_tensor, left, T.V.map_hom_inv]

theorem dist_left (p q : b.c.sys.pred (B ⊗ₒ Z)) :
    dist (b.left p) (b.left q) = b.c.width * dist p q := by
  rw [b.c.width_mul_dist]
  exact T.V.dist_map_hom (tAssoc A B Z).symm _ _

theorem share_raw (z : S.sym Z) (p p' : b.c.sys.pred B) (q : W.pred Z) :
    I.share z q (rk (b.c.raw p)) (rk (b.c.raw p')) =
      b.c.width * I.share z q (rk p) (rk p') +
        rk (T.V.ten.cyl B b.c.lo) * (I.P.degree z).total := by
  have h (j : b.c.sys.pred B) :
      rk (b.c.raw j) = b.c.width * rk j + rk (T.V.ten.cyl B b.c.lo) := by
    rw [b.c.width_mul_rk, sub_add_cancel]
  rw [h, h, Initial.share, Initial.share]
  ring

theorem mixed (y : S.sym B) (z : S.sym Z) {p p' : b.c.sys.pred B} {q : W.pred Z}
    (h : p ≤ p') (hp : b.D y p ≠ ⊥) (hp' : b.D y p' ≠ ⊥) (hq : I.P.Rational q) :
    ↑((W.mass Z - rk q) * (b.D y p).toReal + rk q * (b.D y p').toReal +
      I.share z q (rk p) (rk p')) ≤ b.D (S.tensor y z) (b.c.sys.ten.edge p p' (b.e q)) := by
  apply b.amp_le (S.tensor y z)
  rw [b.amp_coe, b.amp_left, b.left_edge]
  refine le_trans (le_of_eq ?_) ((b.a.proj y).mixed z (b.c.raw_le_raw.mpr h)
    ((b.ok_raw _ _).mpr hp) ((b.ok_raw _ _).mpr hp') hq)
  rw [b.value_raw y hp, b.value_raw y hp', EReal.toReal_coe, EReal.toReal_coe, b.share_raw,
    b.base_tensor, EReal.coe_eq_coe_iff]
  ring

theorem variation (x : S.sym B) (y z : S.sym Z) {p p' : b.c.sys.pred B} {q : W.pred Z}
    (h : p ≤ p') (hp : b.D x p ≠ ⊥) (hp' : b.D x p' ≠ ⊥) (hq : I.P.Rational q)
    (j : b.c.sys.pred (B ⊗ₒ Z)) :
    b.D (S.tensor x z) j ≤ b.D (S.tensor x y) j +
      ↑(I.share z q (rk p) (rk p') - I.share y q (rk p) (rk p') +
        I.K y z * dist j (b.c.sys.ten.edge p p' (b.e q))) := by
  apply b.amp_le (S.tensor x z)
  rw [b.amp_left, b.amp_add (S.tensor x y), b.amp_left]
  refine ((b.a.proj x).variation y z (b.c.raw_le_raw.mpr h)
    ((b.ok_raw _ _).mpr hp) ((b.ok_raw _ _).mpr hp') hq (b.left j)).trans ?_
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [← b.left_edge, b.dist_left, b.share_raw, b.share_raw, b.base_tensor, b.base_tensor,
    EReal.coe_eq_coe_iff]
  ring

/-- The trial restricted to this bin. -/
def run : Run I ε where
  V := b.c.sys
  complete := inferInstance
  e := b.e
  even := b.c.isEven_castEmb T.e even_T
  D := b.D
  total := b.total
  D_match := b.D_match
  D_prod := b.D_prod
  mixed := b.mixed
  variation := b.variation
  narrow := b.narrow

end Bin
end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
