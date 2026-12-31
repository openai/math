module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Paid
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Bundle cartons
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open CategoryTheory.Langlands NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


def east (T : R.Bundle) (x : V.Cut) : (V.tensor T).Cut := (tRight T.gen).sub x
def north (V : R.Bundle) (s : T.Cut) : (V.tensor T).Cut := (tLeft V.gen).sub s
def crate (x : V.Cut) (s : T.Cut) : (V.tensor T).Cut := east T x ⊔ north V s
def tile (x : V.Cut) (s : T.Cut) : (V.tensor T).Cut := x.tensor s
def slack (x : V.Cut) : ℝ := V.rank - rk x

lemma rank_top (V : R.Bundle) : rk (⊤ : V.Cut) = V.rank := Sb.rk_top _
lemma rk_le (x : V.Cut) : rk x ≤ V.rank := (rk_mono le_top).trans_eq (rank_top _)
lemma slack_nn (x : V.Cut) : 0 ≤ slack x := sub_nonneg.mpr (rk_le x)
lemma rank_nn (V : R.Bundle) : 0 ≤ V.rank := R.rank_nonneg _
lemma width (V T : R.Bundle) : (V.tensor T).rank = V.rank * T.rank := R.rank_tensor _ _

variable (x y : V.Cut) (s t : T.Cut)

lemma tile_inf : tile x s = east T x ⊓ north V s := Sb.tensor_eq_inf x s
lemma tile_rank : rk (tile x s) = rk x * rk s := Sb.rk_tensor _ _

lemma east_rank (T : R.Bundle) : rk (east T x) = rk x * T.rank := Sb.rk_tRight_sub _
lemma north_rank (V : R.Bundle) : rk (north V s) = V.rank * rk s := Sb.rk_tLeft_sub _
lemma tile_east (T : R.Bundle) : tile x (⊤ : T.Cut) = east T x := Sb.tensor_top _ _
lemma tile_north (V : R.Bundle) : tile (⊤ : V.Cut) s = north V s := Sb.top_tensor _ _

section
variable (T)

@[simp] lemma east_bot : east T (⊥ : V.Cut) = ⊥ := AF.sub_bot _
@[simp] lemma east_top : east T (⊤ : V.Cut) = ⊤ := AF.sub_top _
lemma east_sup : east T (x ⊔ y) = east T x ⊔ east T y :=
  (tRight_exact _).sub_sup _ _
lemma east_inf : east T (x ⊓ y) = east T x ⊓ east T y :=
  (tRight_exact _).sub_inf _ _

lemma east_mono : Monotone (east T : V.Cut → _) := AF.sub_mono _

end

section
variable (V)

@[simp] lemma north_bot : north V (⊥ : T.Cut) = ⊥ := AF.sub_bot _
@[simp] lemma north_top : north V (⊤ : T.Cut) = ⊤ := AF.sub_top _
lemma north_sup : north V (s ⊔ t) = north V s ⊔ north V t :=
  (tLeft_exact _).sub_sup _ _
lemma north_inf : north V (s ⊓ t) = north V s ⊓ north V t :=
  (tLeft_exact _).sub_inf _ _

lemma north_mono : Monotone (north V : T.Cut → _) := AF.sub_mono _

end

lemma slack_crate : slack (crate x s) = slack x * slack s := by
  have h : rk (crate x s) = rk x * T.rank + V.rank * rk s - rk x * rk s :=
    Sb.rk_boxPlus x s
  rw [slack, h, width, slack, slack]
  ring

lemma gap_crate : gap (crate x s) (crate y s) = gap x y * slack s :=
  Sb.gap_boxPlus_left x y s

@[simp] lemma crate_bot (T : R.Bundle) : crate x (⊥ : T.Cut) = east T x := by simp [crate]
@[simp] lemma bot_crate (V : R.Bundle) : crate (⊥ : V.Cut) s = north V s := by simp [crate]

lemma crate_eq : crate x s = tile x (⊤ : T.Cut) ⊔ tile (⊤ : V.Cut) s := by rw [tile_east, tile_north, crate]

variable {x y s t}

lemma Paid.tile (hx : Paid x) (hs : Paid s) : Paid (tile x s) := Bundle.Rational.tensor hx hs
lemma Paid.east (hx : Paid x) (T : R.Bundle) : Paid (east T x) := by
  rw [← tile_east]
  exact hx.tile (.top _)
lemma Paid.north (hs : Paid s) (V : R.Bundle) : Paid (north V s) := by
  rw [← tile_north]
  exact (.tile (.top _) hs)
lemma Paid.crate (hx : Paid x) (hs : Paid s) : Paid (crate x s) :=
  (hx.east T).sup (hs.north V)

lemma Paid.fee_tile (hx : Paid x) (hs : Paid s) :
    fee (Carrier.tile x s) = fee x * rk s + fee s * rk x := by
  have h : (V.tensor T).d (Carrier.tile x s) = V.d x * ↑(rk s) + T.d s * ↑(rk x) :=
    Bundle.d_tensor hx hs
  rw [(hx.tile hs).eq, hx.eq, hs.eq, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  linarith

lemma Paid.fee_east (hx : Paid x) (ht : T.Neutral) :
    fee (Carrier.east T x) = fee x * T.rank := by
  rw [← tile_east, hx.fee_tile (.top _), rank_top, fee_clear (clear_top ht), zero_mul, add_zero]

lemma Paid.fee_north (hs : Paid s) (hv : V.Neutral) :
    fee (Carrier.north V s) = fee s * V.rank := by
  rw [← tile_north, (Paid.top _).fee_tile hs, rank_top,
    fee_clear (clear_top hv), zero_mul, zero_add]

lemma Paid.fee_crate (hx : Paid x) (hs : Paid s) (hv : V.Neutral) (ht : T.Neutral) :
    fee (Carrier.crate x s) ≤ fee x * slack s + fee s * slack x := by
  have h := (hx.east T).submod (hs.north V)
  rw [← tile_inf, hx.fee_tile hs, hx.fee_east ht, hs.fee_north hv] at h
  rw [Carrier.crate, slack, slack]
  linarith

lemma clear_east (hx : V.Clear x) (ht : T.Neutral) : (V.tensor T).Clear (east T x) := by
  rw [Bundle.Clear, ((.clear hx : Paid x).east T).eq,
    (Paid.clear hx).fee_east ht, fee_clear hx, zero_mul, neg_zero, EReal.coe_zero]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
