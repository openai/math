module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Placing layers at a single arithmetic place via lattice shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.LocalLayer

open scoped Ac NNReal
open Arith

variable {R : Arith} (v : R.Place) (A B : R.Bundle) {d e : ℝ≥0}

abbrev Subobject (d : ℝ≥0) := Sb (v.reduce 0 d A.obj)

/-- Insert after shifting by t. -/
def lift (t : ℝ≥0) (_h : t + d ≤ e) (p : Subobject v A d) : Subobject v A e :=
  (shift (v.grow 0 d A p) t).peek 0 e

private theorem scalar (x y : ℝ) :
    shift (v.scalarLat A x) y = v.scalarLat A (x + y) := by
  rw [Place.Lat.scalarLat_eq, Place.Lat.scalarLat_eq, shift_shift]

theorem grow_lift (t : ℝ≥0) (h : t + d ≤ e) (p : Subobject v A d) :
    v.grow 0 e A (lift v A t h p) = shift (v.grow 0 d A p) t := by
  have between := Place.Lat.between_grow d.coe_nonneg p
  apply Place.Lat.Between.grow_peek
  refine ⟨e.coe_nonneg, between.lo.trans (le_shift _ t.coe_nonneg), ?_⟩
  refine (shift_mono_left _ between.hi).trans ?_
  dsimp only
  rw [scalar, add_comm]
  exact Place.Lat.scalar_mono h

variable (t : ℝ≥0) (h : t + d ≤ e)

theorem grow_inj : Function.Injective (v.grow 0 (d : ℝ) A) :=
  fun _ _ hp => le_antisymm ((v.grow_le_grow ..).mp hp.le) ((v.grow_le_grow ..).mp hp.ge)

theorem lift_le {p q : Subobject v A d} :
    lift v A t h p ≤ lift v A t h q ↔ p ≤ q := by
  rw [← v.grow_le_grow, grow_lift, grow_lift, shift_le_shift_iff, v.grow_le_grow]

theorem grow_bot :
    v.grow 0 e A (lift v A t h ⊥) = v.scalarLat A t := by
  rw [grow_lift, v.grow_bot, scalar, min_eq_left d.coe_nonneg, zero_add]

theorem grow_top :
    v.grow 0 e A (lift v A t h ⊤) = v.scalarLat A (d + (t : ℝ)) := by
  rw [grow_lift, v.grow_top, scalar]

theorem lift_interval (q : Subobject v A e)
    (lo : lift v A t h ⊥ ≤ q) (hi : q ≤ lift v A t h ⊤) :
    ∃ p, lift v A t h p = q := by
  have bw : (shift (v.grow 0 e A q) (-(t : ℝ))).Between 0 d := by
    constructor
    · exact d.coe_nonneg
    · rw [← shift_le_iff, scalar, zero_add, ← grow_bot v A t h, v.grow_le_grow]; exact lo
    · rw [← le_shift_iff, scalar, ← grow_top v A t h, v.grow_le_grow]; exact hi
  exact ⟨_, grow_inj v A (by rw [grow_lift, bw.grow_peek]; simp)⟩

theorem lift_mid (q : Subobject v A e) :
    ∃ p, lift v A t h p = (q ⊓ lift v A t h ⊤) ⊔ lift v A t h ⊥ :=
  lift_interval v A t h _ le_sup_right
    (sup_le inf_le_right ((lift_le v A t h).mpr bot_le))

theorem lift_inf (p q : Subobject v A d) :
    lift v A t h (p ⊓ q) = lift v A t h p ⊓ lift v A t h q :=
  grow_inj v A (by rw [v.grow_inf, grow_lift, grow_lift, grow_lift, v.grow_inf, shift_inf])

theorem lift_push (f : Mor A.obj B.obj) (p : Subobject v A d) :
    lift v B t h (((v.reduce 0 d).map f).push p)
      = ((v.reduce 0 e).map f).push (lift v A t h p) ⊔ lift v B t h ⊥ := by
  let y := ((v.reduce 0 d).map f).push p
  let z := ((v.reduce 0 e).map f).push (lift v A t h p)
  have iff_le (q : Subobject v B d) : z ≤ lift v B t h q ↔ y ≤ q := by
    unfold y z
    rw [← v.integral_grow_iff, ← v.integral_grow_iff, grow_lift, grow_lift,
      Place.Lat.form_shift, Place.Lat.form_shift, Form.integral_shift_iff]
  have le : z ⊔ lift v B t h ⊥ ≤ lift v B t h y :=
    sup_le ((iff_le _).mpr le_rfl) ((lift_le v B t h).mpr bot_le)
  obtain ⟨q, hq⟩ := lift_interval v B t h _ le_sup_right
    (le.trans ((lift_le v B t h).mpr le_top))
  refine le_antisymm ?_ le
  have hy := (iff_le q).mp (le_sup_left.trans hq.ge)
  exact ((lift_le v B t h).mpr hy).trans hq.le

end Strata.LocalLayer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
