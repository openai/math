module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Ledge

/-!
# Turn the dial to isolate fan cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace SplitSpec

variable (s : SplitSpec μ) (D : Setting)

/-- The (slightly fattened) z-band occupied by a cell. -/
def swatch (i : ℕ) : ℝ × ℝ := (D.d + (D.d : ℝ) + s.lo (i + 1), -(s.lo i : ℝ))

def mid (k : ℕ) : ℝ := s.lo k + (s.step : ℝ) / 2

lemma lo_mono : Monotone s.lo := s.partition.mono

namespace Thin
variable {s D} (h : s.Thin D)
include h

lemma swatch_le {i} (hi : i < s.d + 2) : s.swatch D i ≤ (s.spanMax, 0) := by
  constructor
  · change _ + (s.lo (i + 1) : ℝ) ≤ (s.r : ℝ) + s.step
    rw [add_comm (s.r : ℝ)]
    exact add_le_add h.gap' (Rat.cast_le.mpr ((s.lo_mono hi).trans s.last.le))
  · exact neg_nonpos.mpr (Rat.cast_nonneg.mpr (s.lo_nonneg _))

lemma swatch_fore {i k} (hi : i < k) : (fore (s.mid k)).has (s.swatch D i) := by
  apply in_fore
  rw [mid, add_comm (s.lo k : ℝ)]
  exact add_le_add h.gap (Rat.cast_le.mpr (s.lo_mono hi))

end Thin

lemma swatch_back {i k} (hi : k < i) : (back (s.mid k)).has (s.swatch D i) := by
  apply in_back
  apply neg_le_neg
  apply le_trans _ (Rat.cast_le.mpr (s.lo_mono hi))
  rw [s.lo_succ, Rat.cast_add]
  exact add_le_add le_rfl (half_le_self (Rat.cast_nonneg.mpr s.step_pos.le))

/-- Rate of the original addends, also covers z*u. -/
def tariff : Rate μ :=
  ⟨max (h s.u) (h s.v), width s.u ⊔ width s.v, le_max_of_le_left (h_nonneg _),
    (width_nonneg _).trans le_sup_left⟩

lemma tariff_left : s.tariff.covers (Z * over s.u) where
  toLinear := z_linear.mul_over s.hu
  arch := (h_mul_le ..).trans (by simp [tariff, Z, h_X])
  span i := by
    classical
    exact (width_mul_le _ _ _).trans (by simp [tariff, Z, width_X])

lemma tariff_right : s.tariff.covers (over s.v) where
  toLinear := over_linear s.hv
  arch := by simp [tariff]
  span i := by simp [tariff]

lemma cell_eq (i) : s.cell i =
    post (s.tariff.pay s.r s.step) + (press s.u (s.lo i) + press s.v (s.hi i)) := by
  simp [cell, post, press, Prod.mk_add_mk]
  rfl

lemma lane_cell [Finite μ] (z i) :
    lane z ((D.d : ℝ) + D.d, 0) +
      scrap flat (Z * over s.u) (over s.v) s.r (s.lo i) (s.lo (i + 1)) ≤
      lane (z + s.cell i) (s.swatch D i) := by
  refine (s.tariff_left.lane_scrap s.tariff_right flat s.r (s.lo_mono (Nat.le_succ i)) _ _).trans ?_
  rw [s.hi_eq, s.lo_succ, dye_mul z_linear.good (over_linear s.hu).good (s.lo_nonneg i),
    dye_Z (s.lo_nonneg i), ← lane_press, ← lane_press,
    add_assoc (bump ..), ← add_assoc, lane_bump, lane_add, lane_add]
  simp [flat, cell_eq, add_assoc, swatch, s.lo_succ, add_comm (s.lo i : ℝ) (s.step : ℝ)]

end SplitSpec

namespace Frame
variable [Finite μ] (s : SplitSpec μ) (D : Setting)

lemma perch_mesh (z) :
    F.perch s D z ≤ (Finset.range (s.d + 2)).sup (fun i =>
      F.atMark (lane (z + post (s.nextFee D) + s.cell i) (s.swatch D i))) := by
  have k : lane z (D.d, 0) + s.blade D ≤ lane (z + post (s.nextFee D))
      ((D.d : ℝ) + D.d, 0) + dye s.rotor s.r := by
    rw [SplitSpec.blade, SplitSpec.ell, add_comm s.r, dye_add s.linear.good D.hn s.pos.le,
      ← add_assoc]
    refine add_le_add ((add_le_add le_rfl (s.drop_rotor D)).trans ?_) le_rfl
    rw [lane_bump, Prod.mk_add_mk (a₁ := (D.d : ℝ)), add_zero]
  exact (F.atMono k).trans ((F.mesh _ flat s.tariff_left.good s.tariff_right.good
    s.rotor_nz s.pos.le s.partition).trans (Finset.sup_mono_fun fun i _ =>
      F.atMono (s.lane_cell D _ i)))

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
