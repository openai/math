module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Saturation rules
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology
open scoped Sat.Tactic

open Ep (K H)

variable [Epoch]

@[sat_rule]
lemma sat_heart : Sat fun z : ℋ (Parcel × X 3) => Heart z.1 z.2 := by sati

omit [Epoch] in
@[sat_rule]
lemma sat_dust {E : Type} [Norm E] :
    Sat fun z : ℋ (E × ℝ) => Dust z.1 z.2 := by
  refine Sat.iff (P := fun z => ∀ q : ℚ, K.g.Dom z.1 (z.2 * K.val ^ (q : ℝ))) (by sati)
    fun z => ⟨fun h b => ?_, fun h q => h _⟩
  obtain ⟨q, hq⟩ := exists_rat_lt b
  apply (h q).mono
  evt []
  rw [abs_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_pos (Real.rpow_pos_of_pos K.pos _), abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le hq.le

omit [Epoch] in
@[sat_rule]
lemma sat_tuned : Sat fun z : ℋ (Parcel × ℝ) => Tuned z.1 z.2 := by sati

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[sat_rule]
lemma sat_packed : Sat fun z : ℋ (Parcel × (X 3 → E) × ℝ) =>
    Packed z.1 z.2.1 z.2.2 := by sati

@[sat_rule]
lemma sat_roll : Sat fun z : ℋ (Parcel × (X 4 → E) × ℝ × ℝ × ℝ) =>
    Roll z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by sati

@[sat_rule]
lemma sat_shape : Sat fun p : ℋ Parcel => Shape p := by sati

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
