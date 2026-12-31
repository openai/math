module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
public import OAI.NumberTheory.Langlands.Profile.LowerTransport

/-! Transport of the strict triangle test. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

variable (f : Profile G) (s t : Strip G) (z : TimeGroup G)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
theorem testAt_iff_lt_lower (a b : ℝ) :
    TestAt f a b z ↔ b + a / scale z < f.lower z :=
  Profile.lt_lower_iff.symm

theorem test_iff_lt_lower :
    Test f s t ↔ ∀ r ∈ closure s.cell.set, ∀ v ∈ closure t.cell.set,
      t.age + s.age / scale (v * r⁻¹) < f.lower (v * r⁻¹) := by
  simp only [Test, testAt_iff_lt_lower]

theorem test_dual : Test f.dual t s ↔ Test f s t := by
  rw [test_iff_lt_lower, test_iff_lt_lower, Profile.lower_dual]
  have h (r v : TimeGroup G) :
      s.age + t.age / scale (r * v⁻¹) < f.lower.dual (r * v⁻¹) ↔
        t.age + s.age / scale (v * r⁻¹) < f.lower (v * r⁻¹) := by
    rw [show r * v⁻¹ = (v * r⁻¹)⁻¹ by simp, Profile.dual_apply_inv, scale_inv]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ (scale_pos (v * r⁻¹))]
    rw [mul_add, mul_div_cancel₀ _ (scale_ne_zero _), add_comm, div_eq_inv_mul, inv_inv]
  exact ⟨fun H r hr v hv ↦ (h _ _).mp (H _ hv _ hr),
    fun H v hv r hr ↦ (h _ _).mpr (H _ hr _ hv)⟩

theorem test_zoom_right : Test (f.zoom z) s (t.zoom z) ↔ Test f s t := by
  rw [test_iff_lt_lower, test_iff_lt_lower, Profile.lower_zoom, Strip.age_zoom, Strip.cell_zoom,
    Cell.closure_left]
  have h (r v : TimeGroup G) :
      t.age / scale z + s.age / scale (z * v * r⁻¹) <
          f.lower.zoom z (z * v * r⁻¹) ↔
        t.age + s.age / scale (v * r⁻¹) < f.lower (v * r⁻¹) := by
    rw [mul_assoc, Profile.zoom_apply_mul, scale_mul, mul_comm (scale z), ← div_div,
      ← add_div, div_lt_div_iff_of_pos_right (scale_pos _)]
  constructor
  · intro H r hr v hv
    exact (h _ _).mp <| H r hr (z * v) (by simpa)
  · intro H r hr v hv
    convert (h _ _).mpr (H r hr (z⁻¹ * v) hv) using 1 <;> rw [mul_inv_cancel_left]

theorem test_zoom_left : Test (f.right z⁻¹) (s.zoom z) t ↔ Test f s t := by
  rw [← test_dual, Profile.dual_right, inv_inv, test_zoom_right, test_dual]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
