module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Criteria for short exactness using the degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C : R.Bundle) (f : Mor A.obj B.obj)

theorem satMono_iff_degree :
    f.SatMono ↔ (A.map B f).Monic ∧ B.d (A.map B f).range = A.deg := by
  rw [monic_map_iff]
  refine ⟨fun h => ⟨h.monic, A.d_range B h⟩, fun ⟨hm, hd⟩ => ⟨hm, ?_⟩⟩
  rw [← d_fiber_eq_iff, A.fiber_range B, hd, R.deg_range_of_monic hm]
  rfl

theorem epic_iff_degree :
    f.Epic ↔ (A.map B f).Epic ∧ A.d (A.map B f).ker = ↑(A.deg - B.deg) := by
  have h := R.deg_pull f ⊤
  rw [top_inf_eq, Mor.pull_top, R.deg_top] at h
  change A.deg = _ at h
  rw [(A.isSat_ker B f).d_eq, EReal.coe_eq_coe_iff, eq_sub_iff_add_eq, h,
    add_right_inj]
  refine ⟨fun he => ⟨A.epic_map B he, by rw [he.range, R.deg_top]; rfl⟩, ?_⟩
  rintro ⟨he, hd⟩
  rw [Mor.epic_iff_range, ← B.sat_top]
  exact eq_sat_of_d_le ((A.fiber_range B f).trans he.range) (by rw [d_top, hd])

theorem short_iff_fiber (g : Mor B.obj C.obj) :
    ShortExactA f g ↔ ShortExactA (A.map B f) (B.map C g) ∧ f.SatMono ∧ g.Epic := by
  refine ⟨fun h => ⟨SES.short (A := A) (B := B) (C := C) ⟨f, g, rfl, rfl, h⟩,
    A.satMono_of_short B C h, h.epic⟩, ?_⟩
  rintro ⟨h, hf, hg⟩
  refine ⟨hf.monic, ?_, hg⟩
  rw [ExactA.iff_range, ← (A.isSat_range B hf).sat_eq, h.exact.range,
    (B.isSat_ker C g).sat_eq]

theorem short_iff_degree (g : Mor B.obj C.obj) :
    ShortExactA f g ↔ ShortExactA (A.map B f) (B.map C g) ∧
      B.d (A.map B f).range = A.deg ∧ B.deg = A.deg + C.deg := by
  rw [short_iff_fiber, A.satMono_iff_degree B, B.epic_iff_degree C]
  refine and_congr_right fun h => ?_
  rw [h.exact.range, and_iff_right h.monic, and_iff_right h.epic]
  refine and_congr_right fun e => ?_
  rw [e, EReal.coe_eq_coe_iff, eq_sub_iff_add_eq, eq_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
