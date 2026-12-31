module

public import OAI.NumberTheory.Langlands.Geometry
public import OAI.NumberTheory.Langlands.FieldMotionGroups

/-! The kernel of the splitter action. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (g : Config F)

theorem frob_one (x : TimeGroup K) :
    g.frob x = 1 ↔ x.2 ∈ KF K g.i := by
  rw [mem_KF]
  exact g.split.proj_eq_one (σ := TimeGroup.gal K x)

theorem frob_one_iff (x : TimeGroup K) :
    g.frob x = 1 ↔ ∃ z, ZF.subtype K g.i z = x := by
  rw [frob_one]
  exact ⟨fun h => ⟨(x.1, ⟨x.2,h⟩), rfl⟩, by rintro ⟨z,rfl⟩; exact z.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
