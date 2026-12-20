module
public import OAI.NumberTheory.BSD.AG.Pos.Generated
public import OAI.NumberTheory.BSD.AG.Pos.Setup

/-! Generation of theta multiples. -/

public section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

namespace Curve

theorem generated_two (E : Geo) : ((2 : ℕ) • θ E).Generated :=
  (pencil E).generated

theorem generated_three (E : Geo) : ((3 : ℕ) • θ E).Generated := by
  rcases θ_cases E with ⟨h,ht⟩|e
  · exact Line.Pencil.generated {
      s := Z E ^ 3
      t := Y E
      hs := ht.section_z.pow 3
      ht := ht.section_y
      gen x := by
        by_cases hz : IsUnit (Z E x)
        · exact Or.inl (hz.pow 3)
        · right
          obtain ⟨hx,e⟩ := (coord x).nonunit hz
          rw [e]
          exact hx.neg }
  · rw [e, smul_zero]
    exact .zero

end Curve

end OAI.NumberTheory.BSD.AG
