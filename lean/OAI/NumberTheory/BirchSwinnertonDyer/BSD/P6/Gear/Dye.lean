module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Shiny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.DyeImpl.DyeImpl

/-!
# Gear exists equivariantly

Use the marked transfer theorem. Pass decoration criteria
to the fast Karoubi envelope, take a strict long extension, and
descend the marked transfers to gear.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [Group G] {u : Aster I G → Prop}
  {C : Type*} [Category* C] [Preadditive C] [FDel C]
  {X : Subtype u ⥤ C} {ℓ : ℝ} {bw : I → ℝ} {R : Ink X}

variable [LinearOrder I] [HasFastSums C]

theorem dyed {d : Base I G} (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw)
    (h : Gleam X R) (s : Shiny X R ℓ bw) :
    ∃ t : Scene d X, t.Productive ℓ bw R := by
  exact DyeImpl.dyed hp hx h s

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
