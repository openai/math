module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Closure
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen

/-! Access to the private-bodied Gen for other constructor implementations. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
open Row
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory
variable {F : Type} [Field F] [NumberField F] [Places F]
variable {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} {X : m.rig (𝓞 F)}

theorem gen_families (x : Trail σ s X) (p : ℝ) : Gen x p = Families x p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
