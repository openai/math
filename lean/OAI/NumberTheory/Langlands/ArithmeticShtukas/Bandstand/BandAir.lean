module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Map
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Tensor

/-! Air on the bandstand. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [HaveSun] [B.R.Full]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable (T : Tower B) [HasPicard T.K] [LevelPolicy T.K] (f : Festival B P R) (g : Config F)
variable (S : Finset Nat.Primes)

theorem air : (bandstand T f g S).audition.Air where
  pair := by
    rintro _ _ _ _ _ _ _ ⟨_, hx⟩ ⟨_, hy⟩
    exact hx.diffLaw hy
  spec := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h, hx⟩ u
    exact ⟨h, hx.spec u⟩
  echo := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨h, hx⟩ u
    exact (hx.echo u).mono fun _ h' => ⟨h, h'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
