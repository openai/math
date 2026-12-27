module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic

/-!
# Normalizing evaluation over the identity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}

/-- Same as `u x`, but with the source stalk using normalized index (x instead of
`(CMap.id X) x`). Helpful for stating simp lemmas targeting expressions `u x a`,
since simp tends to normalize the index in the implicit source type parameter
before matching. -/
abbrev Map.here {B : Sheaf X} (u : A.Hom B i) (x : X) : (A.stalk x).Hom (B.stalk x) i :=
  u x


/-- Same as `u y`, but with a `no_index` annotation to ignore the index of the
source stalk. General-purpose version of `here` for simp patterns. -/
abbrev Map.getHere {B : Sheaf Y} {f : CMap Y X} (u : A.Map f B i) (y : Y) :
    (A.stalk (no_index (f y))).Hom (B.stalk y) i :=
  u y

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
