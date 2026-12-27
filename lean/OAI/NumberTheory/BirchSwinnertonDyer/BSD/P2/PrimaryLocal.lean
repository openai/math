module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.World

/-! # The local test interface for primary worlds -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Preservation of the local tests. -/
structure LocTests.Maps {X Y : Type*} (s : LocTests X) (t : LocTests Y)
    (f : X → Y) : Prop where
  costLe {x r} : s.costLe x r → t.costLe (f x) r
  span {v k x y} : s.span v k x y → t.span v (f k) (f x) (f y)
  le {v d x y} : s.le v d x y → t.le v d (f x) (f y)

namespace Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count _root_.CategoryTheory CategoryTheory

/-- World local rules. Used with coords giving unit capacity. -/
structure World.Local {σ : Scale} {F : Level} (w : World σ F) (r : Option Level → ℝ)
    (c : Coords σ) : Prop where
  costLe_fmap (u) (x) : (w.loc c u).costLe (Subobject.fmap w.inc x) 0
  costLe_inf {u x y s t}
    (hx : (w.loc c u).costLe x s) (hy : (w.loc c u).costLe y t) :
    (w.loc c u).costLe (x ⊓ y) (s + t)
  le_of_le {u v d x y} : x ≤ y → (w.loc c u).le v d x y
  period {u} (hu : 0 < u) : Period r (Set.Iic F) u (w.loc c u) (w.cut c u) true
  push {u v} (f : wire F c u ⟶ wire F c v) [Mono f] :
    (w.loc c u).Maps (w.loc c v) (Subobject.push (w.inc.map f))

end Primary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
