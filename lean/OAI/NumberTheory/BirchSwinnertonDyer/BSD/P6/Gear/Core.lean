module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.CoreImpl.CoreImpl

/-!
# Gear exists and detects face-limit cohomology

Here package the non-equivariant theory. We only need a short
system satisfying the Fast12 axioms of Stars. For detection
theorem we may apply any additive functor into a suitable
abelian category.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G] {u : Aster I G → Prop}
  {d : Base I G} {ℓ : ℝ} {bw : I → ℝ}
  {C D : Type*} [Category* C] [Preadditive C]
  [FDel C] [HasFastSums C]
  [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
  {X : Subtype u ⥤ C} {A : Sample u} {K : CochainComplex C ℤ}

/-- There is a scene and it supplies (non-equivariant) fresh legs.
In particular every firm gear has anchors. -/
theorem productive (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw) :
    ∃ s : Scene d X, s.Productive ℓ bw := by
  exact CoreImpl.productive hp hx

/-- The image of a realized anchor on cohomology is isomorphic
to face-limit cohomology. -/
theorem detect (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw)
    {k i : ℤ} (hi : i ≤ k) (firm : Firm ℓ bw k A)
    {s : Scene d X} {a : Gear X A K} {p : PMor k K K}
    (localP : s.Local a a p) (stay : s.Stays a a p)
    (U : C ⥤ D) [U.Additive]
    (F : FaceLimit (X ⋙ U)) :
    Nonempty (image ((p.map U).H hi) ≅
      ((faceCochain 0 A.block).obj F.diagram).homology i) := by
  exact CoreImpl.detect hp hx hi firm localP stay U F

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
