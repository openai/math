module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered.Join


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Stars

universe v u v' u'

variable {ι G : Type} [LinearOrder ι] [Group G]
  {p : Aster ι G → Prop} {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasCofilteredLimitsOfSize.{v,v} C] [AB5StarOfSize.{v,v} C]
  {X : Subtype p ⥤ Pro C} {D : Filtered X}

omit [AB5StarOfSize.{v,v} C] [LinearOrder ι] in
theorem Cuts.subdivision (h : D.Cuts) : Subdivision X := by
  exact h.subdivision_run

omit [AB5StarOfSize.{v,v} C] in
theorem Basic.acyclicShrink (h : D.Basic) : AcyclicShrink X := by
  exact h.shrink_run

theorem Insert.acyclicInsert (h : D.Insert ℓ bw) : AcyclicInsert X ℓ bw := by
  exact h.insert_run

theorem tests12 (h : D.Basic) (k : D.Insert ℓ bw) : Tests12 X ℓ bw :=
  ⟨h.subdivision, h.acyclicShrink, k.acyclicInsert⟩

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C' : Type u'} [Category.{v'} C'] [Abelian C']
  [HasLimitsOfSize.{0,0} C'] [AB5StarOfSize.{0,0} C']

/-- The germ system after applying an exact functor has vanishing
formal cohomology, in degrees < #vertices + d (singleton in 1+d). -/
theorem vanishing' (h : D.Cuts) (k : D.Insert ℓ bw) (s : D.Speed)
    (stage : Stage b ℓ p) (long_or_shrink : p = b.Valid ∨ AcyclicShrink X)
    (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    (F : Pro C ⥤ C') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y : Subtype p ⥤ C'} (e : X ⋙ F ≅ Y) (A : FaceLimit Y)
    (d i : ℤ) (size : i - d + 1 ≤ J.card) :
    ((faceCochain d J).obj A.diagram).ExactAt i := by
  exact vanishing_impl F h k s stage long_or_shrink J axes e A d i size

theorem vanishing (h : D.Basic) (k : D.Insert ℓ bw) (s : D.Speed)
    (stage : Stage b ℓ p) (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    (F : Pro C ⥤ C') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y : Subtype p ⥤ C'} (e : X ⋙ F ≅ Y) (A : FaceLimit Y)
    (d i : ℤ) (size : i - d + 1 ≤ J.card) :
    ((faceCochain d J).obj A.diagram).ExactAt i :=
  vanishing' h.toCuts k s stage (.inr h.acyclicShrink) J axes F e A d i size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
