module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.OmitProof


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C] [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

namespace FaceLimit

variable {X : Subtype p ⥤ C} (F : FaceLimit X) {ℓ : ℝ} {bw : ι → ℝ} {J K : Finset ι}

/-- For a nonempty base face, the cube of formal faces obtained by inserting
other axes has cohomology only at the top. -/
theorem cube_exact (hX : Stable X b ℓ bw)
    (D J : Finset ι) (hne : D.Nonempty) (hdj : Disjoint D J)
    (hD : (↑D : Set ι) ⊆ b.axes) (hJ : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) (hi : i < J.card) :
    ((cubeFr J).cochain
      ((show Monotone (fun s : Subsets J => D ∪ s.val)
          from fun _ _ h => Finset.union_subset_union le_rfl h).functor ⋙ F.diagram)).ExactAt i := by
  exact Proof.cube_exact F hX D J hne hdj hD hJ i hi


theorem map_mono (hX : Stable X b ℓ bw)
    (h : K ⊆ J) (hJ : (↑J : Set ι) ⊆ b.axes) :
    Mono (F.diagram.map (homOfLE h)) := by
  exact Proof.map_mono F hX h hJ

/-- Omission: isomorphism below top degree on the smaller block. -/
theorem isIso_faceRes_H (hX : Stable X b ℓ bw)
    (d : ℤ) (h : K ⊆ J) (hJ : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) (hi : i < (K.card : ℤ) + d) :
    IsIso (HomologicalComplex.homologyMap ((faceRes (C:=C) d h).app F.diagram) i) := by
  exact (Proof.drop F hX d h hJ i).2 hi

/-- Omission: injectivity also at top degree on the smaller block. -/
theorem mono_faceRes_H (hX : Stable X b ℓ bw)
    (d : ℤ) (h : K ⊆ J) (hJ : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) (hi : i ≤ (K.card : ℤ) + d) :
    Mono (HomologicalComplex.homologyMap ((faceRes (C:=C) d h).app F.diagram) i) := by
  exact (Proof.drop F hX d h hJ i).1 hi

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
