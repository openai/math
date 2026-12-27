module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.StabilizeProof


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat
open HomologicalComplex (homologyMap)

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C] {ℓ : ℝ} {bw : ι → ℝ}

namespace FaceLimit

/-- On cohomology, evaluation in a firm scheme is a split injection, naturally
for systems satisfying the stability hypotheses with common parameters.
This is the abelian case of the deleted-join retraction. -/
theorem natural_split [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    (b : Base ι G) (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d + 2 ≤ A.block.card) :
    ∃ r : ∀ ⦃X : Subtype p ⥤ C⦄ (F : FaceLimit X), Stable X b ℓ bw →
      (((A.cochain d).obj X).homology i ⟶
        ((faceCochain d A.block).obj F.diagram).homology i),
      (∀ ⦃X⦄ (F : FaceLimit X) hX, homologyMap (F.eval d A) i ≫ r F hX = 𝟙 _) ∧
      ∀ ⦃X Y⦄ (F : FaceLimit X) (H : FaceLimit Y) hX hY (η : X ⟶ Y),
        homologyMap ((A.cochain d).map η) i ≫ r H hY =
          r F hX ≫ homologyMap ((faceCochain d A.block).map (F.map H η)) i := by
  exact Proof.natural_split b A firm d i size

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
variable {X : Subtype p ⥤ C} (F : FaceLimit X)

theorem split_eval (hX : Stable X b ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d + 2 ≤ A.block.card) :
    IsSplitMono (homologyMap (F.eval d A) i) := by
  obtain ⟨r,h,_⟩ := natural_split (C:=C) b A firm d i size
  exact ⟨⟨r F hX,h F hX⟩⟩

/-- One more degree of injectivity. -/
theorem mono_eval (hX : Stable X b ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d + 1 ≤ A.block.card) :
    Mono (homologyMap (F.eval d A) i) := by
  exact Proof.mono_eval F hX A firm d i size

theorem isIso_eval_bottom (hX : Stable X b ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw) (size : 3 ≤ A.block.card)
    (d : ℤ) :
    IsIso (homologyMap (F.eval d A) (1 + d)) := by
  exact Proof.isIso_eval_bottom F hX A firm size d

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
