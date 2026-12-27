module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AdditiveExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Wash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace

/-!
# Vanishing of stabilized realized cohomology via delayed complement
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts HasFastSums.hasFiniteBiproducts

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFastSums C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
variable {ℓ : ℝ} {bw : ι → ℝ} {J : Finset ι}

/-- Formal cohomology vanishes when the realization inverts complements of
all sufficiently delayed endomorphisms (object-dependent bound). -/
theorem Fast12.formal_zero {X : Subtype p ⥤ C} (h : Fast12 X ℓ bw) (hp : Stage b ℓ p)
    (U : C ⥤ D) [U.Additive]
    (hu : ∀ M, ∃ r, ∀ g : M ⟶ M, Del r g → IsIso (U.map (𝟙 _ - g)))
    (F : FaceLimit (X ⋙ U))
    (j : (↑J : Set ι) ⊆ b.axes)
    (d i : ℤ) (size : i - d + 1 ≤ J.card) :
    IsZero (((faceCochain d J).obj F.diagram).homology i) := by
  have h' := h.map (FKar.of C)
  let E := h'.extension hp
  have s := hp.span.fast13 E (h'.fast13 hp.span.small)
  let E' := (E.toExtension.realize E.placid (FKar.extend U)).transport
    (Functor.isoWhiskerLeft X (FKar.extendIso U))
  refine Ouro.vanish (FKar.extend U) ?_ s hp.pos (F.wide hp.domain E') j d i (by omega)
  intro M
  obtain ⟨r,k⟩ := hu M.X
  exact ⟨r,fun g gd => FKar.extend_compl U g (k g.f gd)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
