import OAI.CategoryTheory.DG.NullaryRepresentability
import OAI.Geometry.Skein.DecorationDescent.PowerDiagram

/-!
Nullary objects in a power diagram of decorations are classified by a prism and
a base object. For an aspherical base, forgetting the decoration is homotopy
initial on nullary objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace Geometry.Skein.DecorationDescent
open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {J : Type} [SmallCategory J] (T) (p : J ⥤ FiniteNonempty) {i j k : J}

lemma asphericNullary_powerIndex : AsphericNullary (PowerIndex T p) :=
  (Grothendieck.representableNullaryComponents _
      (fun _ => Grothendieck.representableNullaryComponents _
        (fun _ => (TermContext.uniqueNullary _).representableNullaryComponents))).asphericNullary

open OAI.CategoryTheory.DG.Grothendieck OAI.CategoryTheory.DG.ActiveCat
  OAI.CategoryTheory.DG.SplitExtension.Initial

def prismLevel : Nullary (PowerIndex T p) ⥤ Topology.Prismᵒᵖ × J where
  obj x := ((underlying x).fiber.base, (underlying x).base)
  map f := (f.hom.underlying.fiber.base, f.hom.underlying.base)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma prismLevel_equiv : (prismLevel T p).IsEquivalence where
  faithful := ⟨by
    intro x y f g e
    ext
    apply ActiveCat.Hom.ext
    refine powerEnvelope_ext T p (congrArg Prod.snd e) ?_
    exact (Grothendieck.blank_base (fun _ => TermContext.uniqueNullary _)
      ((strictTransport (shift T p) f.hom.underlying.base).preservesSlots.blank _ x.property)
      y.property).1 (congrArg Prod.fst e)⟩
  full := ⟨by
    intro x y f
    obtain ⟨g, h⟩ := (Grothendieck.blank_base (fun _ => TermContext.uniqueNullary _)
      ((strictTransport (shift T p) f.2).preservesSlots.blank _ x.property)
      y.property).2 f.1
    exact ⟨homMk ⟨f.2, g⟩, Prod.ext h rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨P, j⟩
    obtain ⟨x, h⟩ :=
      (TermContext.uniqueNullary (ColorsOverPrism (level T (p.obj j)) P)).exists_nullary
    exact ⟨⟨⟨⟨j, ⟨P, x⟩⟩⟩, h⟩, ⟨Iso.refl _⟩⟩⟩

open Limits in
lemma nullaryInitial_forgetDecoration (a : Aspheric J) :
    (DecorationDescent.forgetDecoration T p).NullaryInitial := by
  have :=
    Grothendieck.nullaryOut_isEquivalence (IndexedSubstitution.indexedCat
        (ColorsOverPrism (plain U))) (fun _ => TermContext.uniqueNullary _)
  have := prismLevel_equiv T p
  rw [PreservesCuts.NullaryInitial,
    ← HomotopyInitial.post_equivalence_iff _ (nullaryOut (IndexedSubstitution.indexedCat (ColorsOverPrism (plain U))))]
  have drop : HomotopyInitial ((const J).obj (Discrete.mk ())) :=
    (AsphericComponents.discrete _).mpr ((aspheric_iff_terminal terminalIsTerminal).mp a)
  exact (HomotopyInitial.left_adjoint (prismLevel T p)).comp
    (((HomotopyInitial.left_adjoint (𝟭 Topology.Prismᵒᵖ)).prod drop).comp
      (HomotopyInitial.left_adjoint (prod.rightUnitor _)))

end Geometry.Skein.DecorationDescent

end

end OAI
