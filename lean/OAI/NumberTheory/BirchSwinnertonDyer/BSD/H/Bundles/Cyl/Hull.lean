module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.Surjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FP.Universal
import Mathlib.CategoryTheory.Abelian.ShortExact

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
## A monoidal abelian hull
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory

namespace BSD.H.Bundles.Cyl

open SharedCat

universe u

variable {P A : Type u}
  [SmallCategory P] [Preadditive P] [HasFiniteLimits P]
  [MonoidalCategory P] [SymmetricCategory P] [MonoidalPreadditive P]
  [SmallCategory A] [Abelian A] [Length A]

/-- A realization of pieces P in A lifted to a monoidal abelian hull. -/
structure Hull (F : P ⥤ A) where
  G : Type u
  [cat : SmallCategory G]
  [abelian : Abelian G]
  [monoidal : MonoidalCategory G]
  [symmetric : SymmetricCategory G]
  [rightExact : TensorRightExact G]
  [length : Length G]
  j : P ⥤ G
  [additive : j.Additive]
  [braided : j.Braided]
  spans : Regular.Spans j
  π : G ⥤ A
  [additiveπ : π.Additive]
  [lex : PreservesFiniteLimits π]
  [rex : PreservesFiniteColimits π]
  len_π : π.LenPres
  val : j ⋙ π ≅ F

namespace Hull

attribute [instance] cat abelian monoidal symmetric rightExact length
  additive braided additiveπ lex rex

instance {F : P ⥤ A} (H : Hull F) : H.π.Faithful := H.len_π.faithful

end Hull

end BSD.H.Bundles.Cyl

end

end

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory

namespace BSD.H.Bundles.Cyl

open SharedCat

universe u

variable {P A G : Type u}
  [SmallCategory P] [Preadditive P] [HasFiniteLimits P]
  [MonoidalCategory P] [SymmetricCategory P] [MonoidalPreadditive P]
  [SmallCategory A] [Abelian A] [Length A]
  [SmallCategory G] [Abelian G]
  {F : P ⥤ A} [F.Additive] [PreservesFiniteLimits F] [F.Faithful]

namespace Hull

omit [PreservesFiniteLimits F] in
lemma finish (h : Regular.TensorCondition F)
    (j : P ⥤ G) [j.Additive] [PreservesFiniteLimits j] (hs : Regular.Spans j)
    (π : G ⥤ A) [PreservesFiniteLimits π] [PreservesFiniteColimits π] [π.Faithful]
    (e : j ⋙ π ≅ F) : Nonempty (Hull F) := by
  have : j.Faithful := by
    constructor
    intro X Y f g w
    apply F.map_injective
    rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, ← e.hom.naturality]
    simp only [Functor.comp_map,w]
  have iff (s : ShortComplex P) :
      (s.map F).ShortExact ↔ (s.map j).ShortExact :=
    (ShortComplex.shortExact_iff_of_iso (s.mapNatIso e.symm)).trans
      (ShortExact.shortExact_map_iff π (S := s.map j))
  obtain ⟨⟨_,_,_,_⟩⟩ := Regular.exists_tensor j hs fun X s hs ↦
    (iff _).mp (h X s ((iff s).mpr hs))
  let : Length G :=
    .ofLen (Length.chosen.precomp π) (Length.chosen.faithful_precomp π Length.faithful)
  exact ⟨{
    G := G
    j := j
    spans := hs
    π := π
    additiveπ := π.additive_of_preserves_binary_products
    len_π := fun _ ↦ rfl
    val := e
  }⟩

open Localization.Construction

omit [PreservesFiniteLimits F] in
lemma finish_fp (h : Regular.TensorCondition F)
    (j : P ⥤ G) [j.Additive] [PreservesFiniteLimits j] [j.Full]
    (gen : ∀ X : G, ∃ (Y : P) (p : j.obj Y ⟶ X), Epi p)
    (π : G ⥤ A) [PreservesFiniteLimits π] [PreservesFiniteColimits π]
    (e : j ⋙ π ≅ F) : Nonempty (Hull F) := by
  let Q := π.kernel.isoModSerre.Q
  have t := Serre.inverts_of_kills π.kernel π (fun _ ↦ id)
  have := Serre.lift_faithful π π.kernel t (fun _ ↦ id)
  have : PreservesFiniteLimits (j ⋙ Q) := comp_preservesFiniteLimits ..
  refine finish h (j ⋙ Q) ?_ (lift π t) ?_
  · intro X Y f
    induction X using Serre.ind π.kernel with
    | obj X =>
      obtain ⟨Z,r,g,hr,hg⟩ := Serre.exists_roof π.kernel f
      obtain ⟨W,p,hp⟩ := gen Z
      obtain ⟨b,hb⟩ := j.map_surjective (p ≫ g)
      have : IsIso (Q.map r) := π.kernel.isoModSerre.Q_inverts r hr
      refine ⟨W,Q.map p ≫ Q.map r,b,inferInstanceAs (Epi (Q.map p ≫ Q.map r)), ?_⟩
      change _ = Q.map (j.map b)
      rw [hb, assoc, hg, Q.map_comp]
  · exact eqToIso (by change j ⋙ π.kernel.isoModSerre.Q ⋙ lift π t = _; rw [fac]) ≪≫ e

public theorem exists_of (h : Regular.TensorCondition F) :
    Nonempty (Hull F) :=
  have : HasFiniteBiproducts P := .of_hasFiniteProducts
  finish_fp h (FP.y P) (fun X ↦ ⟨_,FP.π X,inferInstance⟩) (FP.extend F) (FP.extendIso _)

end Hull
end BSD.H.Bundles.Cyl

end OAI.NumberTheory.BirchSwinnertonDyer
