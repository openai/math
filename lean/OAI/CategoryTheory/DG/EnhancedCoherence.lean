import OAI.CategoryTheory.BigradedDG.Morita.EnhancedTensor
import OAI.Geometry.Skein.SignedDisk.MovieMap.Homology

/-!
Associativity, unit and interchange comparisons of layouts lift to enhanced isomorphisms.
-/

/-! ## Hall layout comparisons as enhanced isomorphisms -/

namespace OAI.CategoryTheory.DG.HasEnhancedIso

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk OAI.Geometry.Skein.SignedDisk.ResolutionCube
  OAI.Geometry.Skein.SignedDisk.MovieMap BigradedDG.Morita.StrictTensor TwistedComplex

variable {a b c d g h i j k : WebSector.BoundaryDegree} {t : WebSector.Base}

lemma horizontalLeft :
    HasEnhancedIso (tensorLeft (unitComplex t a) ≫₀ stackFunctor t)
      (idFunctor (WebComplexes t a b)) stackLeftUnitIso := by
  refine of_representatives (fun x => IsoRepresentative.ofStrictIso (stackLeftUnitor x)) ?_
  intro x y f
  rw [map_comp, map_tensorLeft]
  exact stackLeftUnitor_nat f

lemma horizontalRight :
    HasEnhancedIso (tensorRight (unitComplex t b) ≫₀ stackFunctor t)
      (idFunctor (WebComplexes t a b)) stackRightUnitIso := by
  refine of_representatives (fun x => IsoRepresentative.ofStrictIso (stackRightUnitor x)) ?_
  intro x y f
  rw [map_comp, map_tensorRight]
  exact stackRightUnitor_nat f

lemma verticalLeft :
    HasEnhancedIso (tensorLeft (unitComplex t 0) ≫₀ sideFunctor (zero_add a).symm
        (zero_add b).symm t)
      (idFunctor (WebComplexes t a b)) sideLeftUnitIso := by
  refine of_representatives (fun x => IsoRepresentative.ofStrictIso (sideLeftUnitor x)) ?_
  intro x y f
  rw [map_comp, map_tensorLeft]
  exact sideLeftUnitor_nat f

section

variable {S T U V W : Morita.BundledCategory}

lemma assocStep (F : T.tensorProduct U ⥤₀ V) (G : S.tensorProduct V ⥤₀ W)
    {x x' : S} {y y' : T} {z z' : U}
    (u : S.homComplex x x') (v : T.homComplex y y') (w : U.homComplex z z') :
    map (associatorHom ≫₀ tensorFunctor (idFunctor S) F ≫₀ G) ((u ⊗₀ v) ⊗₀ w) =
      map G (u ⊗₀ map F (v ⊗₀ w)) := by
  have h := map_tensorFunctor (idFunctor S) F u (v ⊗₀ w)
  have k := map_comp_of_eq (G := G) h rfl
  exact map_comp_of_eq (map_associatorHom u v w) k

end

lemma horizontalAssoc :
    HasEnhancedIso
      (tensorFunctor (stackFunctor (a := a) (b := b) (c := c) t) (idFunctor _) ≫₀ stackFunctor
          (c := d) t)
      (associatorHom ≫₀ tensorFunctor (idFunctor _) (stackFunctor t) ≫₀ stackFunctor t)
      (fun x => stackAssocIso x.1.1 x.1.2 x.2) := by
  refine test (Generators.box (.box (.all _) (.all _)) (.all _))
    (fun x => IsoRepresentative.ofStrictIso (stackAssoc x.1.1 x.1.2 x.2)) ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ _ ⟨_, w, ⟨u, v, _, _, rfl⟩, _, rfl⟩
  rw [assocStep, map_comp, map_tensorFunctor]
  exact stackAssoc_nat u v w

section

variable {S T U V A B C : Morita.BundledCategory}

lemma twistStep (F : S.tensorProduct U ⥤₀ A) (G : T.tensorProduct V ⥤₀ B)
    (H : A.tensorProduct B ⥤₀ C)
    {x x' : S} {y y' : T} {z z' : U} {s s' : V}
    (u : S.homComplex x x') {v : T.homComplex y y'} {w : U.homComplex z z'} (n : V.homComplex s s')
    {p q} (hv : Homogeneous p v) (hw : Homogeneous q w) :
    map (Morita.StrictTensor.interchange ≫₀ tensorFunctor F G ≫₀ H) ((u ⊗₀ v) ⊗₀ w ⊗₀ n) =
      koszulSign p q • map H (map F (u ⊗₀ w) ⊗₀ map G (v ⊗₀ n)) := by
  have h := Morita.StrictTensor.map_interchange u n hv hw
  have k := map_comp_of_eq (G := H) (map_tensorFunctor F G (u ⊗₀ w) (v ⊗₀ n)) rfl
  exact map_comp_of_eq h (map_smul_of_eq (koszulSign p q) k)

lemma square_of_chain_equality {x x' y y' : S} {p : ChainIso S x y} {q : ChainIso S x' y'}
    {f : S.homComplex x x'} {g : S.homComplex y y'} {c : ℂ}
    (h : q.val ⊚₀ f = c • (g ⊚₀ p.val)) :
    IsoRepresentative.Square (.ofStrictIso p) (.ofStrictIso q) f (c • g) := by
  change q.val ⊚₀ f = (c • g) ⊚₀ p.val
  rw [map_smul, LinearMap.smul_apply, h]

end

lemma interchange (l : i = a+d) (m : k = b+g) (r : j = c+h) :
    HasEnhancedIso
      (tensorFunctor (stackFunctor (b := b) t) (stackFunctor (b := g) t) ≫₀ sideFunctor l r t)
      (Morita.StrictTensor.interchange ≫₀ tensorFunctor (sideFunctor l m t)
          (sideFunctor m r t) ≫₀ stackFunctor t)
      (fun x => interchangeIso l m r x.1.1 x.1.2 x.2.1 x.2.2) := by
  refine test (Generators.box (.box (.all _) (.graded _)) (.box (.graded _) (.all _)))
    (fun x => IsoRepresentative.ofStrictIso (ResolutionCube.interchange l m r x.1.1 x.1.2 x.2.1 x.2.2)) ?_
  rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ _
    ⟨_, _, ⟨u, v, _, ⟨p, hv⟩, rfl⟩, ⟨w, n, ⟨q, hw⟩, _, rfl⟩, rfl⟩
  rw [twistStep _ _ _ u n hv hw, map_comp, map_tensorFunctor]
  exact square_of_chain_equality (interchange_nat l m r u v w n hv hw)

end

end OAI.CategoryTheory.DG.HasEnhancedIso
