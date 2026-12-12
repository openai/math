import OAI.CategoryTheory.DG.MarkedBimodule.Basic
import OAI.CategoryTheory.DG.SegalKernel.BaseChange
import OAI.CategoryTheory.DG.SegalKernel.VertexAction

/-!
The action on a derived pairing of classes agrees with the pairing of the two actions.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open GrassmannH DerivedHom

namespace MoritaObj

section

variable {I J K I' J' K' : Type}
  {A : BigradedDG.Morita.IndexedCategory I} {B : BigradedDG.Morita.IndexedCategory J}
    {C : BigradedDG.Morita.IndexedCategory K}
  {A' : BigradedDG.Morita.IndexedCategory I'} {B' : BigradedDG.Morita.IndexedCategory J'}
    {C' : BigradedDG.Morita.IndexedCategory K'}
  (F : BigradedDG.Morita.DGFunctor A A') (G : BigradedDG.Morita.DGFunctor B B')
    (H : BigradedDG.Morita.DGFunctor C C')

lemma Restriction.grassmann_cmp (P : BigradedDG.Morita.Bimodule A' B')
    (Q : BigradedDG.Morita.Bimodule B' C') {a b c}
    (p : (P.res F G).grassmannH a b) (q : (Q.res G H).grassmannH b c) :
    mapGrassmannH (ho (cmp F G H P Q)) (p ⋈ₕ q) =
      GrassmannH.barPair (P := P) (Q := Q) (i := F.obj a) (j := G.obj b) (k := H.obj c) p q :=
  GrassmannH.post_change (cmp_barPair F G H P Q) p q

lemma grassmann_res {P Q : BigradedDG.Morita.Bimodule A' B'} (f : DerivedHom P Q)
    {a b} (p : (P.res F G).grassmannH a b) :
    mapGrassmannH (restrictBimodule F G f) p = mapGrassmannH (i := F.obj a) (j := G.obj b) f p := by
  rw [DerivedHom.mapGrassmannH, DerivedHom.fiberH_restrictBimodule]; rfl

end

open BicategoryData Restriction

variable {A B C A' B' C' : DG.DGCat}

lemma grassmann_map {P P' : bimodules A B} {Q Q' : bimodules B C}
    (f : DerivedHom P P') (g : DerivedHom Q Q')
    {a b c} (p : P.grassmannH a b) (q : Q.grassmannH b c) :
    mapGrassmannH (bicategory.map f g) (p ⋈ₕ q) = mapGrassmannH f p ⋈ₕ mapGrassmannH g q :=
  GrassmannH.post_nat (map_barPair f g) p q

lemma grassmann_unit (F : A ⟶ A') (a : A.Obj) :
    mapGrassmannH (ho (unit (funOf F))) (ident A a) = ident A' (F.obj a) :=
  (mapGrassmannH_ho (unit (funOf F)) (i := a) (j := a) (ident A a)).trans
    (via_ident F a)

def fiberPairings : FiberPairings bicategory.toBicategoryStruct (fun A : DG.DGCat => A.Obj) where
  Values P := P.obj.grassmannH
  map f := mapGrassmannH f
  id := mapGrassmannH_id
  comp f g _ _ p := mapGrassmannH_comp f g p
  one {A} a := ident A a
  pair p q := p ⋈ₕ q
  naturality := grassmann_map
  left {A _ P a _} p :=
    (mapGrassmannH_l (A := BigradedDG.Morita.IndexedCategory.ofCategory A) (P := P.obj) (i := a) (i' := a) (ident A a) p).trans
      (GrassmannH.one_leftAct p)
  right {_ B P _ b} p :=
    (mapGrassmannH_r (B := BigradedDG.Morita.IndexedCategory.ofCategory B) (P := P.obj) (j := b) (j' := b) p (ident B b)).trans
      (GrassmannH.rightAct_one p)
  assoc := mapGrassmannH_α

def restrictEquiv (F : A ⟶ A') (G : B ⟶ B') {a a' b b'}
    (s : F.obj a = a') (t : G.obj b = b') (P : bicategory.hom A' B') :
    fiberPairings.Values ((restrictions.res F G).obj P) a b ≃ fiberPairings.Values P a' b' := by
  subst a' b'
  exact Equiv.refl (P.obj.grassmannH (F.obj a) (G.obj b))

attribute [local irreducible] mapGrassmannH GrassmannH.barPair
def restrictionMarks : restrictions.RestrictionOnFibers fiberPairings where
  MapsLabel F a a' := F.obj a = a'
  refl _ := rfl
  restrictEquiv := restrictEquiv _ _
  naturality {A B A' B' F G a a' b b'} s t x y u p := by
    subst a' b'
    exact grassmann_res (funOf F) (funOf G) u (a := a) (b := b) p
  restrictEquiv_unit {A A' F a a'} s := by
    subst a'
    exact grassmann_unit F a
  restrictEquiv_idResApp {A B a b P} p := mapGrassmannH_id (show P.obj.grassmannH a b from p)
  restrictEquiv_cmp {A B C A' B' C' F G H a a' b b' c c'} s t u P Q p q := by
    subst a' b' c'
    exact grassmann_cmp (funOf F) (funOf G) (funOf H) P.obj Q.obj
      (a := a) (b := b) (c := c) p q

lemma restrictionMarks_take (F : A ⟶ A') (G : B ⟶ B') {a : A.Obj} {b : B.Obj}
    (P : bicategory.hom A' B')
    (p : fiberPairings.Values ((restrictions.res F G).obj P) a b) :
    restrictionMarks.restrictEquiv (f := F) (g := G) rfl rfl P p = p := rfl

end MoritaObj

namespace SegalKernel
attribute [local irreducible] mapGrassmannH GrassmannH.barPair

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y Z T : ModuleDiagram A loose}

abbrev StringClass (P : SegalKernel X Y) (x : VertexString V) := (bimoduleAt P x).grassmannH

variable {P P₁ : SegalKernel X Y} {Q Q₁ : SegalKernel Y Z} {R : SegalKernel Z T}
  (hx : X.Segal) (hy : Y.Segal) (hz : Z.Segal)
  {x : VertexString V} {a : (X.obj x).Obj} {b : (Y.obj x).Obj} {c : (Z.obj x).Obj}
    {d : (T.obj x).Obj}

@[elab_without_expected_type]
def mapStringClass (f : P ⟶ P₁) (p : StringClass P x a b) : StringClass P₁ x a b :=
  mapGrassmannH (mapBimodule f x) p

@[elab_without_expected_type]
def pairStringClasses (p : StringClass P x a b) (q : StringClass Q x b c) :
    StringClass (compose hy P Q) x a c :=
  mapGrassmannH (compComparison hy P Q x) (p ⋈ₕ q)

lemma mapStringClass_id (p : StringClass P x a b) : mapStringClass (𝟙 P) p = p := by
  rw [mapStringClass, bimoduleAt_id, mapGrassmannH_id]

lemma mapStringClass_comp {P₂ : SegalKernel X Y} (f : P ⟶ P₁) (g : P₁ ⟶ P₂)
    (p : StringClass P x a b) :
    mapStringClass (f ≫ g) p = mapStringClass g (mapStringClass f p) := by
  rw [mapStringClass, bimoduleAt_comp, mapGrassmannH_comp]
  rfl

lemma mapStringClass_horizComp (f : P ⟶ P₁) (g : Q ⟶ Q₁)
    (p : StringClass P x a b) (q : StringClass Q x b c) :
    mapStringClass (horizComp hy f g) (pairStringClasses hy p q) = pairStringClasses hy
      (mapStringClass f p) (mapStringClass g q) := by
  unfold mapStringClass pairStringClasses
  rw [← mapGrassmannH_comp, ← compComparison_naturality, mapGrassmannH_comp,
      MoritaObj.grassmann_map]

lemma grassmann_unitComparison {a' : (X.obj x).Obj} (u : GrassmannHomH (X.obj x) a' a) :
    mapGrassmannH (unitComparison hx x) (i := a) (j := a') u = u := by
  rw [unitComparison, mapGrassmannH_ho]
  exact arrow_id u

@[elab_without_expected_type]
abbrev unitClass (hx : X.Segal) (x : VertexString V) (a : (X.obj x).Obj) :
    StringClass (identity hx) x a a :=
  ident (X.obj x) a

lemma mapStringClass_right' {b' : (Y.obj x).Obj}
    (p : StringClass P x a b) (u : StringClass (identity hy) x b b') :
    mapStringClass (rightIso hy P).hom (pairStringClasses hy p u) =
      p ◁ₕ (show GrassmannHomH (Y.obj x) b' b from u) := by
  let y : (BigradedDG.Morita.IndexedCategory.ofCategory (Y.obj x)).diagonal.grassmannH b b' := u
  have h := congrArg (mapGrassmannH · (p ⋈ₕ y)) (compComparison_right hy P x)
  rw [mapGrassmannH_comp, MoritaObj.grassmann_map, grassmann_unitComparison, mapGrassmannH_id,
      mapGrassmannH_comp, mapGrassmannH_r] at h
  exact h

lemma mapStringClass_right (p : StringClass P x a b) :
    mapStringClass (rightIso hy P).hom (pairStringClasses hy p (unitClass hy x b)) = p := by
  rw [mapStringClass_right']
  exact GrassmannH.rightAct_one p

section
variable {W : Type} {j : V → W} {B : AlgebraDiagram W DG.DGCat} {r : AlgebraDiagram.Map j A B}
  {X' Y' Z' : ModuleDiagram B loose} {P' : SegalKernel X' Y'} {Q' : SegalKernel Y' Z'}
  {f : ModuleDiagram.Map r X X'} {g : ModuleDiagram.Map r Y Y'} {h : ModuleDiagram.Map r Z Z'}

@[elab_without_expected_type]
def mapClassOver (t : MapOver f g P P') (p : StringClass P x a b) :
    StringClass P' (x.relabel j) ((f.app x).obj a) ((g.app x).obj b) :=
  without_expected_type mapGrassmannH (evalOver t x) p

lemma mapClassOver_pre {M : SegalKernel X Y} (u : M ⟶ P) (t : MapOver f g P P')
    (p : StringClass M x a b) :
    mapClassOver (pre u t) p = mapClassOver t (mapStringClass u p) := by
  rw [mapClassOver, evalOver_pre, mapGrassmannH_comp]
  rfl

lemma mapClassOver_post {N : SegalKernel X' Y'} (t : MapOver f g P P') (u : P' ⟶ N)
    (p : StringClass P x a b) :
    mapClassOver (SegalKernel.post t u) p = mapStringClass u (mapClassOver t p) := by
  rw [mapClassOver, evalOver_post, mapGrassmannH_comp, MoritaObj.grassmann_res]
  rfl

lemma mapClassOver_join (hy' : Y'.Segal) (t : MapOver f g P P') (s : MapOver g h Q Q')
    (p : StringClass P x a b) (q : StringClass Q x b c) :
    mapClassOver (join hy hy' t s) (pairStringClasses hy p q) =
      pairStringClasses hy' (mapClassOver t p) (mapClassOver s q) := by
  have e := congrArg (mapGrassmannH · (p ⋈ₕ q)) (evalOver_join hy hy' t s x)
  rw [mapGrassmannH_comp, mapGrassmannH_comp, mapGrassmannH_comp, MoritaObj.grassmann_map,
      MoritaObj.grassmann_res, MoritaObj.Restriction.grassmann_cmp] at e
  exact e

lemma grassmann_restrictionComparison (f : ModuleDiagram.Map r X X') (g : ModuleDiagram.Map r Y Y')
    (P' : SegalKernel X' Y')
    (p : StringClass P' (x.relabel j) ((f.app x).obj a) ((g.app x).obj b)) :
    mapGrassmannH (restrictionComparison f g P' x) (i := a) (j := b) p = p := by
  rw [restrictionComparison, mapGrassmannH_ho]
  exact arrow_id p

end

variable {X' Y' : ModuleDiagram A loose}

lemma mapClassOver_restrictNaturalMapOver (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')
    (N : SegalKernel X' Y')
    (p : StringClass ((restrict f g).obj N) x a b) :
    mapClassOver ((restrictNaturalMapOver f g).cell N) p = p := by
  rw [mapClassOver, evalOver_restrictNaturalMapOver]
  exact grassmann_restrictionComparison f g N p

lemma mapClassOver_fromRestrictedHom (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')
    {N : SegalKernel X' Y'}
    (u : P ⟶ (restrict f g).obj N) (p : StringClass P x a b) :
    mapClassOver (fromRestrictedHom f g u) p = mapStringClass u p := by
  rw [fromRestrictedHom, mapClassOver_pre, mapClassOver_restrictNaturalMapOver]

end SegalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory BicategoryData GrassmannH DerivedHom

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y X' Y' : ModuleDiagram A loose} {S T S' T' : SegalDiagram A loose}

attribute [local irreducible] mapGrassmannH GrassmannH.barPair

namespace ClassPairings

variable (x : VertexString V)

abbrev fiberPairings (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :=
  MoritaObj.fiberPairings.pull (evalLax A loose x)

abbrev restrictionMarks (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :=
  restrictedMarks MoritaObj.restrictionMarks A loose x

lemma map_mark (f : DiagramHom S S') (a : (S.1.obj x).Obj) :
    (restrictionMarks A loose x).MapsLabel f a ((f.app x).obj a) :=
  rfl

lemma restrictEquiv_apply (f : DiagramHom S S') (g : DiagramHom T T') {a : (S.1.obj x).Obj}
    {b : (T.1.obj x).Obj}
    (P : SegalKernel S'.1 T'.1)
    (p : StringClass ((restrict f g).obj P) x a b) :
    (restrictionMarks A loose x).restrictEquiv (map_mark x f a) (map_mark x g b) P p = p := by
  unfold restrictionMarks
  rewrite [restrictedMarks_take, MoritaObj.restrictionMarks_take]
  exact grassmann_restrictionComparison f g P (a := a) (b := b) p

lemma unit (S : SegalDiagram A loose) (a : (S.1.obj x).Obj) :
    (fiberPairings A loose x).one (i := S) a = unitClass S.2 x a :=
  grassmann_unitComparison S.2 (ident (S.1.obj x) a)

lemma graphMark (f : DiagramHom S S') (a : (S.1.obj x).Obj) :
    (restrictionMarks A loose x).graphMark (map_mark x f a) = unitClass S'.2 x
      ((f.app x).obj a) := by
  have h := (restrictionMarks A loose x).restrictEquiv_graphMark (map_mark x f a)
  erw [restrictEquiv_apply x f ((restrictions A loose).id S') (identity S'.2)] at h
  exact h.trans (unit x S' _)

lemma cographMark (f : DiagramHom S S') (a : (S.1.obj x).Obj) :
    (restrictionMarks A loose x).cographMark (map_mark x f a) = unitClass S'.2 x
      ((f.app x).obj a) := by
  have h := (restrictionMarks A loose x).restrictEquiv_cographMark (map_mark x f a)
  erw [restrictEquiv_apply x ((restrictions A loose).id S') f (identity S'.2)] at h
  exact h.trans (unit x S' _)

lemma asMapStringClass {P Q : (bicategory A loose).hom S T} (f : P ⟶ Q)
    {a : (S.1.obj x).Obj} {b : (T.1.obj x).Obj}
    (p : StringClass P x a b) :
    (MoritaObj.fiberPairings.pull (evalLax A loose x)).map f (a := a) (b := b) p =
      mapStringClass f p := rfl

lemma asPairStringClasses {P : (bicategory A loose).hom S T} {Q : (bicategory A loose).hom T S'}
    {a : (S.1.obj x).Obj} {b : (T.1.obj x).Obj} {c : (S'.1.obj x).Obj}
    (p : StringClass P x a b) (q : StringClass Q x b c) :
    (MoritaObj.fiberPairings.pull (evalLax A loose x)).pair (x := P) (y := Q)
      (a := a) (b := b) (c := c) p q =
      without_expected_type pairStringClasses T.2 p q := rfl

end ClassPairings

@[elab_without_expected_type]
abbrev graphClass (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') (x : VertexString V)
    (a : (X.obj x).Obj) :
    StringClass (segalGraph hx' f) x a ((f.app x).obj a) :=
  ident (X'.obj x) ((f.app x).obj a)

@[elab_without_expected_type]
abbrev cographClass (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') (x : VertexString V)
    (a : (X.obj x).Obj) :
    StringClass (segalCograph hx' f) x ((f.app x).obj a) a :=
  ident (X'.obj x) ((f.app x).obj a)

open ClassPairings

variable (hx : X.Segal) (hy : Y.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
  (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')
  {x : VertexString V} {a : (X.obj x).Obj} {b : (Y.obj x).Obj}
  {P : SegalKernel X Y} {N : SegalKernel X' Y'}

lemma mapStringClass_extension (p : StringClass P x a b) :
    mapStringClass ((extension hx hy hx' hy' f g).unit.app P) p =
      pairStringClasses hy (pairStringClasses hx (cographClass hx' f x a) p)
        (graphClass hy' g x b) := by
  have d := (restrictionMarks A loose x).restrictEquiv_extension
    (map_mark x (toDiagramHom hx hx' f) a)
    (map_mark x (toDiagramHom hy hy' g) b)
    (x := P) p
  rewrite [restrictEquiv_apply, cographMark, graphMark, asMapStringClass, asPairStringClasses, asPairStringClasses] at d
  exact d

lemma mapClassOver_extensionUnit (p : StringClass P x a b) :
    mapClassOver ((extensionUnit hx hy hx' hy' f g).cell P) p =
      pairStringClasses hy (pairStringClasses hx (cographClass hx' f x a) p)
        (graphClass hy' g x b) :=
  (mapClassOver_fromRestrictedHom f g ((extension hx hy hx' hy' f g).unit.app P) p).trans
    (mapStringClass_extension hx hy hx' hy' f g p)

lemma mapStringClass_extendUnitIso (g : ModuleDiagram.Hom X Y') (a : (X.obj x).Obj) :
    mapStringClass (extendUnitIso hx hx' hy' f g).hom
      (pairStringClasses hx (pairStringClasses hx (cographClass hx' f x a) (unitClass hx x a))
          (graphClass hy' g x a)) =
      pairStringClasses hx (cographClass hx' f x a) (graphClass hy' g x a) := by
  change mapStringClass (horizComp hx (rightIso hx _).hom (𝟙 _)) _ = _
  rw [mapStringClass_horizComp, mapStringClass_right, mapStringClass_id]

lemma mapClassOver_graphCompositeCell (g : ModuleDiagram.Hom X Y') (a : (X.obj x).Obj) :
    mapClassOver (graphCompositeCell hx hx' hy' f g) (unitClass hx x a) =
      pairStringClasses hx (cographClass hx' f x a) (graphClass hy' g x a) := by
  rewrite [graphCompositeCell, mapClassOver_post, mapClassOver_extensionUnit]
  exact mapStringClass_extendUnitIso hx hx' hy' f g a

end

end OAI.CategoryTheory.DG.SegalKernel

/-! Bare entrance formulas. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory GrassmannH MonoidalCategory

namespace Kernel

variable {A B : DG.DGCat} {P Q : Kernel A B} {a : A.Obj} {b : B.Obj}

lemma grassmann_mapModuleH (f : DerivedHom P Q) (p : P.bimodule.grassmannH a b) :
    DerivedHom.mapGrassmannH ((toBimodules_homotopical A B).map f) p =
      without_expected_type DerivedHom.mapModuleH (A := A ⊗ DGCat.opp.obj B) (a := (a, b)) f p := by
  have e : Homotopical (C := Kernel A B) (DGModule.ev (a, b)) := fun _ _ _ h => h _
  have h :
      (BigradedDG.Morita.Bimodule.component_derives a b).map ((toBimodules_homotopical A B).map f) =
        e.map f :=
    ((toBimodules_homotopical A B).hoAction.trans (BigradedDG.Morita.Bimodule.component_derives a b).hoAction).same e.hoAction
      (fun g => by
        simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho]
        rfl) f
  rw [DerivedHom.mapGrassmannH, DerivedHom.fiberH, h]
  rfl

end Kernel

namespace SegalKernel

variable {V : Type} {A : AlgebraDiagram V DG.DGCat}
  {X Y Z T : ModuleDiagram A} (hx : X.Segal) (hy : Y.Segal) (hz : Z.Segal)
  {P P' : SegalKernel X Y} {Q Q' : SegalKernel Y Z} {R : SegalKernel Z T}
  {v : V} {a : (X.atVertex v).Obj} {b : (Y.atVertex v).Obj}
  {c : (Z.atVertex v).Obj} {d : (T.atVertex v).Obj}

attribute [local irreducible] DerivedHom.mapGrassmannH DerivedHom.mapModuleH GrassmannH.barPair

@[elab_without_expected_type]
def pairVertexClasses (p : VertexClass P v a b) (q : VertexClass Q v b c) :
    VertexClass (compose hy P Q) v a c :=
  pairStringClasses (P := P) (Q := Q) (x := .one v) (a := a) (b := b) (c := c) hy p q

@[elab_without_expected_type]
abbrev image (p : VertexClass P v a b) : (bimoduleAt P (.one v)).grassmannH a b := p

lemma grassmann_compComparison (p : VertexClass P v a b) (q : VertexClass Q v b c) :
    DerivedHom.mapGrassmannH (compComparison hy P Q (.one v)) (image p ⋈ₕ image q) =
      image (pairVertexClasses hy p q) := rfl

lemma grassmann_mapBimodule (f : P ⟶ P') (p : VertexClass P v a b) :
    DerivedHom.mapGrassmannH (mapBimodule f (.one v)) (image p) = image (mapVertexClass f p) :=
  Kernel.grassmann_mapModuleH (derivedComponent f.hom (.one v)) (image p)

@[elab_without_expected_type]
abbrev unitAtVertex (hx : X.Segal) (v : V) (a : (X.atVertex v).Obj) :
    VertexClass (identity hx) v a a :=
  unitClass hx (.one v) a

@[elab_without_expected_type]
abbrev asStringClass (p : VertexClass P v a b) : StringClass P (.one v) a b := p

lemma mapVertexClass_eq (f : P ⟶ P') (p : VertexClass P v a b) :
    mapVertexClass f p = mapStringClass f (asStringClass p) :=
  (grassmann_mapBimodule f p).symm

lemma stringClass_pairVertexClasses (p : VertexClass P v a b) (q : VertexClass Q v b c) :
    asStringClass (pairVertexClasses hy p q) = pairStringClasses hy (asStringClass p)
      (asStringClass q) := rfl

lemma mapVertexClass_horizComp (f : P ⟶ P') (g : Q ⟶ Q')
    (p : VertexClass P v a b) (q : VertexClass Q v b c) :
    mapVertexClass (horizComp hy f g) (pairVertexClasses hy p q) =
      pairVertexClasses hy (mapVertexClass f p) (mapVertexClass g q) := by
  rewrite [mapVertexClass_eq, mapVertexClass_eq, mapVertexClass_eq, stringClass_pairVertexClasses, mapStringClass_horizComp]
  rfl

lemma plain_pairVertexClasses {m n} {p : VertexClass P v a b} {q : VertexClass Q v b c}
    (hp : IsPure m p) (hq : IsPure n q) :
    IsPure (m+n) (pairVertexClasses hy p q) := by
  change IsPure (m+n) (DerivedHom.mapGrassmannH (compComparison hy P Q (.one v))
      (image p ⋈ₕ image q))
  unfold DerivedHom.mapGrassmannH
  exact IsPure.map ((show IsPure m (image p) from hp).barPair
    (show IsPure n (image q) from hq)) (DerivedHom.fiberH (compComparison hy P Q (.one v)))

section

variable {W : Type} {j : V → W} {B : AlgebraDiagram W DG.DGCat} {r : AlgebraDiagram.Map j A B}
  {X' Y' Z' : ModuleDiagram B} {N : SegalKernel X' Y'} {M : SegalKernel Y' Z'}
  {f : ModuleDiagram.Map r X X'} {g : ModuleDiagram.Map r Y Y'} {h : ModuleDiagram.Map r Z Z'}

lemma grassmann_evalOver (t : MapOver f g P N) (p : VertexClass P v a b) :
    @Eq (VertexClass N (j v) ((f.atVertex v).obj a) ((g.atVertex v).obj b))
      (without_expected_type DerivedHom.mapGrassmannH (evalOver t (.one v)) (image p))
        (MapOver.mapVertexClass t p) := by
  rewrite [evalOver, DerivedHom.mapGrassmannH_comp]
  have h := Kernel.grassmann_mapModuleH (t.app (.one v)) (image p)
  erw [h]
  exact grassmann_restrictionComparison f g N (x := .one v) (a := a) (b := b)
    (asStringClass (MapOver.mapVertexClass t p))

lemma mapOver_mapVertexClass_eq (t : MapOver f g P N) (p : VertexClass P v a b) :
    MapOver.mapVertexClass t p = mapClassOver t (asStringClass p) :=
  (grassmann_evalOver t p).symm

lemma mapVertexClass_join (hy' : Y'.Segal) (t : MapOver f g P N) (s : MapOver g h Q M)
    (p : VertexClass P v a b) (q : VertexClass Q v b c) :
    MapOver.mapVertexClass (join hy hy' t s) (pairVertexClasses hy p q) =
      pairVertexClasses hy' (MapOver.mapVertexClass t p) (MapOver.mapVertexClass s q) := by
  rewrite [mapOver_mapVertexClass_eq, mapOver_mapVertexClass_eq, mapOver_mapVertexClass_eq, stringClass_pairVertexClasses, mapClassOver_join]
  rfl

end

lemma mapVertexClass_id (p : VertexClass P v a b) : mapVertexClass (𝟙 P) p = p := by
  rewrite [mapVertexClass_eq, mapStringClass_id]
  rfl

lemma mapVertexClass_comp {P'' : SegalKernel X Y} (f : P ⟶ P') (g : P' ⟶ P'')
    (p : VertexClass P v a b) :
    mapVertexClass (f ≫ g) p = mapVertexClass g (mapVertexClass f p) := by
  rewrite [mapVertexClass_eq, mapVertexClass_eq, mapVertexClass_eq, mapStringClass_comp]
  rfl

section

variable {X' Y' : ModuleDiagram A} (hx' : X'.Segal) (hy' : Y'.Segal)
  (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')
  {N : SegalKernel X' Y'}

/-- Identity class marking a graph. -/
@[elab_without_expected_type]
abbrev graphAtVertex (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') (v : V)
    (a : (X.atVertex v).Obj) :
    VertexClass (segalGraph hx' f) v a ((f.atVertex v).obj a) :=
  graphClass hx' f (.one v) a

@[elab_without_expected_type]
abbrev cographAtVertex (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') (v : V)
    (a : (X.atVertex v).Obj) :
    VertexClass (segalCograph hx' f) v ((f.atVertex v).obj a) a :=
  cographClass hx' f (.one v) a

lemma mapVertexClass_graphCompositeCell (g : ModuleDiagram.Hom X Y') (v : V)
    (a : (X.atVertex v).Obj) :
    MapOver.mapVertexClass (graphCompositeCell hx hx' hy' f g) (unitAtVertex hx v a) =
      pairVertexClasses hx (cographAtVertex hx' f v a) (graphAtVertex hy' g v a) := by
  rewrite [mapOver_mapVertexClass_eq]
  exact mapClassOver_graphCompositeCell hx hx' hy' f g a

end

variable {Z : ModuleDiagram A} (hz : Z.Segal) (f : ModuleDiagram.Hom X Z)
  (g : ModuleDiagram.Hom Y Z)

def restrictDiagIso (x : VertexString V) :
    bimoduleAt ((restrict f g).obj (identity hz)) x ≅
      (BigradedDG.Morita.IndexedCategory.ofCategory (Z.obj x)).diagonal.res (componentFunctor f x)
        (componentFunctor g x) :=
  Kernel.Restriction.restrictIso (f.app x) (g.app x) (Kernel.diagonal (Z.obj x)) ≪≫
    (BigradedDG.Morita.Bimodule.pull (componentFunctor f x) (componentFunctor g x)).mapIso
      (Kernel.diagonalIso (Z.obj x)).symm

def graphFiberIso (x : VertexString V) :
    bimoduleAt (segalGraph hz f) x ≅ (BigradedDG.Morita.toQuasiFunctor
        (componentFunctor f x)).bimodule :=
  restrictDiagIso hz f Z.refl x

def cographFiberIso (x : VertexString V) :
    bimoduleAt (segalCograph hz f) x ≅ (BigradedDG.Morita.IndexedCategory.ofCategory
        (Z.obj x)).diagonal.resR (componentFunctor f x) :=
  restrictDiagIso hz Z.refl f x

lemma grassmann_restrictDiagIso (x : VertexString V) {a : (X.obj x).Obj} {b : (Y.obj x).Obj}
    (p : GrassmannHomH (Z.obj x) ((g.app x).obj b) ((f.app x).obj a)) :
    DerivedHom.mapGrassmannH (ho (restrictDiagIso hz f g x).hom) (i := a) (j := b) p = p := by
  rw [DerivedHom.mapGrassmannH_ho]
  exact arrow_id p

lemma graphFiberIso_apply (x : VertexString V) {a : (X.obj x).Obj} {b : (Z.obj x).Obj}
    (p : GrassmannHomH (Z.obj x) b ((f.app x).obj a)) :
    DerivedHom.mapGrassmannH (ho (graphFiberIso hz f x).hom) (i := a) (j := b) p = p :=
  grassmann_restrictDiagIso hz f Z.refl x (a := a) (b := b) p

lemma cographFiberIso_apply (x : VertexString V) {b : (Z.obj x).Obj} {a : (X.obj x).Obj}
    (p : GrassmannHomH (Z.obj x) ((f.app x).obj a) b) :
    DerivedHom.mapGrassmannH (ho (cographFiberIso hz f x).hom) (i := b) (j := a) p = p :=
  grassmann_restrictDiagIso hz Z.refl f x (a := b) (b := a) p

lemma graphFiberIso_mark (a : (X.atVertex v).Obj) :
    DerivedHom.mapGrassmannH (ho (graphFiberIso hz f (.one v)).hom)
      (image (graphAtVertex hz f v a)) =
      (BigradedDG.Morita.toQuasiFunctor (componentFunctor f (.one v))).grassmannMark a :=
  graphFiberIso_apply hz f (.one v) (a := a) (ident (Z.atVertex v) _)

lemma cographFiberIso_mark (a : (X.atVertex v).Obj) :
    DerivedHom.mapGrassmannH (ho (cographFiberIso hz f (.one v)).hom)
      (image (cographAtVertex hz f v a)) =
      ident (Z.atVertex v) ((f.atVertex v).obj a) :=
  cographFiberIso_apply hz f (.one v) (a := a) (ident (Z.atVertex v) _)

end SegalKernel

end

end OAI.CategoryTheory.DG

/-! Action on a pair is a pair of actions. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open GrassmannH

namespace KernelPairings

open BigradedDG

namespace FiberPairing

variable {A B C A' B' C' : Cochain}

@[elab_without_expected_type]
def pairH (s : FiberPairing A B C) (x : GrassmannH A) (y : GrassmannH B) : GrassmannH C :=
  GrassmannH.arrow s.arrow (pair x y)

lemma pairH_class (s : FiberPairing A B C) {x y x' y'} (hx : GrassmannH.Represents x x')
    (hy : GrassmannH.Represents y y') :
    GrassmannH.Represents (s.op x y) (s.pairH x' y') := by
  rw [← map_arrow]
  exact (hx.pair hy).map _

lemma pairH_box (s : FiberPairing A B C) (t : FiberPairing A' B' C') (x x' y y') :
    (s.box t).pairH (pair x x') (pair y y') = pair (s.pairH x y) (t.pairH x' y') := by
  refine ((s.box t).pairH_class ((represents_rep x).pair (represents_rep x'))
    ((represents_rep y).pair (represents_rep y'))).unique ?_
  rw [op_box]
  exact (s.pairH_class (represents_rep x) (represents_rep y)).pair
    (t.pairH_class (represents_rep x') (represents_rep y'))

lemma Intertwines.pairH {s : FiberPairing A B C} {t : FiberPairing A' B' C'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    (e : s.Intertwines t f g h) (x y) :
    GrassmannH.arrow h (s.pairH x y) = t.pairH (GrassmannH.arrow f x) (GrassmannH.arrow g y) := by
  apply ((s.pairH_class (represents_rep x) (represents_rep y)).map h).unique
  rw [e]
  exact t.pairH_class ((represents_rep x).map f) ((represents_rep y).map g)

end FiberPairing

lemma pairH_mul {A : DG.DGCat} {a b c : A.Obj}
    (x : GrassmannHomH A b a) (y : GrassmannHomH A c b) :
    (KernelPairings.mul A a b c).pairH x y = x ⋄ₕ y :=
  ((KernelPairings.mul A a b c).pairH_class (represents_rep x) (represents_rep y)).unique
    ((represents_rep x).mul (A := Morita.IndexedCategory.ofCategory A) (represents_rep y))

end KernelPairings

open KernelPairings

lemma Kernel.grassmann_augment {A B C : DG.DGCat} (P : Kernel A B) (Q : Kernel B C)
    {a b c} (p : P.bimodule.grassmannH a b) (q : Q.bimodule.grassmannH b c) :
    DerivedHom.mapGrassmannH (ho (Kernel.augment P Q)) (p ⋈ₕ q) =
      ((BalancedPairing.universal P Q).fiberPairing a b c).pairH p q := by
  rw [DerivedHom.mapGrassmannH_ho]
  have h : Represents (Grassmann.barPair (rep p) (rep q)) (p ⋈ₕ q) :=
    (represents_rep p).bi (represents_rep q) _
  apply (h.map ((BigradedDG.Morita.Bimodule.component a c).map (Kernel.augment P Q))).unique
  change Represents (Grassmann.mapFiber _ _ _ _) _
  rw [mapFiber_augment]
  exact ((BalancedPairing.universal P Q).fiberPairing a b c).pairH_class (represents_rep p)
    (represents_rep q)

namespace SegalKernel

variable {V : Type} {A : AlgebraDiagram V DG.DGCat}
  {X Y Z : ModuleDiagram A}
  {P : SegalKernel X Y} {Q : SegalKernel Y Z}
  {x : VertexString V} {i j k : (A.obj x).Obj}
  {a : (X.atVertex x.finalColor).Obj} {b : (Y.atVertex x.finalColor).Obj}
    {c : (Z.atVertex x.finalColor).Obj}
  {a' : (X.atVertex x.initial).Obj} {b' : (Y.atVertex x.initial).Obj}
    {c' : (Z.atVertex x.initial).Obj}
  (s : X.ActionInput x i a a') (t : Y.ActionInput x j b b') (u : Z.ActionInput x k c c')

namespace DerivedPairing

section

variable (P Q) (R : SegalKernel X Z)

abbrev Pairings := Composition.Pairings P.raw Q.raw (kernelAt R.raw)

variable {P Q R}
  (w : Pairings P Q R)

def Compatible : Prop :=
  Composition.Pairing (diagonalMonad A) P.raw Q.raw R.raw w

@[elab_without_expected_type]
def pairClass {v : V} {a : (X.atVertex v).Obj} {b : (Y.atVertex v).Obj} {c : (Z.atVertex v).Obj}
    (p : VertexClass P v a b) (q : VertexClass Q v b c) : VertexClass R v a c :=
  ((w (.one v)).fiberPairing a b c).pairH p q

variable (h : Compatible w)
include h

lemma pair_split :
    ((w x).fiberPairing s.entry t.entry u.entry).Intertwines
      ((KernelPairings.mul (A.obj x) i j k).box ((w (.one _)).fiberPairing a b c))
      (P.raw.splitAt (s.tensor t.op)) (Q.raw.splitAt (t.tensor u.op))
        (R.raw.splitAt (s.tensor u.op)) := by
  cases s using ModuleDiagram.ActionInput.casesChosen with | h l =>
  cases t using ModuleDiagram.ActionInput.casesChosen with | h m =>
  cases u using ModuleDiagram.ActionInput.casesChosen with | h n =>
  exact h.2 (.finish x) l m n

lemma pair_natural :
    ((w x).fiberPairing s.entry t.entry u.entry).Intertwines
      ((w (.one _)).fiberPairing a' b' c')
      (P.raw.actEdgeAt (s.tensor t.op)) (Q.raw.actEdgeAt (t.tensor u.op))
        (R.raw.actEdgeAt (s.tensor u.op)) := by
  cases s using ModuleDiagram.ActionInput.casesChosen with | h l =>
  cases t using ModuleDiagram.ActionInput.casesChosen with | h m =>
  cases u using ModuleDiagram.ActionInput.casesChosen with | h n =>
  exact h.1 (.toInitial x) l m n

lemma actOnClass_pairClass (d : GrassmannHomH (A.obj x) j i) (e : GrassmannHomH (A.obj x) k j)
    (p : VertexClass P _ a b) (q : VertexClass Q _ b c) :
    R.actOnClass s u (d ⋄ₕ e) (pairClass w p q) =
      pairClass w (P.actOnClass s t d p) (Q.actOnClass t u e q) := by
  obtain ⟨g, pg, sg⟩ := SegalRep.carries_actOnH P (s.tensor t.op) d p
  obtain ⟨m, pm, sm⟩ := SegalRep.carries_actOnH Q (t.tensor u.op) e q
  have pa := (pair_split s t u w h).pairH g m
  have st := (pair_natural s t u w h).pairH g m
  rw [pg, pm, FiberPairing.pairH_box, pairH_mul] at pa
  rw [sg, sm] at st
  exact SegalRep.actOnH_eq R ⟨_, pa, st⟩

end

attribute [local irreducible] DerivedHom.mapGrassmannH barPair

def resolve (P : SegalKernel X Y) : SegalKernel X Y :=
  ⟨.of (((diagonalMonad A).resolution true).R.obj P.raw), KernelMonad.segal_R P.property⟩

def resolutionIso (P : SegalKernel X Y) : resolve P ≅ P :=
  ObjectProperty.isoMk _ ((((diagonalMonad A).resolution true).augmentation_weakEq P.raw).isoHo)

variable (hy : Y.Segal)

def resolvedPairing (P : SegalKernel X Y) (Q : SegalKernel Y Z) :
    Pairings (resolve P) (resolve Q) (compose hy P Q) :=
  Composition.canonicalPairings (resolve P).raw (resolve Q).raw

lemma compatible (P : SegalKernel X Y) (Q : SegalKernel Y Z) :
    Compatible (resolvedPairing hy P Q) :=
  Composition.pairing (diagonalMonad A) (resolve P).raw (resolve Q).raw

lemma cmp (P : SegalKernel X Y) (Q : SegalKernel Y Z) (x : VertexString V) :
    MoritaObj.bicategory.map (mapBimodule (resolutionIso P).hom x)
      (mapBimodule (resolutionIso Q).hom x) ≫ compComparison hy P Q x =
      ho (Kernel.augment (kernelAt (resolve P).raw x) (kernelAt (resolve Q).raw x)) :=
  (((diagonalMonad A).resolution true).recover ((diagonalMonad A).derivedEval true x) P.raw
      Q.raw).trans
    ((diagonalMonad A).through_derivedEval (resolve P).raw (resolve Q).raw x)

variable {v : V} {a : (X.atVertex v).Obj} {b : (Y.atVertex v).Obj} {c : (Z.atVertex v).Obj}

lemma pairVertexClasses_pairClass (p : VertexClass (resolve P) v a b)
    (q : VertexClass (resolve Q) v b c) :
    pairVertexClasses hy (mapVertexClass (resolutionIso P).hom p)
      (mapVertexClass (resolutionIso Q).hom q) = pairClass (resolvedPairing hy P Q) p q := by
  have h := congrArg (DerivedHom.mapGrassmannH · (image p ⋈ₕ image q)) (cmp hy P Q (.one v))
  rw [DerivedHom.mapGrassmannH_comp, MoritaObj.grassmann_map, grassmann_mapBimodule,
      grassmann_mapBimodule, grassmann_compComparison, Kernel.grassmann_augment] at h
  exact h

lemma surjective_on_classes (p : VertexClass P v a b) :
    ∃ p', mapVertexClass (resolutionIso P).hom p' = p :=
  ⟨mapVertexClass (resolutionIso P).inv
      p, by rw [← mapVertexClass_comp, Iso.inv_hom_id, mapVertexClass_id]⟩

end DerivedPairing

open DerivedPairing

lemma actOnClass_pairVertexClasses (hy : Y.Segal)
    (s : X.ActionInput x i a a') (t : Y.ActionInput x j b b') (u : Z.ActionInput x k c c')
    (d : GrassmannHomH (A.obj x) j i) (e : GrassmannHomH (A.obj x) k j)
    (p : VertexClass P _ a b) (q : VertexClass Q _ b c) :
    (compose hy P Q).actOnClass s u (d ⋄ₕ e) (pairVertexClasses hy p q) =
      pairVertexClasses hy (P.actOnClass s t d p) (Q.actOnClass t u e q) := by
  obtain ⟨p, rfl⟩ := surjective_on_classes p
  obtain ⟨q, rfl⟩ := surjective_on_classes q
  rw [pairVertexClasses_pairClass, ← mapVertexClass_actOnClass, ← mapVertexClass_actOnClass,
      pairVertexClasses_pairClass]
  exact actOnClass_pairClass s t u _ (compatible hy P Q) d e p q

end SegalKernel

end

end OAI.CategoryTheory.DG
