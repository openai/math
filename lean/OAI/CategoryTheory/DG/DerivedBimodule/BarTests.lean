import OAI.CategoryTheory.DG.DerivedBimodule.AlgebraModule
import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.DerivedBimodule.Cofiber
import OAI.CategoryTheory.DG.DerivedBimodule.Restriction
import OAI.CategoryTheory.DG.DerivedBimodule.TestDiagram

/-!
Bar homology tests linear independence of module maps and detects bounds on the cofiber of extension
of scalars.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open DerivedHom MoritaObj.Coherence

section Append

variable {I J K L : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}

def appendCompIso (A : Morita.IndexedCategory I) (Q : Morita.Bimodule B C)
    (R : Morita.Bimodule C D) :
    appending (A := A) (Q ⊚ R) ≅ appending Q ⋙ appending R :=
  NatIso.ofComponents (fun P => (α P.obj Q R).symm)
    (fun f => α_left f Q R)

def appendDiagIso (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J) :
    appending B.diagonal ≅ 𝟭 (Ho (Morita.Bimodule A B)) :=
  NatIso.ofComponents (fun P => r P.obj) (fun f => r_nat f)

def appendNatIso (A : Morita.IndexedCategory I) {Q Q' : Morita.Bimodule B C}
    (e : Ho.of Q ≅ Ho.of Q') :
    appending (A := A) Q ≅ appending Q' :=
  NatIso.ofComponents (fun P => asIso (prepend P.obj e.hom))
    (fun f => (exchange f e.hom).symm)

def appendEquiv (A : Morita.IndexedCategory I) (Q : Morita.Bimodule B C) (R : Morita.Bimodule C B)
    (e : Ho.of (Q ⊚ R) ≅ Ho.of B.diagonal)
    (d : Ho.of (R ⊚ Q) ≅ Ho.of C.diagonal) :
    Ho (Morita.Bimodule A B) ≌ Ho (Morita.Bimodule A C) :=
  .mk (appending Q) (appending R)
    ((appendDiagIso ..).symm ≪≫ (appendNatIso A e).symm ≪≫ appendCompIso A Q R)
    ((appendCompIso A R Q).symm ≪≫ appendNatIso A d ≪≫ appendDiagIso ..)

def resRHo (A : Morita.IndexedCategory I) (f : Morita.DGFunctor C B) :
    Ho (Morita.Bimodule A B) ⥤ Ho (Morita.Bimodule A C) :=
  (Morita.Bimodule.pull_derives (.id _) f).lift

abbrev strictCograph (f : Morita.DGFunctor C B) := B.diagonal.resR f

def cographEval (f : Morita.DGFunctor C B) (P : Morita.Bimodule A B) :
    Morita.BalancedPairing P (strictCograph f) (P.resR f) :=
  pairing_res P.rightBalancedPairing (.id _) f

lemma cographEval_weakEq (f : Morita.DGFunctor C B) (P : Morita.Bimodule A B) :
    WeakEq (cographEval f P).arrow :=
  fun i k => P.rightAug_quasi i (f.obj k)

attribute [local irreducible] Morita.BalancedPairing.barMap

lemma cographEval_natural (f : Morita.DGFunctor C B) {P P' : Morita.Bimodule A B}
    (m : DerivedHom P P') :
    append m (strictCograph f) ≫ (cographEval f P').derived =
      (cographEval f P).derived ≫ restrictBimodule (.id _) f m := by
  refine Ho.naturality (appending (strictCograph f)) (resRHo A f)
    (fun X => (cographEval f X).derived) ?_ m
  intro P P' g
  change append (ho g) _ ≫ _ = _ ≫ restrictBimodule _ f (ho g)
  rw [append_ho, restrictBimodule_ho, Morita.BalancedPairing.derived,
      Morita.BalancedPairing.derived,
    ← ho_comp, ← ho_comp]
  refine congrArg ho ((Morita.BalancedPairing.square_iff ..).mp ?_).symm
  intro i j k x y
  exact g.underlying.right_natural _ _ _ x y

def cographIso (A : Morita.IndexedCategory I) (f : Morita.DGFunctor C B) :
    appending (strictCograph f) ≅ resRHo A f :=
  NatIso.ofComponents (fun P => (cographEval_weakEq f P.obj).isoHo)
    (fun m => cographEval_natural f m)

end Append

variable {I : Type} {B C : Morita.DGAlgebra}

def isoDiagOfCompEqUnit (p : Morita.PointedBimodule B C () ())
    (q : Morita.PointedBimodule C B () ())
    (e : p.toPointedAlgebraHom ⋈ₘ q.toPointedAlgebraHom = MarkedClass.unit B) :
    Ho.of (p.bimodule ⊚ q.bimodule) ≅ Ho.of B.diagonal :=
  ((MarkedClass.eq_iff (P := p.comp q) (Q := B.identity.pointedBimodule)).mp e).some.map.derivedIso

lemma resRHo_equivalence (A : Morita.IndexedCategory I) {f : C ⟶ B} (w : WeakEq f) :
    (resRHo A f).IsEquivalence := by
  have := w.isIso
  have e := adjoint_graph_of_iso (ho f)
  have d := graph_adjoint_of_iso (ho f)
  rw [adjointClass_ho, graphClass_ho] at e d
  let E := appendEquiv A (strictCograph f) (Morita.toQuasiFunctor f).bimodule
    (isoDiagOfCompEqUnit (cographPt f) (Morita.toQuasiFunctor f).pointedBimodule e) (isoDiagOfCompEqUnit (Morita.toQuasiFunctor f).pointedBimodule (cographPt f) d)
  have : (appending (A := A) (strictCograph f)).IsEquivalence :=
    inferInstanceAs E.functor.IsEquivalence
  exact Functor.isEquivalence_of_iso (cographIso A f)

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open DerivedHom

universe v u v' u'
private lemma testMap_ext {T : Type u'} [Category.{v'} T] {U V : TestDiagram.{v, u} T}
    (p q : TestTransformation U V) (e : ∀ x, p.pull.obj x ≅ q.pull.obj x)
    (h : ∀ {x y} (f : x ⟶ y), p.pull.map f ≫ (e y).hom = (e x).hom ≫ q.pull.map f)
    (k : ∀ x, U.diagram.map (e x).hom ≫ q.atObj x = p.atObj x) :
    p.arrow = q.arrow :=
  (TestTransformation.arrow_eq ..).mpr ⟨NatIso.ofComponents e h, k⟩

private lemma square_id_of_eq {C : Type u} [Category.{v} C] {x y : C} (a b : x ⟶ y)
    (e : a = b) : a ≫ 𝟙 _ = 𝟙 _ ≫ b := by rw [comp_id,id_comp,e]

private lemma map_id_comp_of_eq {T : Type u'} [Category.{v'} T] {U : TestDiagram.{v, u} T}
    (x : U.indexCat) {y : T} {a b : U.diagram.obj x ⟶ y} (h : a = b) :
    U.diagram.map (𝟙 x) ≫ a = b := by rw [U.diagram.map_id,id_comp,h]

section Compose

variable {A B C D : Morita.DGAlgebra}
variable {R : Morita.Bimodule A B} {R' : Morita.Bimodule A C} {R'' : Morita.Bimodule A D}
variable {X : Morita.Bimodule B Morita.scalarAlgebra} {X' : Morita.Bimodule C Morita.scalarAlgebra}
  {X'' : Morita.Bimodule D Morita.scalarAlgebra}
variable {f : B ⟶ C} {g : C ⟶ D}

def join (p : BimoduleMapOver (.id _) f R R') (q : BimoduleMapOver f (.id _) X X') :
    R ⊚ X ⟶ R' ⊚ X' := (p.horiz q).cut.asHom

lemma join_comp (p : BimoduleMapOver (.id _) f R R') (q : BimoduleMapOver f (.id _) X X')
    (p' : BimoduleMapOver (.id _) g R' R'') (q' : BimoduleMapOver g (.id _) X' X'') :
    join p q ≫ join p' q' =
      join (f := f≫g) (p.vert p') (q.vert q') := by
  rw [join, join, join, BimoduleMapOver.vert_horiz]
  rfl

lemma join_id :
    join (f := 𝟙 B) (BimoduleMapOver.id R) (BimoduleMapOver.id X) = 𝟙 _ := by
  rw [join, BimoduleMapOver.id_horiz]
  rfl

end Compose

variable {A : Morita.DGAlgebra}
variable {X Y Z : AlgebraModule}

def barComponent (f : X ⟶ Y) (R : Morita.Bimodule A Y.base) :
    R.resR f.base ⊚ module X ⟶ R ⊚ module Y :=
  join (f := f.base) (BimoduleMapOver.res ..) (moduleMapOver f)

lemma barComponent_id (R : Morita.Bimodule A X.base) :
    barComponent (𝟙 X) R = 𝟙 (R ⊚ module X) :=
  join_id

lemma barComponent_comp (f : X ⟶ Y) (g : Y ⟶ Z) (R : Morita.Bimodule A Z.base) :
    barComponent f (R.resR g.base) ≫ barComponent g R = barComponent (f ≫ g) R :=
  join_comp (f := f.base) (g := g.base) (BimoduleMapOver.res ..) (moduleMapOver f)
    (BimoduleMapOver.res ..) (moduleMapOver g)

lemma barComponent_natural (f : X ⟶ Y) {R S : Morita.Bimodule A Y.base} (m : R ⟶ S) :
    Morita.Bimodule.barMap (Morita.BimoduleMap.res (.id _) f.base m).asHom (𝟙 _) ≫
      barComponent f S =
      barComponent f R ≫ Morita.Bimodule.barMap m (𝟙 _) := by
  refine (join_comp (f := 𝟙 X.base) (g := f.base)
    (BimoduleMapOver.pure (Morita.BimoduleMap.res (.id _) f.base m)) (BimoduleMapOver.id _)
    (BimoduleMapOver.res ..) (moduleMapOver f)).trans ?_
  exact (join_comp (f := f.base) (g := 𝟙 Y.base)
    (BimoduleMapOver.res ..) (moduleMapOver f) (BimoduleMapOver.pure m) (BimoduleMapOver.id _)).symm

lemma barComponent_ho_natural (f : X ⟶ Y) {R S : Morita.Bimodule A Y.base} (m : DerivedHom R S) :
    append (restrictBimodule (.id _) f.base m) (module X) ≫ ho (barComponent f S) =
      ho (barComponent f R) ≫ append m (module Y) := by
  refine Ho.naturality (resRHo A f.base ⋙ appending (module X)) (appending (module Y))
    (fun M => ho (barComponent f M)) ?_ m
  intro M N n
  change append (restrictBimodule (.id _) f.base (ho n)) (module X) ≫ _ =
    _ ≫ append (ho n) (module Y)
  rw [restrictBimodule_ho, append_ho, append_ho, ← ho_comp, ← ho_comp, barComponent_natural]

lemma barComponent_weakEq (f : X ⟶ Y) (w : WeakEq f) (R : Morita.Bimodule A Y.base) :
    WeakEq (barComponent f R) :=
  BimoduleMapOver.Quasi.horiz (p := BimoduleMapOver.res R (.id _) f.base) (q := moduleMapOver f)
    (Morita.BimoduleMap.quasiIso_id _) (fun i _ => w.2 i) Function.bijective_id (fun _ _ => w.1)

def barTest (A : Morita.DGAlgebra) (X : AlgebraModule) :
    TestDiagram (Ho (Morita.Bimodule A Morita.scalarAlgebra)) where
  indexCat := Ho (Morita.Bimodule A X.base)
  diagram := appending (module X)

def testMap (A : Morita.DGAlgebra) (f : X ⟶ Y) :
    TestTransformation (barTest A X) (barTest A Y) where
  pull := resRHo A f.base
  comparison := ⟨fun R => ho (barComponent f R.obj), fun _ _ m => barComponent_ho_natural f m⟩

lemma testMap_iso (A : Morita.DGAlgebra) (f : X ⟶ Y) (w : WeakEq f) :
    IsIso (testMap A f).arrow :=
  TestTransformation.Reversible.iso
    ⟨resRHo_equivalence A w.1, fun R => (barComponent_weakEq f w R.obj).isIso⟩
attribute [local irreducible] Morita.Bimodule.comp barComponent

lemma testMap_id (A : Morita.DGAlgebra) (X : AlgebraModule) :
    (testMap A (𝟙 X)).arrow = 𝟙 (barTest A X) := by
  refine testMap_ext (testMap A (𝟙 X)) (TestTransformation.ident _) (fun x => Iso.refl x) ?_ ?_
  · intro R S m
    exact square_id_of_eq _ _ (restrict_id m)
  · intro R
    change (barTest A X).diagram.map (𝟙 R) ≫ 𝟙 _ = ho (barComponent (𝟙 X) R.obj)
    apply map_id_comp_of_eq
    erw [barComponent_id, ho_id]
    rfl

lemma testMap_comp (A : Morita.DGAlgebra) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (testMap A (f ≫ g)).arrow = (testMap A f).arrow ≫ (testMap A g).arrow := by
  refine testMap_ext (testMap A (f ≫ g)) ((testMap A f).comp (testMap A g))
    (fun x => Iso.refl ((testMap A (f ≫ g)).pull.obj x)) ?_ ?_
  · intro R S m
    exact square_id_of_eq _ _ (restrict_comp (.id _) g.base (.id _) f.base m)
  · intro R
    change (barTest A X).diagram.map (𝟙 ((testMap A (f ≫ g)).pull.obj R)) ≫
      ho (barComponent f (R.obj.resR g.base)) ≫ ho (barComponent g R.obj) =
      ho (barComponent (f ≫ g) R.obj)
    apply map_id_comp_of_eq
    erw [← ho_comp, barComponent_comp]

def testFunctor (A : Morita.DGAlgebra) :
    AlgebraModule ⥤ TestDiagram (Ho (Morita.Bimodule A Morita.scalarAlgebra)) where
  obj := barTest A
  map f := (testMap A f).arrow
  map_id := testMap_id A
  map_comp := testMap_comp A

def derivedTestFunctor (A : Morita.DGAlgebra) :
    Ho AlgebraModule ⥤ TestDiagram (Ho (Morita.Bimodule A Morita.scalarAlgebra)) :=
  Ho.ext (testFunctor A) (fun _ _ f w => testMap_iso A f w)

def derivedTestMap (A : Morita.DGAlgebra) (d : DerivedHom X Y) : barTest A X ⟶ barTest A Y :=
  (derivedTestFunctor A).map d

lemma derivedTestMap_ho (A : Morita.DGAlgebra) (f : X ⟶ Y) :
    derivedTestMap A (ho f) = (testMap A f).arrow :=
  Ho.ext_map_ho _ _ _

lemma derivedTestMap_id (A : Morita.DGAlgebra) (X : AlgebraModule) :
    derivedTestMap A (𝟙 (Ho.of X)) = 𝟙 (barTest A X) :=
  (derivedTestFunctor A).map_id _

lemma derivedTestMap_comp (A : Morita.DGAlgebra) (d : DerivedHom X Y) (e : DerivedHom Y Z) :
    derivedTestMap A (d ≫ e) = derivedTestMap A d ≫ derivedTestMap A e :=
  (derivedTestFunctor A).map_comp _ _

instance (A : Morita.DGAlgebra) (d : DerivedHom X Y) [IsIso d] : IsIso (derivedTestMap A d) :=
  inferInstanceAs (IsIso ((derivedTestFunctor A).map d))

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open DerivedHom

section Abstract

universe v u v' u'
variable {T : Type u'} [Category.{v'} T]
variable {U V W : TestDiagram.{v, u} T}

def IsTestComponent (t : U ⟶ V) {R : U.indexCat} {S : V.indexCat}
    (z : U.diagram.obj R ⟶ V.diagram.obj S) : Prop :=
  ∃ (p : TestTransformation U V), p.arrow = t ∧ ∃ i : R ≅ p.pull.obj S,
    U.diagram.map i.hom ≫ p.atObj S = z

namespace IsTestComponent

variable {t : U ⟶ V} {R : U.indexCat} {S : V.indexCat}
variable {z : U.diagram.obj R ⟶ V.diagram.obj S}

lemma atObj (p : TestTransformation U V) (S) : IsTestComponent p.arrow (p.atObj S) :=
  ⟨p, rfl, Iso.refl _, by simp⟩

lemma ident (R : U.indexCat) : IsTestComponent (𝟙 U) (𝟙 (U.diagram.obj R)) :=
  atObj (TestTransformation.ident U) R

lemma exists_rep (t : U ⟶ V) (S : V.indexCat) :
    ∃ (R : U.indexCat) (z : U.diagram.obj R ⟶ V.diagram.obj S), IsTestComponent t z := by
  rw [← TestTransformation.out_arrow t]
  exact ⟨_, _, atObj ..⟩

lemma comp {t' : V ⟶ W} {O : W.indexCat} {z' : V.diagram.obj S ⟶ W.diagram.obj O}
    (h : IsTestComponent t z) (k : IsTestComponent t' z') :
    IsTestComponent (t ≫ t') (z ≫ z') := by
  obtain ⟨p, rfl, i, rfl⟩ := h
  obtain ⟨q, rfl, j, rfl⟩ := k
  refine ⟨p.comp q, rfl, i ≪≫ p.pull.mapIso j, ?_⟩
  change U.diagram.map (i.hom ≫ p.pull.map j.hom) ≫
    p.atObj (q.pull.obj O) ≫ q.atObj O = _
  rw [Functor.map_comp, assoc, p.natural_assoc, assoc]

lemma iso [IsIso t] (h : IsTestComponent t z) : IsIso z := by
  obtain ⟨p, rfl, i, rfl⟩ := h
  have := p.reversible.2 S
  infer_instance

lemma pre {R' : U.indexCat} (h : IsTestComponent t z) (a : R' ≅ R) :
    IsTestComponent t (U.diagram.map a.hom ≫ z) := by
  obtain ⟨p, rfl, i, rfl⟩ := h
  exact ⟨p, rfl, a ≪≫ i, by rw [Iso.trans_hom, Functor.map_comp, assoc]⟩

lemma compare {R' : U.indexCat} {S' : V.indexCat} {z' : U.diagram.obj R' ⟶ V.diagram.obj S'}
    (h : IsTestComponent t z) (k : IsTestComponent t z') (e : S ≅ S') :
    ∃ a : R ≅ R', U.diagram.map a.hom ≫ z' = z ≫ V.diagram.map e.hom := by
  obtain ⟨p, rfl, i, rfl⟩ := h
  obtain ⟨q, h, j, rfl⟩ := k
  obtain ⟨u, w⟩ := (TestTransformation.arrow_eq ..).mp h.symm
  refine ⟨i ≪≫ p.pull.mapIso e ≪≫ u.app S' ≪≫ j.symm, ?_⟩
  change U.diagram.map
    (i.hom ≫ p.pull.map e.hom ≫ u.hom.app S' ≫ j.inv) ≫ _ = _
  rw [← assoc, ← Functor.map_comp, assoc, assoc, assoc, j.inv_hom_id, comp_id]
  simp only [Functor.map_comp, assoc, w, p.natural]

end IsTestComponent
end Abstract

variable {A : Morita.DGAlgebra} {X Y Z : AlgebraModule}

abbrev testBar (X : AlgebraModule) (R : Morita.Bimodule A X.base) := R ⊚ module X

def IsBarComponent (d : DerivedHom X Y) {R : Morita.Bimodule A X.base}
    {S : Morita.Bimodule A Y.base}
    (z : DerivedHom (testBar X R) (testBar Y S)) : Prop :=
  IsTestComponent (derivedTestMap A d) (R := Ho.of R) (S := Ho.of S) z

namespace IsBarComponent

attribute [local irreducible] Morita.Bimodule.comp

variable {d : DerivedHom X Y} {e : DerivedHom Y Z}
variable {R R' : Morita.Bimodule A X.base} {S S' : Morita.Bimodule A Y.base}
  {O : Morita.Bimodule A Z.base}
variable {z : DerivedHom (testBar X R) (testBar Y S)} {z' : DerivedHom (testBar X R')
    (testBar Y S')}

lemma strict (f : X ⟶ Y) (S : Morita.Bimodule A Y.base) :
    IsBarComponent (ho f) (ho (barComponent f S)) := by
  rw [IsBarComponent, derivedTestMap_ho]
  exact IsTestComponent.atObj (testMap A f) (Ho.of S)

lemma ident (X : AlgebraModule) (R : Morita.Bimodule A X.base) :
    IsBarComponent (𝟙 (Ho.of X)) (𝟙 (Ho.of (testBar X R))) := by
  rw [IsBarComponent, derivedTestMap_id]
  exact IsTestComponent.ident (U := barTest A X) (Ho.of R)

lemma exists_rep (d : DerivedHom X Y) (S : Morita.Bimodule A Y.base) :
    ∃ (R : Morita.Bimodule A X.base) (z : DerivedHom (testBar X R) (testBar Y S)),
      IsBarComponent d z := by
  obtain ⟨R, z, h⟩ := IsTestComponent.exists_rep (derivedTestMap A d) (Ho.of S)
  exact ⟨R.obj, z, h⟩

lemma comp {w : DerivedHom (testBar Y S) (testBar Z O)}
    (h : IsBarComponent d z) (k : IsBarComponent e w) :
    IsBarComponent (d ≫ e) (z ≫ w) := by
  rw [IsBarComponent, derivedTestMap_comp]
  exact IsTestComponent.comp h k

lemma iso [IsIso d] (h : IsBarComponent d z) : IsIso z := IsTestComponent.iso h

lemma pre (h : IsBarComponent d z) (a : Ho.of R' ≅ Ho.of R) :
    IsBarComponent d (append a.hom (module X) ≫ z) :=
  IsTestComponent.pre h a

lemma compare (h : IsBarComponent d z) (k : IsBarComponent d z') (e : Ho.of S ≅ Ho.of S') :
    ∃ a : Ho.of R ≅ Ho.of R',
      append a.hom (module X) ≫ z' = z ≫ append e.hom (module Y) :=
  IsTestComponent.compare h k e

lemma «over» {z' : DerivedHom (testBar X R') (testBar Y S)}
    (h : IsBarComponent d z) (k : IsBarComponent d z') :
    ∃ a : Ho.of R ≅ Ho.of R', append a.hom (module X) ≫ z' = z := by
  simpa only [Iso.refl_hom, append_id, comp_id] using h.compare k (Iso.refl _)

end IsBarComponent

variable {B C : Morita.DGAlgebra}

private lemma eq_of_zero_mark {s : Morita.PointedBimodule A C () ()} (h : s.point = 0) :
    (⟨s.bimodule, 0, Morita.Homogeneous.zero⟩ : Morita.PointedBimodule A C () ()) = s := by
  rcases s with ⟨m, t, g⟩
  change t = 0 at h
  subst t
  rfl

lemma zeroMarkedClass_left (M : Morita.Bimodule A B) (p : Morita.PointedBimodule B C () ()) :
    (M ⊚ p.bimodule).zeroMark = M.zeroMark ⋈ₘ p.toPointedAlgebraHom := by
  let q : Morita.PointedBimodule A B () () := ⟨M, 0, Morita.Homogeneous.zero⟩
  change _ = q.toPointedAlgebraHom ⋈ₘ p.toPointedAlgebraHom
  rw [← MarkedClass.comp_eq]
  have h : (q.comp p).point = 0 := by
    change (0 : M.cohomology () ()) ⋈ p.point = 0
    rw [map_zero, LinearMap.zero_apply]
  unfold Morita.Bimodule.zeroMark
  congr 1
  exact eq_of_zero_mark h

lemma zeroMarkedClass_right (p : Morita.PointedBimodule A B () ()) (M : Morita.Bimodule B C) :
    (p.bimodule ⊚ M).zeroMark = p.toPointedAlgebraHom ⋈ₘ M.zeroMark := by
  let q : Morita.PointedBimodule B C () () := ⟨M, 0, Morita.Homogeneous.zero⟩
  change _ = p.toPointedAlgebraHom ⋈ₘ q.toPointedAlgebraHom
  rw [← MarkedClass.comp_eq]
  have h : (p.comp q).point = 0 := by
    change p.point ⋈ (0 : M.cohomology () ()) = 0
    rw [map_zero]
  unfold Morita.Bimodule.zeroMark
  congr 1
  exact eq_of_zero_mark h

lemma zeroMarkedClass_comp (M : Morita.Bimodule A B) (N : Morita.Bimodule B C) :
    (M ⊚ N).zeroMark = M.zeroMark ⋈ₘ N.zeroMark :=
  zeroMarkedClass_left M ⟨N, 0, Morita.Homogeneous.zero⟩

lemma zeroMarkedClass_iso {M N : Morita.Bimodule A B} :
    M.zeroMark = N.zeroMark ↔ Nonempty (Ho.of M ≅ Ho.of N) := by
  constructor
  · exact fun e => ⟨(MarkedClass.zero_iff.mp e).some.derivedIso⟩
  · rintro ⟨e⟩
    apply MarkedClass.eq_of
    exact Morita.PointedZigzag.realize e.hom (map_zero _) (fun _ => inferInstance)

def derivedAlgebra : HoAction (fun X : AlgebraModule => X.base) :=
  AlgebraModule.homotopical_algebra.hoAction

lemma algebra_ho (f : X ⟶ Y) : derivedAlgebra (ho f) = ho f.base :=
  AlgebraModule.homotopical_algebra.map_ho f

lemma IsBarComponent.markedClass {d : DerivedHom X Y} {R : Morita.Bimodule A X.base}
    {S : Morita.Bimodule A Y.base}
    {z : DerivedHom (testBar X R) (testBar Y S)} (h : IsBarComponent d z) :
    R.zeroMark = S.zeroMark ⋈ₘ adjointClass (derivedAlgebra d) := by
  induction d using DerivedHom.induct with
  | arr f =>
    obtain ⟨a, _⟩ := h.over (IsBarComponent.strict f S)
    rw [zeroMarkedClass_iso.mpr ⟨a⟩, algebra_ho]
    exact markedClass_resR ⟨S, 0, Morita.Homogeneous.zero⟩ f.base
  | @rev X Y f w =>
    have r := (IsBarComponent.strict f R).comp h
    rw [← w.isoHo_hom, w.isoHo.hom_inv_id] at r
    obtain ⟨a, _⟩ := (IsBarComponent.ident _ S).over r
    have q :
        (R.resR f.base).zeroMark = R.zeroMark ⋈ₘ adjointClass (derivedAlgebra w.isoHo.hom) := by
      rw [w.isoHo_hom, algebra_ho]
      exact markedClass_resR ⟨R, 0, Morita.Homogeneous.zero⟩ f.base
    rw [zeroMarkedClass_iso.mpr ⟨a⟩, q, MarkedClass.assoc,
      ← adjointClass_comp, ← HoAction.comp, Iso.inv_hom_id, HoAction.id, adjointClass_id, MarkedClass.compose_unit]
  | comp f g ih jh =>
    obtain ⟨M, w, k⟩ := IsBarComponent.exists_rep g S
    obtain ⟨N, v, p⟩ := IsBarComponent.exists_rep f M
    obtain ⟨a, _⟩ := h.over (p.comp k)
    rw [zeroMarkedClass_iso.mpr ⟨a⟩, ih p, jh k, MarkedClass.assoc, HoAction.comp,
        adjointClass_comp]

lemma IsBarComponent.withTester (d : DerivedHom X Y) (R : Morita.Bimodule A X.base)
    (S : Morita.Bimodule A Y.base)
    (q : R.zeroMark = S.zeroMark ⋈ₘ adjointClass (derivedAlgebra d)) :
    ∃ z : DerivedHom (testBar X R) (testBar Y S), IsBarComponent d z := by
  obtain ⟨R', z, h⟩ := exists_rep d S
  obtain ⟨a⟩ := zeroMarkedClass_iso.mp (q.trans h.markedClass.symm)
  exact ⟨_, h.pre a⟩

def moduleClass (X : AlgebraModule) := (module X).zeroMark

lemma moduleClass_iso (d : DerivedHom X Y) [IsIso d] :
    adjointClass (derivedAlgebra d) ⋈ₘ moduleClass X = moduleClass Y := by
  obtain ⟨R, z, h⟩ := IsBarComponent.exists_rep d Y.base.diagonal
  have := h.iso
  have q : (R ⊚ module X).zeroMark = moduleClass Y :=
    zeroMarkedClass_iso.mpr ⟨asIso z ≪≫ MoritaObj.Coherence.l (module Y)⟩
  rw [zeroMarkedClass_comp, h.markedClass, MarkedClass.assoc] at q

  let p := (adjointClass (derivedAlgebra d)).rep
  have e : adjointClass (derivedAlgebra d) ⋈ₘ moduleClass X = (p.bimodule ⊚ module X).zeroMark := by
    rw [zeroMarkedClass_right]
    dsimp only [p]
    rw [MarkedClass.rep_eq]
    rfl
  change _ ⋈ₘ adjointClass (derivedAlgebra d) ⋈ₘ moduleClass X = moduleClass Y at q
  rw [e, ← zeroMarkedClass_comp] at q
  rw [e, ← q]
  exact zeroMarkedClass_iso.mpr ⟨(MoritaObj.Coherence.l _).symm⟩

lemma moduleClass_iso' (d : DerivedHom X Y) [IsIso d] :
    moduleClass X = graphClass (derivedAlgebra d) ⋈ₘ moduleClass Y := by
  rw [← moduleClass_iso d, ← MarkedClass.assoc, graph_adjoint_of_iso, MarkedClass.unit_compose]

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open DerivedHom

variable {ι : Type*} [Fintype ι]

section Linear

variable {X X' : ι → Cochain} {Y Y' Z : Cochain}

def GradedIndependent (f : ∀ i, Morita.CohomologyMap (X i) Y) (g : Degree) : Prop :=
  ∀ x : ∀ i, Morita.Cohomology (X i), (∀ i, Morita.Homogeneous g (x i)) →
    ∑ i, f i (x i) = 0 → ∀ i, x i = 0

def SpansGrade (f : ∀ i, Morita.CohomologyMap (X i) Y) (g : Degree) : Prop :=
  ∀ y : Morita.Cohomology Y, Morita.Homogeneous g y →
    ∃ x : ∀ i, Morita.Cohomology (X i), (∀ i, Morita.Homogeneous g (x i)) ∧ ∑ i, f i (x i) = y

lemma gradedIndependent_pre {f : ∀ i, Morita.CohomologyMap (X i) Y}
    {f' : ∀ i, Morita.CohomologyMap (X' i) Y'}
    (u : ∀ i, Morita.CohomologyMap (X i) (X' i)) (v : Morita.CohomologyMap Y Y') {g}
    (comm : ∀ i x, f' i (u i x) = v (f i x))
    (inj : ∀ i, Function.Injective (u i)) (j : GradedIndependent f' g) :
    GradedIndependent f g := by
  intro x h e
  have h' := j (fun i => u i (x i)) (fun i => (u i).map_degree (h i)) (by
    simp only [comm, ← map_sum, e, map_zero])
  intro i
  exact inj i ((h' i).trans (map_zero _).symm)

lemma inj_of_gradedIndependent {f : ∀ i, Morita.CohomologyMap (X i) Y}
    (u : Morita.CohomologyMap Y Z) {g}
    (s : SpansGrade f g) (j : GradedIndependent (fun i => u.comp (f i)) g)
    (y : Morita.Cohomology Y) (hy : Morita.Homogeneous g y) (k : u y = 0) : y = 0 := by
  obtain ⟨x, h, rfl⟩ := s y hy
  have h' := j x h (by simp only [Morita.CohomologyMap.comp_apply, ← map_sum, k])
  simp [h']

end Linear

variable {X X' : ι → AlgebraModule} {Y Y' Z : AlgebraModule}
variable {f : ∀ i, DerivedHom (X i) Y} {f' : ∀ i, DerivedHom (X' i) Y'}
variable {S : Morita.RightModule Y.base} {S' : Morita.RightModule Y'.base}
variable {g : Degree}

section Compare

variable {X₁ X₂ : AlgebraModule} {l : DerivedHom X₁ Y} {l' : DerivedHom X₂ Y'}
variable {R : Morita.RightModule X₁.base} {R' : Morita.RightModule X₂.base}
variable {a : DerivedHom X₁ X₂} {b : DerivedHom Y Y'}
variable {p : DerivedHom (testBar X₁ R) (testBar Y S)}
variable {p' : DerivedHom (testBar X₂ R') (testBar Y' S')}
variable {v : DerivedHom (testBar Y S) (testBar Y' S')}

lemma IsBarComponent.square (e : l ≫ b = a ≫ l')
    (hp : IsBarComponent l p) (hp' : IsBarComponent l' p') (hv : IsBarComponent b v) :
    ∃ u : DerivedHom (testBar X₁ R) (testBar X₂ R'), IsBarComponent a u ∧
      p ≫ v = u ≫ p' := by
  obtain ⟨_, u, hu⟩ := exists_rep a R'
  have t := hp.comp hv
  rw [e] at t
  obtain ⟨i, k⟩ := t.over (hu.comp hp')
  exact ⟨_, hu.pre i, by rw [assoc, k]⟩

end Compare

structure BarTestFamily (f : ∀ i, DerivedHom (X i) Y) (S : Morita.RightModule Y.base) where
  tester : ∀ i, Morita.RightModule (X i).base
  testMap : ∀ i, DerivedHom (testBar (X i) (tester i)) (testBar Y S)
  isBarComponent : ∀ i, IsBarComponent (f i) (testMap i)

namespace BarTestFamily

def ofTests (f : ∀ i, DerivedHom (X i) Y) (S : Morita.RightModule Y.base) : BarTestFamily f S where
  tester i := (IsBarComponent.exists_rep (f i) S).choose
  testMap i := (IsBarComponent.exists_rep (f i) S).choose_spec.choose
  isBarComponent i := (IsBarComponent.exists_rep (f i) S).choose_spec.choose_spec

def mapH (H : BarTestFamily f S) (i : ι) :
    Morita.CohomologyMap ((testBar (X i) (H.tester i)).c () ()) ((testBar Y S).c () ()) :=
  fiberH (H.testMap i)

def strict (f : ∀ i, X i ⟶ Y) (S : Morita.RightModule Y.base) :
    BarTestFamily (fun i => ho (f i)) S where
  tester i := S.resR (f i).base
  testMap i := ho (barComponent (f i) S)
  isBarComponent _ := IsBarComponent.strict _ _

omit [Fintype ι] in
lemma mapH_strict (f : ∀ i, X i ⟶ Y) (S : Morita.RightModule Y.base) :
    (strict f S).mapH = fun i => mapBarH (f i) S := by
  funext i
  exact DFunLike.ext _ _ (fiberH_ho (barComponent (f i) S))

variable {b : DerivedHom Y Y'} {v : DerivedHom (testBar Y S) (testBar Y' S')}

lemma gradedIndependent_pre (H : BarTestFamily f S) (H' : BarTestFamily f' S')
    (a : ∀ i, DerivedHom (X i) (X' i)) [∀ i, IsIso (a i)]
    (e : ∀ i, f i ≫ b = a i ≫ f' i)
    (hv : IsBarComponent b v) (j : GradedIndependent H'.mapH g) :
    GradedIndependent H.mapH g := by
  choose u hu eu using fun i => IsBarComponent.square (e i) (H.isBarComponent i) (H'.isBarComponent i) hv
  refine DerivedBimodule.gradedIndependent_pre (fun i => fiberH (u i)) (fiberH v) ?_ ?_ j
  · intro i x
    rw [BarTestFamily.mapH, BarTestFamily.mapH, ← fiberH_comp, ← fiberH_comp, eu]
  · intro i
    have := (hu i).iso
    exact (fiberH_bijective (u i) _ _).injective

end BarTestFamily

def TestedIndependent (f : ∀ i, DerivedHom (X i) Y) (S : Morita.RightModule Y.base) (g : Degree) :=
  ∀ H : BarTestFamily f S, GradedIndependent H.mapH g

def TestedSpanning (f : ∀ i, DerivedHom (X i) Y) (S : Morita.RightModule Y.base) (g : Degree) :=
  ∀ H : BarTestFamily f S, SpansGrade H.mapH g

lemma testedIndependent_iff (H : BarTestFamily f S) :
    TestedIndependent f S g ↔ GradedIndependent H.mapH g :=
  ⟨fun h => h H, fun h H' =>
    H'.gradedIndependent_pre H (fun _ => 𝟙 _) (by simp) (IsBarComponent.ident Y S) h⟩

lemma testedIndependent_strict (f : ∀ i, X i ⟶ Y) (S : Morita.RightModule Y.base) (g : Degree) :
    TestedIndependent (fun i => ho (f i)) S g ↔ GradedIndependent (fun i => mapBarH (f i) S) g := by
  rw [testedIndependent_iff (BarTestFamily.strict f S), BarTestFamily.mapH_strict]

lemma IndependentBelow.testedIndependent {f : ∀ i, X i ⟶ Y} {n : ℤ}
    (h : IndependentBelow f S n) (k : totalDegree g < n) :
    TestedIndependent (fun i => ho (f i)) S g :=
  (testedIndependent_strict ..).mpr (h g k)

lemma TestedIndependent.pre (j : TestedIndependent f' S' g)
    (a : ∀ i, DerivedHom (X i) (X' i)) [∀ i, IsIso (a i)]
    (b : DerivedHom Y Y')
    (coin : S.zeroMark = S'.zeroMark ⋈ₘ adjointClass (derivedAlgebra b))
    (e : ∀ i, f i ≫ b = a i ≫ f' i) :
    TestedIndependent f S g := by
  obtain ⟨_, v⟩ := IsBarComponent.withTester b _ _ coin
  exact fun H => H.gradedIndependent_pre (BarTestFamily.ofTests ..) a e v (j _)

lemma IsBarComponent.inj_of_testedIndependent {d : DerivedHom Y Z} {O : Morita.RightModule Z.base}
    {p : DerivedHom (testBar Y S) (testBar Z O)} (h : IsBarComponent d p)
    (s : TestedSpanning f S g) (j : TestedIndependent (fun i => f i ≫ d) O g) :
    ∀ y : (testBar Y S).cohomology () (), Morita.Homogeneous g y → fiberH p y = 0 → y = 0 := by
  let H := BarTestFamily.ofTests f S
  let K : BarTestFamily (fun i => f i ≫ d) O := {
    tester := H.tester
    testMap := fun i => H.testMap i ≫ p
    isBarComponent := fun i => (H.isBarComponent i).comp h }
  refine inj_of_gradedIndependent _ (s H) ?_
  have e : K.mapH = fun i => (fiberH p).comp (H.mapH i) :=
    funext fun i => DFunLike.ext _ _ (fiberH_comp _ _)
  rw [← e]
  exact j K

lemma inj_mapBarH_of_testedIndependent (d : Y ⟶ Z) (O : Morita.RightModule Z.base)
    (s : TestedSpanning f (O.resR d.base) g) (j : TestedIndependent (fun i => f i ≫ ho d) O g) :
    ∀ y, Morita.Homogeneous g y → mapBarH d O y = 0 → y = 0 := by
  intro y hy h
  apply (IsBarComponent.strict d O).inj_of_testedIndependent s j y hy
  exact (fiberH_ho ..).trans h

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! ## Relative cofiber for maps over algebras -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : AlgebraModule}

open BigradedDG.Morita.DGAlgebra (chainMap)

abbrev moduleAction (X : AlgebraModule) := (module X).pairLeft () () ()

lemma moduleAction_mu (X : AlgebraModule) (a b x) :
    (moduleAction X).e ((mu X.base).e a b) x = (moduleAction X).e a ((moduleAction X).e b x) :=
  (module X).leftBalancedPairing.balance () () () () a b x

lemma moduleAction_linear (f : X ⟶ Y) (a x) :
    f.app () ((moduleAction X).e a x) = (moduleAction Y).e (chainMap f.base a) (f.app () x) :=
  (moduleMapOver f).left a x

def extensionPairing (f : X ⟶ Y) :
    Morita.BalancedPairing (cograph f.base) (module X) (module Y) where
  pairing _ _ _ := (moduleAction Y).arg₂ (f.app ())
  balance _ _ _ _ x a y := by
    change (moduleAction Y).e ((mu Y.base).e x (chainMap f.base a)) (f.app () y) =
      (moduleAction Y).e x (f.app () ((moduleAction X).e a y))
    rw [moduleAction_mu, moduleAction_linear]
  left _ _ _ _ a x y := moduleAction_mu Y a x (f.app () y)
  right _ _ _ _ x y a := by
    change ℂ at a
    exact map_smul (((moduleAction Y).e x).comp (f.app ()).map) (a : ℂ) y

def extensionMap (f : X ⟶ Y) : cograph f.base ⊚ module X ⟶ module Y :=
  (extensionPairing f).barMap.asHom

def IsCocartesian (f : X ⟶ Y) : Prop := WeakEq (extensionMap f)

def extensionCofiber (f : X ⟶ Y) : Morita.LeftModule Y.base := cofiber (extensionMap f)

lemma extensionCofiber_pair (f : X ⟶ Y) (g : Y ⟶ Z) :
    AssocPairings (cographAugmentation f.base g.base) (extensionPairing f)
      (extensionPairing (f ≫ g)) (extensionPairing g) where
  assoc _ _ _ _ a b x := by
    change (moduleAction Z).e ((mu Z.base).e a (chainMap g.base b)) (g.app () (f.app () x)) =
      (moduleAction Z).e a (g.app () ((moduleAction Y).e b (f.app () x)))
    rw [moduleAction_mu, moduleAction_linear]

variable {A B C D : Morita.DGAlgebra}

lemma zeroMarkedClass_weakEq {M N : Morita.Bimodule A B} {f : M ⟶ N} (w : WeakEq f) :
    M.zeroMark = N.zeroMark :=
  MarkedClass.zero_iff.mpr ⟨.forward f (fun _ => w)⟩

section Coast
variable {M N L : Morita.LeftModule A}
variable {f : M ⟶ N} {g : N ⟶ L}

lemma cofiber_pre (w : WeakEq f) :
    (cofiber (f ≫ g)).zeroMark = (cofiber g).zeroMark :=
  zeroMarkedClass_weakEq (cofiberMap_weakEq (Category.comp_id _) w (WeakEq.id _))

lemma cofiber_post (w : WeakEq g) :
    (cofiber (f ≫ g)).zeroMark = (cofiber f).zeroMark :=
  (zeroMarkedClass_weakEq (cofiberMap_weakEq (Category.id_comp _).symm (WeakEq.id _) w)).symm

end Coast

attribute [local irreducible] Morita.BalancedPairing.barMap

lemma AssocPairings.cofiber_comp {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {R : Morita.LeftModule C}
    {U : Morita.Bimodule A C} {V : Morita.LeftModule B} {W : Morita.LeftModule A}
    {d : Morita.BalancedPairing P Q U} {e : Morita.BalancedPairing Q R V}
    {l : Morita.BalancedPairing U R W} {r : Morita.BalancedPairing P V W}
    (h : AssocPairings d e l r) (hd : d.barMap.QuasiIso) :
    (cofiber l.barMap.asHom).zeroMark =
      (cofiber (Morita.Bimodule.barMap (𝟙 P) e.barMap.asHom ≫ r.barMap.asHom)).zeroMark := by
  rw [← h.comm, cofiber_pre (associate_weakEq P Q R),
    cofiber_pre (Morita.Bimodule.barMap_weakEquiv hd.weakEquiv (WeakEq.id R))]

private lemma extensionCofiber_comp_aux (f : X ⟶ Y) (g : Y ⟶ Z) :
    (extensionCofiber (f ≫ g)).zeroMark =
      (cofiber (Morita.Bimodule.barMap (𝟙 (cograph g.base)) (extensionMap f) ≫
            extensionMap g)).zeroMark :=
  (extensionCofiber_pair f g).cofiber_comp (cograph_quasi _ _)

lemma IsCocartesian.pre {f : X ⟶ Y} (hf : IsCocartesian f) (g : Y ⟶ Z) :
    (extensionCofiber (f ≫ g)).zeroMark = (extensionCofiber g).zeroMark :=
  (extensionCofiber_comp_aux f g).trans (cofiber_pre (Morita.Bimodule.barMap_weakEquiv
        (WeakEq.id _) hf))

lemma IsCocartesian.post (f : X ⟶ Y) {g : Y ⟶ Z} (hg : IsCocartesian g) :
    (extensionCofiber (f ≫ g)).zeroMark = adjointClass (ho g.base) ⋈ₘ
      (extensionCofiber f).zeroMark := by
  rw [adjointClass_ho, ← zeroMarkedClass_right, extensionCofiber_comp_aux, cofiber_post hg]
  exact (zeroMarkedClass_weakEq (Cofiber.prepend_weakEq (cograph g.base) (extensionMap f))).symm

lemma extensionCofiber_square {W : AlgebraModule}
    {f : X ⟶ Y} {f' : Z ⟶ W} {i : X ⟶ Z} {j : Y ⟶ W}
    (e : f ≫ j = i ≫ f') (hi : IsCocartesian i) (hj : IsCocartesian j) :
    (extensionCofiber f').zeroMark = adjointClass (ho j.base) ⋈ₘ (extensionCofiber f).zeroMark := by
  rw [← hi.pre f', ← e]
  exact hj.post f

lemma extensionMap_factor (f : X ⟶ Y) :
    extensionMap f =
      ((BimoduleMapOver.res Y.base.diagonal (.id _) f.base).horiz (moduleMapOver f)).cut.asHom ≫
        (module Y).leftBalancedPairing.barMap.asHom :=
  Morita.Bimodule.app_ext
    (pairing_square (extensionPairing f) (module Y).leftBalancedPairing
      (BimoduleMapOver.res Y.base.diagonal (.id _) f.base) (moduleMapOver f)
        (BimoduleMapOver.id (module Y))
      (fun _ _ _ _ _ => rfl))

lemma cocartesian_weakEq {f : X ⟶ Y} (w : WeakEq f) : IsCocartesian f := by
  obtain ⟨a, b⟩ := (AlgebraModule.weakEq_iff f).mp w
  rw [IsCocartesian, extensionMap_factor]
  refine WeakEq.comp ?_ (module Y).leftAug_quasi
  exact BimoduleMapOver.Quasi.horiz (p := BimoduleMapOver.res Y.base.diagonal (.id _) f.base)
    (q := moduleMapOver f)
    (Morita.BimoduleMap.quasiIso_id _) (fun i _ => b i)
    Function.bijective_id (fun _ _ => a)

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {X Y : AlgebraModule} {A B : Morita.DGAlgebra}

lemma cofiber_barComponent_join (f : X ⟶ Y) {R : Morita.Bimodule A Y.base}
    {S : Morita.Bimodule A X.base}
    (p : BimoduleMapOver (.id _) f.base S R) (hp : p.Quasi) :
    (cofiber (join p (moduleMapOver f))).zeroMark = (cofiber (barComponent f R)).zeroMark := by
  have e :
      Morita.Bimodule.barMap p.toBimoduleHom.asHom (𝟙 (module X)) ≫ barComponent f R =
        join p (moduleMapOver f) :=
    join_comp (f := 𝟙 X.base) (BimoduleMapOver.pure p.toBimoduleHom) (BimoduleMapOver.id _)
      (BimoduleMapOver.res R (.id _) f.base) (moduleMapOver f)
  exact e ▸ cofiber_pre (Morita.Bimodule.barMap_weakEquiv hp (WeakEq.id _))

attribute [local irreducible] Morita.barAssociatorMap
lemma cofiber_join_strip (T : Morita.Bimodule A B) (f : X ⟶ Y) {R : Morita.Bimodule B Y.base}
    {S : Morita.Bimodule B X.base}
    (p : BimoduleMapOver (.id _) f.base S R) :
    (cofiber (join ((BimoduleMapOver.id T).horiz p) (moduleMapOver f))).zeroMark =
      (T ⊚ cofiber (join p (moduleMapOver f))).zeroMark := by
  have e :
      Morita.Bimodule.barMap (𝟙 T) (join p (moduleMapOver f)) ≫
        (Morita.barAssociatorMap T R (module Y)).asHom =
      (Morita.barAssociatorMap T S (module X)).asHom ≫ join ((BimoduleMapOver.id T).horiz p) (moduleMapOver f) :=
    BimoduleMapOver.associate_cut (BimoduleMapOver.id T) p (moduleMapOver f)
  rw [zeroMarkedClass_weakEq (Cofiber.prepend_weakEq T (join p (moduleMapOver f)))]
  exact (zeroMarkedClass_weakEq (cofiberMap_weakEq e (associate_weakEq _ _ _)
        (associate_weakEq _ _ _))).symm

lemma cofiber_barComponent_nat (f : X ⟶ Y) {R S : Morita.Bimodule A Y.base} {m : R ⟶ S}
    (w : WeakEq m) :
    (cofiber (barComponent f R)).zeroMark = (cofiber (barComponent f S)).zeroMark :=
  zeroMarkedClass_weakEq (cofiberMap_weakEq (barComponent_natural f m).symm
    (Morita.Bimodule.barMap_weakEquiv (fun _ _ => w _ _) (WeakEq.id _))
    (Morita.Bimodule.barMap_weakEquiv w (WeakEq.id _)))

lemma cofiber_barComponent_strip (T : Morita.Bimodule A B) (R : Morita.Bimodule B Y.base)
    (f : X ⟶ Y) :
    (cofiber (barComponent f (T ⊚ R))).zeroMark =
      (T ⊚ cofiber (barComponent f R)).zeroMark := by
  let p := BimoduleMapOver.res R (.id _) f.base
  have w : ((BimoduleMapOver.id T).horiz p).Quasi :=
    BimoduleMapOver.Quasi.horiz (Morita.BimoduleMap.quasiIso_id _) (Morita.BimoduleMap.quasiIso_id _)
      Function.bijective_id (fun _ _ => CochainMap.quasiIso_id _)
  rw [← cofiber_barComponent_join _ _ w]
  exact cofiber_join_strip T f p

lemma cofiber_barComponent_diag (f : X ⟶ Y) :
    (extensionCofiber f).zeroMark = (cofiber (barComponent f Y.base.diagonal)).zeroMark := by
  have e : extensionMap f = barComponent f Y.base.diagonal ≫ (module Y).leftAug.asHom :=
    extensionMap_factor f
  rw [extensionCofiber, e, cofiber_post (module Y).leftAug_quasi.weakEquiv]

lemma extensionCofiber_test (f : X ⟶ Y) (R : Morita.Bimodule A Y.base) :
    (R ⊚ extensionCofiber f).zeroMark = (cofiber (barComponent f R)).zeroMark := by
  rw [zeroMarkedClass_comp, cofiber_barComponent_diag, ← zeroMarkedClass_comp,
      ← cofiber_barComponent_strip]
  exact cofiber_barComponent_nat f R.rightAug_quasi.weakEquiv

lemma zeroMarkedClass_lower {M N : Morita.Bimodule A B} {n : ℤ} (e : M.zeroMark = N.zeroMark) :
    M.VanishesBelow n ↔ N.VanishesBelow n := by
  obtain ⟨z⟩ := MarkedClass.zero_iff.mp e
  exact ⟨fun h => h.equiv z, fun h => h.equiv z.symm⟩

lemma cofiber_lower {M N : Morita.LeftModule A} (f : M ⟶ N) (n : ℤ) :
    (cofiber f).VanishesBelow n ↔ Morita.ConeBound n (f.mapCohomology (i := ()) (j := ())) := by
  rw [show f.mapCohomology = Morita.CohomologyMap.ofMap (f.app () ()) from rfl,
      Morita.Cone.bound_iff, Morita.vanishesBelow_iff_lower]
  let e := Cochain.coneIso (f.app () ())
  exact ⟨fun h => e.vanishesBelow (Morita.vanishesBelow_iff_lower.mp (h () ())),
    fun h _ _ => Morita.vanishesBelow_iff_lower.mpr (e.symm.vanishesBelow h)⟩

lemma extensionCofiber_connectivityBound (f : X ⟶ Y) (R : Morita.RightModule Y.base) (n : ℤ) :
    (R ⊚ extensionCofiber f).VanishesBelow n ↔ Morita.ConeBound n (mapBarH f R) :=
  (zeroMarkedClass_lower (extensionCofiber_test f R)).trans (cofiber_lower (barComponent f R) n)

end

end OAI.CategoryTheory.DG.DerivedBimodule
