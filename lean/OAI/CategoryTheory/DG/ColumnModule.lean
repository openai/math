import OAI.CategoryTheory.DG.BimoduleGraph.ClassZigzag
import OAI.CategoryTheory.DG.MarkedBimodule.Spans

/-!
DG modules and column bimodules give equivalent derived categories. Restriction corresponds to
tensoring with the graph bimodule.
-/

/-! ## Column equivalence DG modules and `Morita.LeftModule` matrices -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open BigradedDG

namespace BimoduleGraph

variable {A B : DG.DGCat}

abbrev col (M : DGModule A) : Morita.LeftModule (Morita.IndexedCategory.ofCategory A) := column M

abbrev repOf (P : Morita.LeftModule (Morita.IndexedCategory.ofCategory A)) : DGModule A := rep P

def columnFun (A : DG.DGCat) :
    DGModule A ⥤ Morita.LeftModule (Morita.IndexedCategory.ofCategory A) where
  obj := col
  map := fun f => columnMap f
  map_id _ := rfl
  map_comp _ _ := rfl

def repFun (A : DG.DGCat) :
    Morita.LeftModule (Morita.IndexedCategory.ofCategory A) ⥤ DGModule A where
  obj := repOf
  map := fun f => repMap f
  map_id _ := rfl
  map_comp _ _ := rfl

lemma column_counit_natural {P Q : Morita.LeftModule (Morita.IndexedCategory.ofCategory A)}
    (f : P ⟶ Q) :
    (columnFun A).map ((repFun A).map f) ≫ eqToHom (column_rep Q) =
      eqToHom (column_rep P) ≫ f := by
  induction P using column_induction
  induction Q using column_induction
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
  rfl

lemma column_homotopical (A : DG.DGCat) : Homotopical (columnFun A) :=
  fun _ _ _ h i _ => h i

lemma rep_homotopical (A : DG.DGCat) : Homotopical (repFun A) :=
  fun _ _ _ h i => h i ()

def derivedColumn : HoAction (col (A := A)) :=
  (column_homotopical A).hoAction

def derivedRep : HoAction (repOf (A := A)) :=
  (rep_homotopical A).hoAction

lemma derivedColumn_ho {M N : DGModule A} (f : M ⟶ N) :
    derivedColumn (ho f) = ho ((columnFun A).map f) :=
  (column_homotopical A).map_ho f

lemma derivedRep_ho {P Q : Morita.LeftModule (Morita.IndexedCategory.ofCategory A)} (f : P ⟶ Q) :
    derivedRep (ho f) = ho ((repFun A).map f) :=
  (rep_homotopical A).map_ho f

lemma rep_derivedColumn {M N : DGModule A} (f : DerivedHom M N) :
    derivedRep (derivedColumn f) = f :=
  ((derivedColumn (A := A)).trans derivedRep).same (HoAction.refl (C := DGModule A)) (by
    intro _ _ v
    rw [HoAction.trans_apply, derivedColumn_ho, derivedRep_ho]
    rfl) f

def columnsHo (A : DG.DGCat) :
    Ho (DGModule A) ≌ Ho (Morita.LeftModule (Morita.IndexedCategory.ofCategory A)) :=
  CategoryTheory.Equivalence.mk derivedColumn.functor derivedRep.functor
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
      (comp_id _).trans ((rep_derivedColumn f).symm.trans (id_comp _).symm)))
    (NatIso.ofComponents (fun P => (localizationFunctor _).mapIso (eqToIso (column_rep P.obj)))
        (fun f =>
      (derivedRep.trans derivedColumn).natural .refl (fun P => ho (eqToHom (column_rep P))) (by
        intro _ _ v
        rw [HoAction.trans_apply, derivedRep_ho, derivedColumn_ho, HoAction.refl_apply, ←ho_comp,
          column_counit_natural, ho_comp]) f))

instance derivedColumn_isEquivalence : (derivedColumn (A := A)).functor.IsEquivalence :=
  (columnsHo A).isEquivalence_functor

lemma colDg_bij {M N : DGModule A} :
    Function.Bijective (derivedColumn.map (x := M) (y := N)) :=
  (columnsHo A).fullyFaithfulFunctor.map_bijective (.of M) (.of N)

lemma derivedColumn_atH {M N : DGModule A} (f : DerivedHom M N) (a : A.Obj)
    (h : Homotopical (DGModule.ev a)) :
    DerivedHom.fiberH (derivedColumn f) (i := a) (j := ()) = DerivedHom.homology (h.map f) := by
  unfold DerivedHom.fiberH
  refine congrArg DerivedHom.homology
    ((derivedColumn.trans (Morita.Bimodule.component_derives a ()).hoAction).same h.hoAction ?_ f)
  intro _ _ v
  rw [HoAction.trans_apply, derivedColumn_ho, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply,
    Homotopical.map_ho, h.map_ho]
  rfl

open GraphBaseChange DGModule

/-- The comparison to strict base change. -/
def restrictMap (g : A ⟶ B) (M : DGModule B) :
    graphModule g ⊚ col M ⟶ col (restrict g M) :=
  (col M).restrictMap (strict g)

lemma weakEq_restrictMap (g : A ⟶ B) (M : DGModule B) :
    WeakEq (restrictMap g M) :=
  (col M).restrictMap_quasi (strict g)

lemma restrictMap_natural (g : A ⟶ B) {M N : DGModule B} (f : M ⟶ N) :
    Morita.Bimodule.barMap (𝟙 (graphModule g)) ((columnFun B).map f) ≫ restrictMap g N =
      restrictMap g M ≫ (columnFun A).map ((pull g).map f) :=
  Morita.Bimodule.app_ext (fun i j x =>
    congrArg (fun v => v.app (g.obj i) j x)
      (Morita.Bimodule.leftAug_naturality ((columnFun B).map f)))

/-- The column comparison with restriction. -/
def restrictIso (g : A ⟶ B) (M : DGModule B) :
    Ho.of (col (restrict g M)) ≅ Ho.of (graphModule g ⊚ col M) :=
  (weakEq_restrictMap g M).isoHo.symm

lemma restrictIso_inv (g : A ⟶ B) (M : DGModule B) :
    (restrictIso g M).inv = ho (restrictMap g M) :=
  rfl

lemma restrictIso_naturality (g : A ⟶ B) {M N : DGModule B} (f : DerivedHom M N) :
    derivedColumn (derivedRestrict g f) ≫ (restrictIso g N).hom =
      (restrictIso g M).hom ≫ DerivedHom.prepend (graphModule g) (derivedColumn f) := by
  rw [← Iso.eq_comp_inv, Category.assoc]
  symm
  rw [← Iso.eq_inv_comp]
  rw [restrictIso_inv, restrictIso_inv]
  refine Ho.naturality
    (derivedColumn.functor ⋙ DerivedHom.prepending (graphModule g))
    ((derivedRestrict g).functor ⋙ derivedColumn.functor)
    (fun M => ho (restrictMap g M)) (fun {M N} k => ?_) f
  change DerivedHom.prepend _ (derivedColumn (ho k)) ≫ _ = _ ≫ derivedColumn
    (derivedRestrict g (ho k))
  rw [derivedColumn_ho, derivedRestrict_ho, derivedColumn_ho, DerivedHom.prepend_ho, ← ho_comp,
      ← ho_comp,
    restrictMap_natural]

open GrassmannH in
lemma restrictIso_grassmann (g : A ⟶ B) (M : DGModule B) (a : A.Obj)
    (x : (col M).grassmannH (g.obj a) ()) :
    DerivedHom.mapGrassmannH (restrictIso g M).hom (i := a) (j := ()) x =
      (graph g).grassmannMark a ⋈ₕ x :=
  MarkedBimodule.grassmann_asRestriction (col M) (strict g) a () x

end BimoduleGraph

namespace ColumnModule
open BimoduleGraph GraphBaseChange DGModule DerivedHom
open MoritaObj.Coherence
open GrassmannH

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {X Y : DG.DGCat}

def fromColumn (P : Morita.Bimodule A (Morita.IndexedCategory.ofCategory X)) :
    Ho (DGModule X) ⥤ Ho (Morita.LeftModule A) :=
  derivedColumn.functor ⋙ prepending P

set_option genInjectivity false

structure DerivedEquivalence (P : Morita.Bimodule A (Morita.IndexedCategory.ofCategory X)) where
  isEquivalence : (fromColumn P).IsEquivalence
  quasiInverse : Ho (Morita.LeftModule A) ⥤ Ho (DGModule X)
  counitIso : quasiInverse ⋙ fromColumn P ≅ 𝟭 _
  inverse_isEquivalence : quasiInverse.IsEquivalence

variable {P : Morita.Bimodule A (Morita.IndexedCategory.ofCategory X)}
  {Q : Morita.Bimodule B (Morita.IndexedCategory.ofCategory Y)}

attribute [instance] DerivedEquivalence.inverse_isEquivalence

opaque ofEquivalence (h : (fromColumn P).IsEquivalence) : DerivedEquivalence P :=
  { isEquivalence := h
    quasiInverse := (fromColumn P).asEquivalence.inverse
    counitIso := (fromColumn P).asEquivalence.counitIso
    inverse_isEquivalence := inferInstance }

section
variable {K : Type} {C : Morita.IndexedCategory K}

private def cancelTensor (P : Morita.Bimodule A B) (Q : Morita.Bimodule B A)
    (e : Ho.of (P ⊚ Q) ≅ Ho.of A.diagonal) :
    prepending (C := C) Q ⋙ prepending P ≅ 𝟭 (Ho (Morita.Bimodule A C)) :=
  (NatIso.ofComponents (F := _ ⋙ _) (G := prepending (P ⊚ Q))
    (fun R => (α P Q R.obj).symm) (fun f => α_right P Q f)) ≪≫
  (NatIso.ofComponents (G := prepending A.diagonal)
    (fun R => (appending R.obj).mapIso e) (fun f => exchange _ f)) ≪≫
  NatIso.ofComponents (fun R => l R.obj) (fun f => l_nat f)

lemma isEquivalence_of_inverse (P : Morita.Bimodule A B) (Q : Morita.Bimodule B A)
    (e : Ho.of (P ⊚ Q) ≅ Ho.of A.diagonal) (d : Ho.of (Q ⊚ P) ≅ Ho.of B.diagonal) :
    (prepending (C := C) P).IsEquivalence :=
  (CategoryTheory.Equivalence.mk
    (prepending (C := C) P) (prepending Q)
    (cancelTensor Q P d).symm (cancelTensor P Q e)).isEquivalence_functor

end

def ofInverse (Q : Morita.Bimodule (Morita.IndexedCategory.ofCategory X) A)
    (e : Ho.of (P ⊚ Q) ≅ Ho.of A.diagonal)
    (d : Ho.of (Q ⊚ P) ≅ Ho.of (Morita.IndexedCategory.ofCategory X).diagonal) :
    DerivedEquivalence P :=
  have := isEquivalence_of_inverse (C := Morita.scalarAlgebra) P Q e d
  ofEquivalence (by unfold fromColumn; infer_instance)

namespace DerivedEquivalence

variable (o : DerivedEquivalence P)
variable {M N : Morita.LeftModule A}

def model (M : Morita.LeftModule A) : DGModule X :=
  (o.quasiInverse.obj (.of M)).obj

def derivedInverse : HoAction o.model :=
  ⟨fun f => o.quasiInverse.map f, fun _ => o.quasiInverse.map_id _,
      fun f g => o.quasiInverse.map_comp f g⟩

def counitApp (M : Morita.LeftModule A) : Ho.of (P ⊚ col (o.model M)) ≅ Ho.of M :=
  o.counitIso.app (.of M)

lemma counitApp_natural (f : DerivedHom M N) :
    prepend P (derivedColumn (o.derivedInverse f)) ≫ (o.counitApp N).hom =
      (o.counitApp M).hom ≫ f :=
  o.counitIso.hom.naturality f

def evalGenerator {i : I} {x : X.Obj} (t : P.grassmannH i x)
    (u : (col (o.model M)).grassmannH x ()) :
    M.grassmannH i () :=
  DerivedHom.mapGrassmannH (o.counitApp M).hom (t ⋈ₕ u)

lemma evalGenerator_natural (f : DerivedHom M N) {i : I} {x : X.Obj}
    (t : P.grassmannH i x) (u : (col (o.model M)).grassmannH x ()) :
    DerivedHom.mapGrassmannH f (o.evalGenerator t u) = o.evalGenerator t
      (DerivedHom.mapGrassmannH (derivedColumn (o.derivedInverse f)) u) := by
  unfold evalGenerator
  rw [← DerivedHom.mapGrassmannH_comp, ← o.counitApp_natural f, DerivedHom.mapGrassmannH_comp,
      DerivedHom.mapGrassmannH_prepend]

end DerivedEquivalence

/-! A square of kernels induces an iso between the two reading routes. -/

variable {G : Morita.Bimodule A B} {g : X ⟶ Y}

abbrev BaseChangeIso (P : Morita.Bimodule A (Morita.IndexedCategory.ofCategory X))
    (Q : Morita.Bimodule B (Morita.IndexedCategory.ofCategory Y)) (G : Morita.Bimodule A B)
    (g : X ⟶ Y) :=
  Ho.of (P ⊚ graphModule g) ≅ Ho.of (G ⊚ Q)

def baseChange (e : BaseChangeIso P Q G g) (N : DGModule Y) :
    Ho.of (P ⊚ col (restrict g N)) ≅ Ho.of (G ⊚ (Q ⊚ col N)) :=
  (prepending P).mapIso (restrictIso g N) ≪≫
  (α P (graphModule g) (col N)).symm ≪≫
  (appending (col N)).mapIso e ≪≫
  α G Q (col N)

lemma baseChange_formula (e : BaseChangeIso P Q G g) (N : DGModule Y) :
    (baseChange e N).hom =
      prepend P (restrictIso g N).hom ≫
      (α P (graphModule g) (col N)).inv ≫
      append e.hom (col N) ≫
      (α G Q (col N)).hom :=
  rfl

lemma baseChange_natural (e : BaseChangeIso P Q G g) {N N' : DGModule Y} (f : DerivedHom N N') :
    prepend P (derivedColumn (derivedRestrict g f)) ≫ (baseChange e N').hom =
      (baseChange e N).hom ≫ prepend G (prepend Q (derivedColumn f)) := by
  rw [baseChange_formula, baseChange_formula, ← prepend_comp_assoc,
    restrictIso_naturality, prepend_comp_assoc, α_right_assoc, exchange_assoc]
  simp only [Category.assoc]
  have he : prepend (G ⊚ Q) (derivedColumn f) ≫ (α G Q (col N')).hom =
      (α G Q (col N)).hom ≫ prepend G (prepend Q (derivedColumn f)) := by
    rw [← Iso.eq_comp_inv, Category.assoc, α_right, Iso.hom_inv_id_assoc]
  rw [he]

variable {i : I} {j : J} {x : X.Obj}

def RespectsGenerators (e : BaseChangeIso P Q G g)
    (p : P.grassmannH i x) (q : Q.grassmannH j (g.obj x)) (t : G.grassmannH i j) : Prop :=
  DerivedHom.mapGrassmannH e.hom (p ⋈ₕ (graph g).grassmannMark x) = t ⋈ₕ q

private lemma assoc_inv_grassmann {L K : Type} {U : Morita.IndexedCategory L}
    {V : Morita.IndexedCategory K}
    {G : Morita.Bimodule A B} {Q : Morita.Bimodule B U} {N : Morita.Bimodule U V} {l k}
    (t : G.grassmannH i j) (q : Q.grassmannH j l) (u : N.grassmannH l k) :
    DerivedHom.mapGrassmannH (α G Q N).inv (t ⋈ₕ q ⋈ₕ u) = (t ⋈ₕ q) ⋈ₕ u := by
  rw [← DerivedHom.mapGrassmannH_α, DerivedHom.mapGrassmannH_hom_inv]

lemma baseChange_evalGenerator (e : BaseChangeIso P Q G g)
    (p : P.grassmannH i x) (q : Q.grassmannH j (g.obj x)) (t : G.grassmannH i j)
    (align : RespectsGenerators e p q t)
    (N : DGModule Y) (u : (col (restrict g N)).grassmannH x ()) :
    DerivedHom.mapGrassmannH (baseChange e N).hom (p ⋈ₕ u) =
      t ⋈ₕ q ⋈ₕ (show (col N).grassmannH (g.obj x) () from u) := by
  rw [baseChange_formula, DerivedHom.mapGrassmannH_comp, DerivedHom.mapGrassmannH_prepend,
      restrictIso_grassmann, DerivedHom.mapGrassmannH_comp, assoc_inv_grassmann,
    DerivedHom.mapGrassmannH_comp, DerivedHom.mapGrassmannH_append, align, DerivedHom.mapGrassmannH_α]

namespace DerivedEquivalence

variable (o : DerivedEquivalence P) (o' : DerivedEquivalence Q) (e : BaseChangeIso P Q G g)

def baseChangeApp (o' : DerivedEquivalence Q) (e : BaseChangeIso P Q G g)
    (N : Morita.LeftModule B) :
    Ho.of (P ⊚ col (restrict g (o'.model N))) ≅ Ho.of (G ⊚ N) :=
  baseChange e _ ≪≫ (prepending G).mapIso (o'.counitApp N)

lemma baseChangeApp_formula (N : Morita.LeftModule B) :
    (o'.baseChangeApp e N).hom =
      (baseChange e (o'.model N)).hom ≫ prepend G (o'.counitApp N).hom := rfl

lemma baseChangeApp_natural {N N' : Morita.LeftModule B} (f : DerivedHom N N') :
    prepend P (derivedColumn (derivedRestrict g (o'.derivedInverse f))) ≫
      (o'.baseChangeApp e N').hom =
      (o'.baseChangeApp e N).hom ≫ prepend G f := by
  rw [baseChangeApp_formula, baseChangeApp_formula, ← Category.assoc, baseChange_natural, Category.assoc, Category.assoc,
      ← prepend_comp,
    counitApp_natural, prepend_comp]

variable {M M' : Morita.LeftModule A} {N N' : Morita.LeftModule B}

def send (f : DerivedHom (o.model M) (restrict g (o'.model N))) :
    DerivedHom M (G ⊚ N) :=
  (o.counitApp M).inv ≫ prepend P (derivedColumn f) ≫ (o'.baseChangeApp e N).hom

lemma send_counitApp (f : DerivedHom (o.model M) (restrict g (o'.model N))) :
    (o.counitApp M).hom ≫ o.send o' e f =
      prepend P (derivedColumn f) ≫ (o'.baseChangeApp e N).hom :=
  Iso.hom_inv_id_assoc ..

lemma send_bij : Function.Bijective (o.send o' e (M := M) (N := N)) := by
  have := o.isEquivalence
  let k := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (fromColumn P)).homEquiv
    (X := .of (o.model M)) (Y := .of (restrict g (o'.model N)))
  exact (k.trans ((o.counitApp M).homCongr (o'.baseChangeApp e N))).bijective

lemma send_pre (h : DerivedHom M M') (f : DerivedHom (o.model M') (restrict g (o'.model N))) :
    o.send o' e (o.derivedInverse h ≫ f) = h ≫ o.send o' e f := by
  rw [← cancel_epi (o.counitApp M).hom, send_counitApp, HoAction.comp, prepend_comp_assoc,
    ← Category.assoc (o.counitApp M).hom, ← counitApp_natural, Category.assoc, send_counitApp]

lemma send_post (f : DerivedHom (o.model M) (restrict g (o'.model N))) (h : DerivedHom N N') :
    o.send o' e (f ≫ derivedRestrict g (o'.derivedInverse h)) =
      o.send o' e f ≫ prepend G h := by
  rw [send, HoAction.comp, prepend_comp_assoc, baseChangeApp_natural, send]
  simp only [Category.assoc]

abbrev unrestricted (g : X ⟶ Y) (K : DGModule Y) (x : X.Obj)
    (u : (col (restrict g K)).grassmannH x ()) :
    (col K).grassmannH (g.obj x) () := u

lemma send_evalGenerator (f : DerivedHom (o.model M) (restrict g (o'.model N)))
    (p : P.grassmannH i x) (q : Q.grassmannH j (g.obj x)) (t : G.grassmannH i j)
    (align : RespectsGenerators e p q t)
    (u : (col (o.model M)).grassmannH x ()) :
    DerivedHom.mapGrassmannH (o.send o' e f) (o.evalGenerator p u) =
      t ⋈ₕ o'.evalGenerator (M := N) q (unrestricted g _ x (DerivedHom.mapGrassmannH
            (derivedColumn f) u)) := by
  rw [evalGenerator, ← DerivedHom.mapGrassmannH_comp, send_counitApp, DerivedHom.mapGrassmannH_comp,
      DerivedHom.mapGrassmannH_prepend, baseChangeApp_formula,
    DerivedHom.mapGrassmannH_comp, baseChange_evalGenerator _ _ q t align, DerivedHom.mapGrassmannH_prepend]
  rfl

end DerivedEquivalence

end ColumnModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open BigradedDG

open BimoduleGraph GraphBaseChange DGModule DerivedHom MarkedBimodule GrassmannH

variable {S : Type*}
  {A X : PointedDGCat S}

def MarkedBimodule.PureEquiv.adjunction (r : PureEquiv A X) :
    ColumnModule.DerivedEquivalence r.hom.bimodule :=
  ColumnModule.ofInverse r.inv.bimodule r.hom_inv.iso r.inv_hom.iso

namespace ColumnModule.DerivedEquivalence

variable {P : MarkedBimodule A X}
  (o : DerivedEquivalence P.bimodule) (M : Morita.LeftModule A.dg)

def evalAtObject (p : P.PureMarks) (s : S) :
    Morita.CohomologyMap ((col (o.model M)).c (X.mark s) ()) (M.c (A.mark s) ()) :=
  (DerivedHom.fiberH (o.counitApp M).hom).comp (p.insertMark _ s)

private lemma h_map_bij {X Y Z : Cochain} (f : Morita.CohomologyMap Y Z)
    (g : Morita.CohomologyMap X Y)
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (f.comp g) :=
  hf.comp hg

lemma evalAtObject_bij (p : P.PureMarks) (g : P.UniversalLeft) (s : S) :
    Function.Bijective (o.evalAtObject M p s) :=
  h_map_bij (DerivedHom.fiberH (o.counitApp M).hom) (p.insertMark (col (o.model M)) s)
    (DerivedHom.fiberH_bijective _ _ _) (p.insertMark_bij g ..)

lemma evalAtObject_grassmann (p : P.PureMarks) (s : S) (x : (col (o.model M)).grassmannH (X.mark s)
      ()) :
    GrassmannH.map (o.evalAtObject M p s) x =
      o.evalGenerator (P.mark s) x := by
  rw [evalAtObject, GrassmannH.map_comp, p.grassmann_insertMark]
  rfl

end ColumnModule.DerivedEquivalence

namespace ColumnModule

variable {J : Type} {B : Morita.IndexedCategory J}
  {w : A.cat.Obj → J}
  (F : Morita.QuasiFunctor A.dg B w)
  {Y : DG.DGCat}
  (g : X.cat ⟶ Y)
  (P : MarkedBimodule A X)
  (Q : MarkedBimodule ⟨B.toCategory, w ∘ A.mark⟩ ⟨Y, g.obj ∘ X.mark⟩)

private lemma exists_bimoduleSquare {B Y : PointedDGCat S} (P : MarkedBimodule A X)
    (g : MarkedBimodule X Y)
    (f : MarkedBimodule A B) (Q : MarkedBimodule B Y) (h : P ◆ₛ g ≈ₛ f ◆ₛ Q) :
    ∃ e : Ho.of (P.bimodule ⊚ g.bimodule) ≅ Ho.of (f.bimodule ⊚ Q.bimodule),
      ∀ s, DerivedHom.mapGrassmannH e.hom (P.mark s ⋈ₕ g.mark s) = f.mark s ⋈ₕ Q.mark s :=
  h

lemma baseChangeIso_exists
    (sq : P ◆ₛ (PointedDGCat.ofQuasiFunctor X (graph g)).markedGraph ≈ₛ
      (PointedDGCat.ofQuasiFunctor A F).markedGraph ◆ₛ Q) :
    ∃ e : BaseChangeIso P.bimodule Q.bimodule F.bimodule g, ∀ s,
      RespectsGenerators e (P.mark s) (Q.mark s) (F.grassmannMark (A.mark s)) := by
  have h : P ◆ₛ (graph g).markedBimodule X.mark ≈ₛ F.markedBimodule A.mark ◆ₛ Q :=
    ((PointedDGCat.markedGraph_ofQuasiFunctor X (graph g)).comp_left P).symm.trans <|
      sq.trans <| (PointedDGCat.markedGraph_ofQuasiFunctor A F).comp_right Q
  exact exists_bimoduleSquare P ((graph g).markedBimodule X.mark) (F.markedBimodule A.mark) Q h

end ColumnModule

end

end OAI.CategoryTheory.DG
