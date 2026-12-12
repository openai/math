import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.DG.MarkedRestriction
import OAI.Geometry.ExoticSphere.EasternComparison.PureMarks

/-!
Marking the inclusion of the first variable in a pairing realizes the corresponding pointed action
on kernels.
-/

/-! Transporting marks on evaluations (left DG modules). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open OAI.CategoryTheory.DG.DGModule OAI.CategoryTheory.DG.BimoduleGraph
  OAI.CategoryTheory.DG.MarkedRestriction

abbrev pointed (A : DGCat) (i : A.Obj) : PointedCategory :=
  atObject (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory A) i

def pointedMap {A B : DGCat} (f : A ⟶ B) {i j} (h : f.obj i = j) :
    PointedFunctor (pointed A i) (pointed B j) :=
  .strict _ _ f h

variable {A B C : DGCat} {i : A.Obj} {j : B.Obj}
variable {E E' : DGModule A}

def markedClass (E : DGModule A) (x : PureMark (E.C i)) :
    KernelClass (pointed A i) atObjectUnit :=
  kernelClass (col E) (i := i) (j := ()) x

lemma markedClass_col (E : DGModule A) (x : PureMark (E.C i)) :
    markedClass E x = kernelClass (col E) (i := i) (j := ()) x :=
  rfl

lemma sp_col (d : DerivedHom E E') (x : GrassmannH (E.C i)) :
    DerivedHom.mapGrassmannH (derivedColumn d) (i := i) (j := ()) x =
      DerivedHom.mapModuleH d x := by
  rw [DerivedHom.mapGrassmannH, componentH_col, componentH_grassmann]

variable {x : PureMark (E.C i)} {x' : PureMark (E'.C i)}

lemma markedClass_le_iff :
    markedClass E x ≪ᶜ markedClass E' x' ↔
    ∃ f : DerivedHom E E', DerivedHom.mapModuleH f x.val = x'.val := by
  rw [markedClass_col, markedClass_col, kernelClass_le_iff]
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨f, rfl⟩ := colDg_bij.2 d
    exact ⟨f, (sp_col f _).symm.trans h⟩
  · rintro ⟨f, h⟩
    exact ⟨derivedColumn f, (sp_col f _).trans h⟩

lemma markedClass_eq_iff :
    markedClass E x = markedClass E' x' ↔
    ∃ f : DerivedHom E E', IsIso f ∧ DerivedHom.mapModuleH f x.val = x'.val := by
  rw [markedClass_col, markedClass_col, kernelClass_eq_iff]
  constructor
  · rintro ⟨d, r, h⟩
    obtain ⟨f, rfl⟩ := colDg_bij.2 d
    have s : IsIso (derivedColumn.functor.map f) := r
    exact ⟨f, isIso_of_reflects_iso f derivedColumn.functor, (sp_col f _).symm.trans h⟩
  · rintro ⟨f, r, h⟩
    exact ⟨derivedColumn f, derivedColumn.functor.map_isIso f, (sp_col f _).trans h⟩

lemma markedClass_all (x : KernelClass (pointed A i) atObjectUnit) :
    ∃ (E : DGModule A) (m : PureMark (E.C i)), x = markedClass E m := by
  induction x using KernelClass.ind with | pt p =>
  obtain ⟨P, z, g⟩ := p
  change CategoryTheory.BigradedDG.Morita.LeftModule
    (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory A) at P
  induction P using column_induction
  rename_i E
  exact ⟨E, PureMark.ofClass g, (kernelClass_halo _ g).symm⟩

def restrictMark (f : A ⟶ B) (h : f.obj i = j) (F : DGModule B)
    (y : PureMark (F.C j)) : PureMark ((DGModule.restrict f F).C i) :=
  show PureMark (F.C (f.obj i)) from h.symm ▸ y

lemma restrictMark_val (f : A ⟶ B) (h : f.obj i = j) (F : DGModule B)
    (y : PureMark (F.C j)) :
    (restrictMark f h F y).val = MarkedRestriction.restrictClass f F h y.val := by
  subst j; rfl

lemma markedClass_pull (f : A ⟶ B) (h : f.obj i = j) (F : DGModule B)
    (y : PureMark (F.C j)) :
    (pointedMap f h).kernel ≫ᶜ markedClass F y =
      markedClass (DGModule.restrict f F) (restrictMark f h F y) := by
  subst j
  exact PointedFunctor.kernel_restrict (A :=
      CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory A)
    (B := CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory B)
    (C := CategoryTheory.BigradedDG.Morita.scalarAlgebra) f i ⟨col F, y.scalarComponent, y.gr⟩

lemma markedClass_across {f : A ⟶ B} (h : f.obj i = j)
    {F : DGModule B} {y : PureMark (F.C j)} :
    markedClass E x = (pointedMap f h).kernel ≫ᶜ markedClass F y ↔
      ∃ d : DerivedHom E (DGModule.restrict f F), IsIso d ∧ mapOver d h x.val = y.val := by
  subst j
  rw [markedClass_pull, markedClass_eq_iff]
  rfl

open scoped OAI.CategoryTheory.DG.MarkedBimodule

def markedModule (E : DGModule A) (x : PureMark (E.C i)) :=
  MarkedRestriction.markedModule (fun _ : Unit => i) E (fun _ => x.val)

lemma markedClass_markedModule (h : EasternComparison.markedModule E x ≈ₛ
      EasternComparison.markedModule E' x') :
    markedClass E x = markedClass E' x' := by
  rw [markedClass_col, markedClass_col]
  exact kernelClass_eq h.iso.hom (h.iso_mark ())

lemma markedClass_payload {f : A ⟶ B} {g : A ⟶ C} {k : C.Obj}
    {F : DGModule B} {G : DGModule C} {n : ℤ} (e : n = 0)
    (β : ShiftedIso f g n F G)
    (p : f.obj i = j) (q : g.obj i = k)
    (y : PureMark (F.C j)) (z : PureMark (G.C k))
    (u : (MarkedRestriction.componentAt β i p q).grassmann y.val = z.val) :
    (pointedMap f p).kernel ≫ᶜ markedClass F y =
      (pointedMap g q).kernel ≫ᶜ markedClass G z := by
  rw [markedClass_pull, markedClass_pull]
  apply markedClass_markedModule
  have hh : EasternComparison.markedModule (DGModule.restrict f F) (restrictMark f p F y) ≈ₛ
      (EasternComparison.markedModule (DGModule.restrict g G) (restrictMark g q G z)).shiftQ n := by
    rw [EasternComparison.markedModule, EasternComparison.markedModule, ←markedModule_shiftQ]
    exact markedModule_derivedIso _ _ _ β
      (fun _ => by rw [restrictMark_val, restrictMark_val, componentAt_shiftTarget, u])
  exact hh.trans (by rw [e]; exact MarkedBimodule.shiftQ_zero _)

/-! Positive column of a kernel. -/

open MonoidalCategory

lemma markedClass_repOf (P : CategoryTheory.BigradedDG.Morita.LeftModule
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory A)) (z : PureMark (P.c i ())) :
    markedClass (A := A) (repOf P) z = kernelClass P z := by
  induction P using column_induction
  rfl

lemma eval_kernelClass (P : CategoryTheory.BigradedDG.Morita.Bimodule
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory A)
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory B)) (z : PureMark (P.c i j)) :
    kernelClass P z ≫ᶜ (pointed B j).basepointEvaluation =
      kernelClass (P.resR ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory B).scalar
            j)) (i := i) (j := ()) z :=
  PointedFunctor.rightAdjoint_restrict ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
        B).scalar j) () ⟨P, z.scalarComponent, z.gr⟩

private def rowRestrictionIso (P : Kernel A B) (j : B.Obj) :
    repOf (A := A) (P.bimodule.resR ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
            B).scalar j)) ≅
      DGModule.column P (show (DGCat.opp.obj B).Obj from j) :=
  Grassmann.assembleIso _ _ (fun i => Iso.refl (P.C (i, j))) (by
    intro i i' a b
    erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id]
    exact Kernel.leftAct_bimodule P a b)

private lemma rowRestrictionIso_dot (P : Kernel A B) (x : GrassmannH (P.C (i, j))) :
    DerivedHom.mapModuleH (ho (rowRestrictionIso P j).hom) (a := i) x = x := by
  rw [DerivedHom.mapModuleH_ho]; exact arrow_id x

def pointedFirstInclusion (A : DGCat) (i : A.Obj) (B : DGCat) (j : B.Obj) :=
  pointedMap (Grassmann.alongA A (show (DGCat.opp.obj B).Obj from j)) (i := i) rfl

lemma pointedFirstInclusion_markedClass (P : Kernel A B) (x : PureMark (P.C (i, j))) :
    (pointedFirstInclusion A i B j).kernel ≫ᶜ markedClass P x =
      kernelClass P.bimodule (i := i) (j := j) x ≫ᶜ (pointed B j).basepointEvaluation := by
  symm
  rw [pointedFirstInclusion, markedClass_pull, eval_kernelClass, ←markedClass_repOf,
      markedClass_eq_iff]
  exact ⟨ho (rowRestrictionIso P j).hom, (localizationFunctor _).map_isIso
      (rowRestrictionIso P j).hom, rowRestrictionIso_dot P x.val⟩

end EasternComparison

end

end OAI.Geometry.ExoticSphere

/-! We compute on positive chambers and coends in the kernel bicategory. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedRestriction

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}

structure PointedAction (A : AlgebraDiagram V DGCat) (v : V) where
  moduleDiagram : ModuleDiagram A
  basepoint : (moduleDiagram.atVertex v).Obj

namespace PointedAction

abbrev category (X : PointedAction A v) := X.moduleDiagram.atVertex v

abbrev pointedCategory (X : PointedAction A v) := pointed X.category X.basepoint

abbrev tensor (Y X : PointedAction A v) := Y.category ⊗ DGCat.opp.obj X.category

abbrev pairObj (Y X : PointedAction A v) : (Y.tensor X).Obj := (Y.basepoint, X.basepoint)

abbrev pointedTensor (Y X : PointedAction A v) := pointed (Y.tensor X) (Y.pairObj X)

abbrev pointedFirstInclusion (Y X : PointedAction A v) :
    PointedFunctor Y.pointedCategory (Y.pointedTensor X) :=
  EasternComparison.pointedFirstInclusion Y.category Y.basepoint X.category X.basepoint

end PointedAction

variable {X Y : PointedAction A v} {e : V → ℤ}

/-- A kernel, reverse direction. -/
structure MarkedKernel (X Y : PointedAction A v) where
  segalKernel : SegalKernel Y.moduleDiagram X.moduleDiagram
  mark : PureMark (((SegalRep.raw segalKernel).atVertex v).C (Y.pairObj X))

namespace MarkedKernel

variable (P : MarkedKernel X Y)

abbrev underlyingKernel : Kernel Y.category X.category := (SegalRep.raw P.segalKernel).atVertex v

def bimoduleClass : KernelClass Y.pointedCategory X.pointedCategory :=
  kernelClass P.underlyingKernel.bimodule (i := Y.basepoint) (j := X.basepoint) P.mark

def moduleClass : KernelClass (Y.pointedTensor X) atObjectUnit :=
  markedClass P.underlyingKernel P.mark

lemma pointedFirstInclusion_position :
    (Y.pointedFirstInclusion X).kernel ≫ᶜ P.moduleClass =
    P.bimoduleClass ≫ᶜ X.pointedCategory.basepointEvaluation :=
  pointedFirstInclusion_markedClass P.underlyingKernel P.mark

/-- Mark-preserving kernel map. -/
def MapsTo (P Q : MarkedKernel X Y) : Prop :=
  ∃ f : P.segalKernel ⟶ Q.segalKernel, SegalRep.mapH f P.mark.val = Q.mark.val

end MarkedKernel

structure MarkedPairing (e : V → ℤ) (X Y : PointedAction A v) where
  zero : e v = 0
  target : DGCat
  targetObj : target.Obj
  algebraDiagram : AlgebraDiagram V DGCat
  algebraRep : AlgebraRep algebraDiagram
  moduleDiagram : ModuleDiagram algebraDiagram
  sourceObj : (moduleDiagram.atVertex v).Obj
  pairingData : Transposition algebraRep moduleDiagram target e X.moduleDiagram Y.moduleDiagram
  solution : pairingData.EquivalenceData
  splits : (pairingData.split.atVertex v).obj sourceObj = Y.pairObj X
  joins : (pairingData.cocone.leg v).obj sourceObj = targetObj

namespace MarkedPairing

variable (T : MarkedPairing e X Y)

abbrev targetPointed := pointed T.target T.targetObj

abbrev pair := pointed (T.moduleDiagram.atVertex v) T.sourceObj

def coactionMap : PointedFunctor T.pair T.targetPointed :=
  pointedMap (T.pairingData.cocone.leg v) T.joins

def splitMap : PointedFunctor T.pair (Y.pointedTensor X) :=
  pointedMap (T.pairingData.split.atVertex v) T.splits

/-- Kernel-evaluation isomorphism. -/
abbrev Realization (E : DGModule T.target) (P : SegalKernel Y.moduleDiagram X.moduleDiagram) :=
  T.solution.theta.obj (.of E) ≅ P

variable {E E' : DGModule T.target} {P Q : SegalKernel Y.moduleDiagram X.moduleDiagram}

def homEquiv (a : T.Realization E P) (b : T.Realization E' Q) :
    DerivedHom E E' ≃ (P ⟶ Q) :=
  (Functor.FullyFaithful.ofFullyFaithful T.solution.theta).homEquiv.trans
    (a.homCongr b)

lemma homEquiv_eq (a : T.Realization E P) (b : T.Realization E' Q) (g : DerivedHom E E') :
    T.homEquiv a b g = a.inv ≫ T.solution.theta.map g ≫ b.hom := rfl

def pairingMap (a : T.Realization E P) :
    ShiftedIso (T.pairingData.split.atVertex v) (T.pairingData.cocone.leg v) (e v)
      ((SegalRep.raw P).atVertex v) E :=
  (T.pairingData.restrictKernel v).mapIso a.symm ≪≫ T.solution.beta v E

lemma pairingMap_nat (a : T.Realization E P) (b : T.Realization E' Q) (g : DerivedHom E E') :
    (T.pairingData.restrictKernel v).map (T.homEquiv a b g) ≫ (T.pairingMap b).hom =
      (T.pairingMap a).hom ≫ (T.pairingData.shiftedRestriction v).map g := by
  have h : T.homEquiv a b g ≫ b.inv = a.inv ≫ T.solution.theta.map g := by
    rw [homEquiv_eq, assoc, assoc, Iso.hom_inv_id, comp_id]
  change _ ≫ (T.pairingData.restrictKernel v).map b.inv ≫ (T.solution.evalIso v).hom.app _ =
    ((T.pairingData.restrictKernel v).map a.inv ≫ (T.solution.evalIso v).hom.app _) ≫ _
  rw [← assoc, ← Functor.map_comp, h, Functor.map_comp, assoc, assoc]
  exact congrArg (_ ≫ ·) ((T.solution.evalIso v).hom.naturality g)

def evaluationIso (a : T.Realization E P) :=
  MarkedRestriction.componentAt (T.pairingMap a) T.sourceObj T.splits T.joins

lemma evaluationIso_bijective (a : T.Realization E P) : Function.Bijective (T.evaluationIso a) :=
  MarkedRestriction.componentAt_bij ..

lemma homEquiv_on_class (a : T.Realization E P) (b : T.Realization E' Q)
    (g : DerivedHom E E') (x y) :
    DerivedHom.mapModuleH g ((T.evaluationIso a).grassmann x) = (T.evaluationIso b).grassmann y ↔
      SegalRep.mapH (T.homEquiv a b g) x = y := by
  have h : DerivedHom.mapModuleH g ((T.evaluationIso a).grassmann x) =
      (T.evaluationIso b).grassmann (SegalRep.mapH (T.homEquiv a b g) x) :=
    componentAt_vertical (T.pairingMap a) (T.pairingMap b)
      ((SegalKernel.bare _ _ _).map _) g (T.pairingMap_nat a b g)
      T.splits T.joins x
  rw [h]
  exact ((T.evaluationIso b).grassmann_bij.mpr (T.evaluationIso_bijective b)).1.eq_iff

end MarkedPairing

structure RepresentedKernel (T : MarkedPairing e X Y) where
  kernel : MarkedKernel X Y
  moduleObj : DGModule T.target
  comparison : T.Realization moduleObj kernel.segalKernel

namespace RepresentedKernel

variable {T : MarkedPairing e X Y}
variable (L R : RepresentedKernel T)

def moduleMark : PureMark (L.moduleObj.C T.targetObj) :=
  L.kernel.mark.shift (T.evaluationIso L.comparison) T.zero

def moduleClass : KernelClass T.targetPointed atObjectUnit :=
  markedClass L.moduleObj L.moduleMark

lemma splitMap_eq :
    T.splitMap.kernel ≫ᶜ L.kernel.moduleClass = T.coactionMap.kernel ≫ᶜ L.moduleClass :=
  markedClass_payload T.zero (T.pairingMap L.comparison) T.splits T.joins L.kernel.mark L.moduleMark
    rfl

lemma reads_iff (g : DerivedHom L.moduleObj R.moduleObj) :
    DerivedHom.mapModuleH g L.moduleMark.val = R.moduleMark.val ↔
      SegalRep.mapH (T.homEquiv L.comparison R.comparison g) L.kernel.mark.val =
        R.kernel.mark.val :=
  T.homEquiv_on_class ..

lemma refinement_iff :
    L.moduleClass ≪ᶜ R.moduleClass ↔ L.kernel.MapsTo R.kernel := by
  rw [moduleClass, moduleClass, markedClass_le_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨_, (L.reads_iff R g).mp h⟩
  · rintro ⟨f, h⟩
    obtain ⟨g, rfl⟩ := (T.homEquiv L.comparison R.comparison).surjective f
    exact ⟨g, (L.reads_iff R g).mpr h⟩

end RepresentedKernel

namespace MarkedPairing
variable (T : MarkedPairing e X Y)

def represent (S : MarkedKernel X Y) : RepresentedKernel T :=
  ⟨S, (T.solution.theta.objPreimage S.segalKernel).obj, T.solution.theta.objObjPreimageIso
      S.segalKernel⟩

lemma exists_representation (c : KernelClass T.targetPointed atObjectUnit) :
    ∃ L : RepresentedKernel T, L.moduleClass = c := by
  obtain ⟨E, m, rfl⟩ := markedClass_all c
  let P := T.solution.theta.obj (.of E)
  let a : T.Realization E P := Iso.refl _
  obtain ⟨x, xh⟩ := (PureMark.shift_bij (T.evaluationIso a) T.zero (T.evaluationIso_bijective a)).2 m
  exact ⟨⟨⟨P, x⟩, E, a⟩, congrArg (markedClass E) xh⟩

def RepresentsComparison (u : KernelClass Y.pointedCategory T.targetPointed) : Prop :=
  ∀ L : RepresentedKernel T, u ≫ᶜ L.moduleClass = L.kernel.bimoduleClass ≫ᶜ
    X.pointedCategory.basepointEvaluation

lemma representsComparison_coactionMap (w : KernelClass Y.pointedCategory T.pair)
    (h : w ≫ᶜ T.splitMap.kernel = (Y.pointedFirstInclusion X).kernel) :
    T.RepresentsComparison (w ≫ᶜ T.coactionMap.kernel) := by
  intro L
  rw [KernelClass.assoc, ←L.splitMap_eq, ←KernelClass.assoc, h]
  exact L.kernel.pointedFirstInclusion_position

end MarkedPairing
end EasternComparison

end

end OAI.Geometry.ExoticSphere
