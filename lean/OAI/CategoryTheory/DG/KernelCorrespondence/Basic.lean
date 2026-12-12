import OAI.CategoryTheory.DG.GrassmannH.ModuleActions
import OAI.CategoryTheory.DG.KernelAction
import OAI.CategoryTheory.DG.MarkedRestriction

/-!
A transposition equivalence relates bimodules to diagram kernels. Fiber marks compare their actions
on cohomology.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option genSizeOf false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule hiding assoc
open MarkedRestriction

variable {I I' V V' : Type} {D : BigradedDG.Morita.IndexedCategory I}
  {D' : BigradedDG.Morita.IndexedCategory I'}
  {e : V → ℤ} {e' : V' → ℤ}
  {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram V' DG.DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}

structure KernelCorrespondence (D : BigradedDG.Morita.IndexedCategory I) (e : V → ℤ)
    (X Y : ModuleDiagram A) where
  modelCat : DG.DGCat
  algebraDiagram : AlgebraDiagram V DG.DGCat
  algebraRep : AlgebraRep algebraDiagram
  moduleDiagram : ModuleDiagram algebraDiagram
  transposition : Transposition algebraRep moduleDiagram modelCat e X Y
  solution : transposition.EquivalenceData
  bimodule : BigradedDG.Morita.Bimodule D (BigradedDG.Morita.IndexedCategory.ofCategory modelCat)
  equivalenceData : ColumnModule.DerivedEquivalence bimodule

namespace KernelCorrespondence

variable (a : KernelCorrespondence D e X Y)

def kernelFunctor : Ho (BigradedDG.Morita.LeftModule D) ⥤ SegalKernel Y X :=
  a.equivalenceData.quasiInverse ⋙ a.solution.theta

instance : a.kernelFunctor.IsEquivalence := by
  unfold kernelFunctor
  infer_instance

abbrev kernel (M : BigradedDG.Morita.LeftModule D) : SegalKernel Y X :=
  a.kernelFunctor.obj (.of M)

structure Corresponds (M : BigradedDG.Morita.LeftModule D) (P : SegalKernel Y X) where
  iso : a.kernel M ≅ P

def kernelIso (M : BigradedDG.Morita.LeftModule D) : a.Corresponds M (a.kernel M) :=
  ⟨Iso.refl _⟩

def moduleOfKernel (P : SegalKernel Y X) : BigradedDG.Morita.LeftModule D :=
  (a.kernelFunctor.objPreimage P).obj

def moduleOfKernelIso (P : SegalKernel Y X) : a.Corresponds (a.moduleOfKernel P) P :=
  ⟨a.kernelFunctor.objObjPreimageIso P⟩

variable {a}
  {M N L : BigradedDG.Morita.LeftModule D} {P Q R : SegalKernel Y X}

namespace Corresponds

/-- Transport along an iso of kernels. -/
def postIso (s : a.Corresponds M P) (i : P ≅ Q) : a.Corresponds M Q :=
  ⟨s.iso ≪≫ i⟩

def homEquiv (s : a.Corresponds M P) (t : a.Corresponds N Q) :
    DerivedHom M N ≃ (P ⟶ Q) :=
  (Functor.FullyFaithful.ofFullyFaithful a.kernelFunctor).homEquiv.trans
    (s.iso.homCongr t.iso)

variable (s : a.Corresponds M P) (t : a.Corresponds N Q)

theorem homEquiv_eq (f : DerivedHom M N) :
    s.homEquiv t f = s.iso.inv ≫ a.kernelFunctor.map f ≫ t.iso.hom :=
  rfl

theorem homEquiv_inv (f : DerivedHom M N) :
    s.homEquiv t f ≫ t.iso.inv = s.iso.inv ≫ a.kernelFunctor.map f := by
  rw [homEquiv_eq, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc,
      Iso.hom_inv_id, comp_id]

theorem homEquiv_hom (f : DerivedHom M N) :
    s.iso.hom ≫ s.homEquiv t f = a.kernelFunctor.map f ≫ t.iso.hom :=
  Iso.hom_inv_id_assoc ..

def shiftedIso (v : V) :
    ShiftedIso (a.transposition.split.atVertex v) (a.transposition.cocone.leg v) (e v)
      ((SegalRep.raw P).atVertex v) (a.equivalenceData.model M) :=
  (a.transposition.restrictKernel v).mapIso s.iso.symm ≪≫ a.solution.beta v
    (a.equivalenceData.model M)

theorem shiftedIso_natural (v : V) (f : DerivedHom M N) :
    (a.transposition.restrictKernel v).map (s.homEquiv t f) ≫ (t.shiftedIso v).hom =
      (s.shiftedIso v).hom ≫ (a.transposition.shiftedRestriction v).map
        (a.equivalenceData.derivedInverse f) := by
  change _ ≫ (a.transposition.restrictKernel v).map t.iso.inv ≫ (a.solution.evalIso v).hom.app _ =
    ((a.transposition.restrictKernel v).map s.iso.inv ≫ (a.solution.evalIso v).hom.app _) ≫ _
  rw [← _root_.CategoryTheory.Category.assoc, ← Functor.map_comp, homEquiv_inv, Functor.map_comp,
    _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc]
  exact congrArg (_ ≫ ·) ((a.solution.evalIso v).hom.naturality
      (a.equivalenceData.derivedInverse f))

end Corresponds
end KernelCorrespondence

variable {j : V → V'} {c : AlgebraDiagram.Map j A A'}
  {x : ModuleDiagram.Map c X X'} {y : ModuleDiagram.Map c Y Y'}
  {P Q R : SegalKernel Y X} {P' Q' R' : SegalKernel Y' X'}

namespace SegalKernel.MapOver

def onLeft (t : MapOver y x Q P') (f : P ⟶ Q) : MapOver y x P P' :=
  t.before f.hom

def onRight (t : MapOver y x P P') (g : P' ⟶ Q') : MapOver y x P Q' :=
  t.after g.hom

variable (t : MapOver y x Q P')

theorem on_exchange (f : P ⟶ Q) (g : P' ⟶ Q') :
    (t.onLeft f).onRight g = (t.onRight g).onLeft f :=
  ModuleRep.DerivedMap.exchange ..

theorem onLeft_id : t.onLeft (𝟙 _) = t := t.before_id

theorem onRight_id : t.onRight (𝟙 _) = t := t.after_id

theorem onLeft_comp (g : R ⟶ P) (f : P ⟶ Q) :
    t.onLeft (g ≫ f) = (t.onLeft f).onLeft g :=
  t.before_comp g.hom f.hom

theorem onRight_comp (f : P' ⟶ Q') (g : Q' ⟶ R') :
    t.onRight (f ≫ g) = (t.onRight f).onRight g :=
  t.after_comp f.hom g.hom

def viaIso (l : P ≅ Q) (r : P' ≅ Q') :
    MapOver y x P P' ≃ MapOver y x Q Q' where
  toFun t := (t.onRight r.hom).onLeft l.inv
  invFun t := (t.onRight r.inv).onLeft l.hom
  left_inv t := by
    dsimp only
    rw [on_exchange, ← onLeft_comp, ← onRight_comp, Iso.hom_inv_id,
      onRight_id, Iso.hom_inv_id, onLeft_id]
  right_inv t := by
    dsimp only
    rw [on_exchange, ← onLeft_comp, ← onRight_comp, Iso.inv_hom_id,
      onRight_id, Iso.inv_hom_id, onLeft_id]

end SegalKernel.MapOver

namespace KernelCorrespondence

structure BaseChange (a : KernelCorrespondence D e X Y) (a' : KernelCorrespondence D' e' X' Y')
    (G : BigradedDG.Morita.Bimodule D D') (x : ModuleDiagram.Map c X X')
      (y : ModuleDiagram.Map c Y Y') where
  modelMap : a.modelCat ⟶ a'.modelCat
  bimoduleSquare : ColumnModule.BaseChangeIso a.bimodule a'.bimodule G modelMap
  change : Transposition.Change modelMap x y a.transposition a'.transposition
  translation : Transposition.ChangeEquiv change a.solution a'.solution

namespace BaseChange

variable {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e' X' Y'}
  {M N : BigradedDG.Morita.LeftModule D} {M' N' : BigradedDG.Morita.LeftModule D'}
  {G : BigradedDG.Morita.Bimodule D D'} (l : BaseChange a a' G x y)
  (s : a.Corresponds M P) (s' : a'.Corresponds M' P')

def modelHomEquiv :
    DerivedHom M (G ⊚ M') ≃ DerivedHom (a.equivalenceData.model M)
      (restrict l.modelMap (a'.equivalenceData.model M')) :=
  (Equiv.ofBijective _ (a.equivalenceData.send_bij a'.equivalenceData l.bimoduleSquare)).symm

theorem send_modelHomEquiv (i : DerivedHom M (G ⊚ M')) :
    a.equivalenceData.send a'.equivalenceData l.bimoduleSquare (l.modelHomEquiv i) = i :=
  l.modelHomEquiv.symm_apply_apply i

theorem modelHomEquiv_pre (f : DerivedHom M N) (i : DerivedHom N (G ⊚ M')) :
    l.modelHomEquiv (f ≫ i) = a.equivalenceData.derivedInverse f ≫ l.modelHomEquiv i := by
  apply (a.equivalenceData.send_bij a'.equivalenceData l.bimoduleSquare).1
  rw [send_modelHomEquiv, ColumnModule.DerivedEquivalence.send_pre, send_modelHomEquiv]

theorem modelHomEquiv_post (i : DerivedHom M (G ⊚ M')) (g : DerivedHom M' N') :
    l.modelHomEquiv (i ≫ DerivedHom.prepend G g) =
      l.modelHomEquiv i ≫ derivedRestrict l.modelMap (a'.equivalenceData.derivedInverse g) := by
  apply (a.equivalenceData.send_bij a'.equivalenceData l.bimoduleSquare).1
  rw [send_modelHomEquiv, ColumnModule.DerivedEquivalence.send_post, send_modelHomEquiv]

def canonicalHomEquiv :
    DerivedHom M (G ⊚ M') ≃ SegalKernel.MapOver y x (a.kernel M) (a'.kernel M') :=
  l.modelHomEquiv.trans l.translation.cells

theorem canonicalHomEquiv_pre (f : DerivedHom M N) (i : DerivedHom N (G ⊚ M')) :
    l.canonicalHomEquiv (f ≫ i) = (l.canonicalHomEquiv i).onLeft (a.kernelFunctor.map f) := by
  unfold canonicalHomEquiv
  rw [Equiv.trans_apply, modelHomEquiv_pre]
  exact l.translation.pre _ _

theorem canonicalHomEquiv_post (i : DerivedHom M (G ⊚ M')) (g : DerivedHom M' N') :
    l.canonicalHomEquiv (i ≫ DerivedHom.prepend G g) = (l.canonicalHomEquiv i).onRight
      (a'.kernelFunctor.map g) := by
  unfold canonicalHomEquiv
  rw [Equiv.trans_apply, modelHomEquiv_post]
  exact l.translation.post _ _

def homEquiv :
    DerivedHom M (G ⊚ M') ≃ SegalKernel.MapOver y x P P' :=
  l.canonicalHomEquiv.trans (SegalKernel.MapOver.viaIso s.iso s'.iso)

theorem homEquiv_eq (i : DerivedHom M (G ⊚ M')) :
    l.homEquiv s s' i =
      ((l.canonicalHomEquiv i).onRight s'.iso.hom).onLeft s.iso.inv :=
  rfl

theorem pre (t : a.Corresponds N Q) (f : DerivedHom M N) (i : DerivedHom N (G ⊚ M')) :
    l.homEquiv s s' (f ≫ i) =
      (l.homEquiv t s' i).onLeft (s.homEquiv t f) := by
  rw [homEquiv_eq, homEquiv_eq, canonicalHomEquiv_pre, SegalKernel.MapOver.on_exchange,
    ← SegalKernel.MapOver.onLeft_comp, ← SegalKernel.MapOver.onLeft_comp, s.homEquiv_inv]

theorem post (t' : a'.Corresponds N' Q') (i : DerivedHom M (G ⊚ M')) (g : DerivedHom M' N') :
    l.homEquiv s t' (i ≫ DerivedHom.prepend G g) =
      (l.homEquiv s s' i).onRight (s'.homEquiv t' g) := by
  rw [homEquiv_eq, homEquiv_eq, canonicalHomEquiv_post, SegalKernel.MapOver.on_exchange,
    ← SegalKernel.MapOver.onRight_comp, ← SegalKernel.MapOver.onRight_comp, s'.homEquiv_hom]

private theorem left (w : SegalKernel.MapOver y x Q P') (f : P ⟶ Q) (v : V) :
    l.change.atRestrictKernel (w.onLeft f) v =
      (a.transposition.restrictKernel v).map f ≫ l.change.atRestrictKernel w v := by
  unfold Transposition.Change.atRestrictKernel SegalKernel.MapOver.onLeft
    ModuleRep.DerivedMap.atVertex
  rw [ModuleRep.DerivedMap.before_app, square_pre]
  rfl

private theorem right (w : SegalKernel.MapOver y x P P') (g : P' ⟶ Q') (v : V) :
    l.change.atRestrictKernel (w.onRight g) v = l.change.atRestrictKernel w v ≫
      derivedRestrict (l.change.moduleMap.atVertex v) ((a'.transposition.restrictKernel (j v)).map
          g) := by
  unfold Transposition.Change.atRestrictKernel SegalKernel.MapOver.onRight
    ModuleRep.DerivedMap.atVertex
  rw [ModuleRep.DerivedMap.after_app]
  exact square_post _ (w.atVertex v) ((SegalKernel.bare _ _ _).map g)

theorem beta (i : DerivedHom M (G ⊚ M')) (v : V) :
    (s.shiftedIso v).hom ≫ l.change.atShiftedRestriction (l.modelHomEquiv i) v =
      l.change.atRestrictKernel (l.homEquiv s s' i) v ≫
        derivedRestrict (l.change.moduleMap.atVertex v) (s'.shiftedIso (j v)).hom := by
  rw [homEquiv_eq, BaseChange.left, BaseChange.right, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc,
    ← (derivedRestrict (l.change.moduleMap.atVertex v)).comp]
  have h : (a'.transposition.restrictKernel (j v)).map s'.iso.hom ≫ (s'.shiftedIso (j v)).hom =
      (a'.solution.beta (j v) (a'.equivalenceData.model M')).hom :=
    ((a'.transposition.restrictKernel (j v)).mapIso s'.iso).hom_inv_id_assoc _
  rw [h]
  change ((a.transposition.restrictKernel v).map s.iso.inv ≫
    (a.solution.beta v (a.equivalenceData.model M)).hom) ≫ _ = _
  rw [_root_.CategoryTheory.Category.assoc, l.translation.beta]
  rfl

end BaseChange
end KernelCorrespondence

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option genSizeOf false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule hiding assoc
open MarkedRestriction

open GrassmannH

namespace KernelCorrespondence

variable {I I' V V' : Type} {D : BigradedDG.Morita.IndexedCategory I}
  {D' : BigradedDG.Morita.IndexedCategory I'}
  {e : V → ℤ} {e' : V' → ℤ}
  {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram V' DG.DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
  {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e' X' Y'}
  {M N : BigradedDG.Morita.LeftModule D} {M' : BigradedDG.Morita.LeftModule D'}
  {P Q : SegalKernel Y X} {P' : SegalKernel Y' X'}
  {v : V} {i : I} {i' : I'}
  {p : ((Y.tensor X.op).atVertex v).Obj}

abbrev markFiber (a : KernelCorrespondence D e X Y) (k : a.modelCat.Obj)
    (pt : a.bimodule.grassmannH i k) :
    MarkedBimodule ⟨D.toCategory, fun _ : Unit => i⟩ ⟨a.modelCat, fun _ => k⟩ :=
  ⟨a.bimodule, fun _ => pt⟩

structure FiberMark (a : KernelCorrespondence D e X Y) (v : V) (i : I)
    (p : ((Y.tensor X.op).atVertex v).Obj) where
  diagramObj : (a.moduleDiagram.atVertex v).Obj
  modelObj : a.modelCat.Obj
  mark : a.bimodule.grassmannH i modelObj
  pure : IsPure 0 mark
  universal : (a.markFiber modelObj mark).UniversalLeft
  split : (a.transposition.split.atVertex v).obj diagramObj = p
  join : (a.transposition.cocone.leg v).obj diagramObj = modelObj

namespace Corresponds

variable (s : a.Corresponds M P)

variable (u : a.FiberMark v i p)

/-- Read at the test, on cohomology. -/
def alpha :
    ShiftedHomologyMap (((SegalRep.raw P).atVertex v).C p) (M.c i ()) (e v) :=
  ShiftedBarComparison.alpha (z := a.markFiber u.modelObj u.mark) a.equivalenceData
    (fun _ => u.pure) M
    (s.shiftedIso v) () u.diagramObj u.split u.join

theorem alpha_bij : Function.Bijective (s.alpha u) :=
  ShiftedBarComparison.alpha_bij (z := a.markFiber u.modelObj u.mark)
    _ _ M (s.shiftedIso v) () _ _ _ u.universal

def toModuleClass (x : SegalRep.HElement P v p) : M.grassmannH i () :=
  (s.alpha u).grassmann x

theorem toModuleClass_bij : Function.Bijective (s.toModuleClass u) :=
  (s.alpha u).grassmann_bij.mpr (s.alpha_bij u)

def toModelClass (x : SegalRep.HElement P v p) :
    GrassmannH ((a.equivalenceData.model M).C u.modelObj) :=
  (MarkedRestriction.componentAt (s.shiftedIso v) u.diagramObj u.split u.join).grassmann x

lemma toModuleClass_eq (x : SegalRep.HElement P v p) :
    s.toModuleClass u x = a.equivalenceData.evalGenerator u.mark (s.toModelClass u x) := by
  unfold toModuleClass alpha
  rw [ShiftedBarComparison.alpha_grassmann, ColumnModule.DerivedEquivalence.evalAtObject_grassmann]
  rfl

private theorem grassmann_col {Z : DG.DGCat} {K L : DGModule Z} (f : DerivedHom K L)
    {k : Z.Obj} (x : GrassmannH (K.C k)) :
    DerivedHom.mapGrassmannH (BimoduleGraph.derivedColumn f) (i := k) (j := ()) x =
      DerivedHom.mapModuleH f x := by
  rw [DerivedHom.mapGrassmannH, componentH_col]
  rfl

theorem toModelClass_homEquiv (t : a.Corresponds N Q)
    (f : DerivedHom M N) (x : SegalRep.HElement P v p) :
    DerivedHom.mapModuleH (a.equivalenceData.derivedInverse f) (s.toModelClass u x) =
      t.toModelClass u (SegalRep.mapH (s.homEquiv t f) x) :=
  componentAt_vertical (s.shiftedIso v) (t.shiftedIso v)
    ((SegalKernel.bare Y X v).map (s.homEquiv t f)) (a.equivalenceData.derivedInverse f)
    (s.shiftedIso_natural t v f) u.split u.join x

theorem toModuleClass_homEquiv (t : a.Corresponds N Q)
    (f : DerivedHom M N) (x : SegalRep.HElement P v p) :
    DerivedHom.mapGrassmannH f (s.toModuleClass u x) = t.toModuleClass u
      (SegalRep.mapH (s.homEquiv t f) x) := by
  rw [toModuleClass_eq, toModuleClass_eq, a.equivalenceData.evalGenerator_natural, grassmann_col,
      s.toModelClass_homEquiv]

end Corresponds

/-! ## Crossing -/

namespace MarkComparison

variable {Z Z' : DG.DGCat} {g : Z ⟶ Z'}
  {m : BigradedDG.Morita.Bimodule D (BigradedDG.Morita.IndexedCategory.ofCategory Z)}
    {m' : BigradedDG.Morita.Bimodule D' (BigradedDG.Morita.IndexedCategory.ofCategory Z')}
  {G : BigradedDG.Morita.Bimodule D D'} (s : ColumnModule.BaseChangeIso m m' G g)
  {k : Z.Obj} {k' : Z'.Obj} (h : g.obj k = k')

def Aligned (pt : m.grassmannH i k) (pt' : m'.grassmannH i' k') (q : G.grassmannH i i') : Prop :=
  HEq (DerivedHom.mapGrassmannH s.hom (pt ⋈ₕ (GraphBaseChange.graph g).grassmannMark k)) (q ⋈ₕ pt')

lemma natural
    (o : ColumnModule.DerivedEquivalence m) (o' : ColumnModule.DerivedEquivalence m')
      (f : DerivedHom (o.model M) (DGModule.restrict g (o'.model M')))
    (pt : m.grassmannH i k) (pt' : m'.grassmannH i' k') (q : G.grassmannH i i')
    (align : Aligned s pt pt' q)
    (x : GrassmannH ((o.model M).C k)) :
    DerivedHom.mapGrassmannH (o.send o' s f) (o.evalGenerator pt x) =
      q ⋈ₕ o'.evalGenerator (M := M') pt' (mapOver f h x) := by
  subst k'
  have t := o.send_evalGenerator o' s f pt pt' q (eq_of_heq align) x
  rw [Corresponds.grassmann_col] at t
  exact t

end MarkComparison

namespace BaseChange

variable {j : V → V'} {c : AlgebraDiagram.Map j A A'}
  {x : ModuleDiagram.Map c X X'} {y : ModuleDiagram.Map c Y Y'}
  {G : BigradedDG.Morita.Bimodule D D'} (l : BaseChange a a' G x y)
  {p' : ((Y'.tensor X'.op).atVertex (j v)).Obj}

structure CompatibleMarks (u : a.FiberMark v i p) (u' : a'.FiberMark (j v) i' p')
    (q : G.grassmannH i i') : Prop where
  slot_eq : ((y.tensor x.op).atVertex v).obj p = p'
  diagramObj_eq : (l.change.moduleMap.atVertex v).obj u.diagramObj = u'.diagramObj
  modelObj_eq : l.modelMap.obj u.modelObj = u'.modelObj
  aligned : MarkComparison.Aligned l.bimoduleSquare u.mark u'.mark q

abbrev mapClassOver
    (t : SegalKernel.MapOver y x P P')
    (w : ((y.tensor x.op).atVertex v).obj p = p')
    (b : SegalRep.HElement P v p) :
    SegalRep.HElement P' (j v) p' :=
  mapOver (t.atVertex v) w b

variable (s : a.Corresponds M P) (s' : a'.Corresponds M' P')
  {u : a.FiberMark v i p} {u' : a'.FiberMark (j v) i' p'}
  {q : G.grassmannH i i'}

theorem toModelClass (h : l.CompatibleMarks u u' q)
    (f : DerivedHom M (G ⊚ M')) (b : SegalRep.HElement P v p) :
    mapOver (l.modelHomEquiv f) h.modelObj_eq (s.toModelClass u b) =
      s'.toModelClass u' (mapClassOver (l.homEquiv s s' f) h.slot_eq b) :=
  componentAt_square (s.shiftedIso v) (s'.shiftedIso (j v))
    (l.change.preservesShift v) (l.change.split_square v) (l.change.cocone.leg v)
    ((l.homEquiv s s' f).atVertex v) (l.modelHomEquiv f) (l.beta s s' f v)
    h.diagramObj_eq h.slot_eq h.modelObj_eq u.split u.join u'.split u'.join b

theorem toModuleClass (h : l.CompatibleMarks u u' q)
    (f : DerivedHom M (G ⊚ M')) (b : SegalRep.HElement P v p) :
    DerivedHom.mapGrassmannH f (s.toModuleClass u b) =
      q ⋈ₕ s'.toModuleClass u' (mapClassOver (l.homEquiv s s' f) h.slot_eq b) := by
  have k :=
    MarkComparison.natural l.bimoduleSquare h.modelObj_eq a.equivalenceData a'.equivalenceData
      (l.modelHomEquiv f)
    u.mark u'.mark q h.aligned (s.toModelClass u b)
  rw [l.send_modelHomEquiv, l.toModelClass s s' h] at k
  rw [s.toModuleClass_eq, s'.toModuleClass_eq]
  exact k

end BaseChange
end KernelCorrespondence

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option genInjectivity false
set_option genSizeOf false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule hiding assoc
open MarkedRestriction GrassmannH

variable {I V : Type} {D : BigradedDG.Morita.IndexedCategory I}

theorem ColumnModule.DerivedEquivalence.evalGenerator_classOfObj
    {Z : DG.DGCat} {P : BigradedDG.Morita.Bimodule D (BigradedDG.Morita.IndexedCategory.ofCategory
          Z)} (o : ColumnModule.DerivedEquivalence P) (M : BigradedDG.Morita.LeftModule D)
    {i j : I} {k k' : Z.Obj}
    (u : P.grassmannH i k) (v : P.grassmannH j k')
    {ν : GrassmannHomH Z k k'} {l : D.grassmannHom i j}
    (h : v ◁ₕ ν = l ▷ₕ u)
    (z : GrassmannFiberH (o.model M) k) :
    o.evalGenerator v (act (o.model M) ν z) =
      l ▷ₕ o.evalGenerator u z := by
  change o.evalGenerator v (ν ▷ₕ (show (BimoduleGraph.col (o.model M)).grassmannH k () from z)) = _
  rw [ColumnModule.DerivedEquivalence.evalGenerator, ColumnModule.DerivedEquivalence.evalGenerator,
      ← GrassmannH.barPair_balance, h, ← GrassmannH.barPair_leftAct,
      DerivedHom.mapGrassmannH_leftAct]

namespace KernelCorrespondence

variable {e : V → ℤ} {A : AlgebraDiagram V DG.DGCat} {X Y : ModuleDiagram A}
  {a : KernelCorrespondence D e X Y}
  {M : BigradedDG.Morita.LeftModule D} {P : SegalKernel Y X}
  {i j : I}

private theorem componentH_heq
    {Z L : DG.DGCat} (f : L ⟶ Z) (E : DGModule Z)
    {m : L.Obj} {k : Z.Obj} (h : f.obj m = k) (z : GrassmannFiberH E k) :
    HEq (restrictClass f E h z) z := by
  subst k
  rfl

private theorem componentH_act
    {Z L R : DG.DGCat} (f : L ⟶ Z) (g : R ⟶ Z) (E : DGModule Z)
    {m : L.Obj} {n : R.Obj} {k k' : Z.Obj}
    (h : f.obj m = k) (h' : g.obj n = k')
    {ν : GrassmannHomH Z (f.obj m) (g.obj n)} {ν' : GrassmannHomH Z k k'}
    (same : HEq ν ν') (z : GrassmannFiberH E k) :
    restrictClass g E h' (act E ν' z) = act E ν (restrictClass f E h z) := by
  subst k k'
  cases same
  rfl

namespace Corresponds

variable {w : V} {p : ((Y.tensor X.op).atVertex w).Obj}
    (s : a.Corresponds M P) (u : a.FiberMark w i p)

/-- Map onto the paired entry of the canonical model. -/
def inverseClassMap (b : SegalRep.HElement P w p) :
    a.transposition.KernelFiberH (a.kernel M) u.diagramObj :=
  restrictClass (a.transposition.split.atVertex w) ((SegalRep.raw (a.kernel M)).atVertex w) u.split
    (SegalRep.mapH s.iso.inv b)

theorem inverseClassMap_heq (b : SegalRep.HElement P w p) :
    HEq (s.inverseClassMap u b) (SegalRep.mapH s.iso.inv b) :=
  componentH_heq _ _ u.split _

private theorem shiftedIso_apply (b : SegalRep.HElement P w p) :
    DerivedHom.mapModuleH (s.shiftedIso w).hom (restrictClass _ _ u.split b) =
      Ho.markedBimoduleAt u.diagramObj (a.solution.beta w (a.equivalenceData.model M)).hom
        (s.inverseClassMap u b) := by
  change DerivedHom.mapModuleH (derivedRestrict (a.transposition.split.atVertex w)
      ((SegalKernel.bare Y X w).map s.iso.inv) ≫
    (a.solution.beta w (a.equivalenceData.model M)).hom) (restrictClass _ _ u.split b) = _
  rw [DerivedHom.mapModuleH_comp, mapModuleH_componentH _ u.split]
  rfl

theorem toModelClass_comparisonMap (b : SegalRep.HElement P w p) :
    restrictClass _ (a.equivalenceData.model M) u.join (s.toModelClass u b) =
      a.solution.evalFiber (a.equivalenceData.model M) u.diagramObj (s.inverseClassMap u b) := by
  have h := s.shiftedIso_apply u b
  rw [componentAt_shiftTarget (s.shiftedIso w) u.diagramObj u.split u.join,
      a.solution.mapH_beta] at h
  exact (GrassmannH.shift_bijective (e w)).injective h

end Corresponds

variable (x : VertexString V)
    {na wa : (A.obj x).Obj}
    {ns : (Y.atVertex x.finalColor).Obj} {ne : (Y.atVertex x.initial).Obj}
    {ws : (X.atVertex x.finalColor).Obj} {we : (X.atVertex x.initial).Obj}

/-- All data for testing action. -/
structure ActionComparison
    (u : a.FiberMark x.finalColor i (ns, ws)) (v : a.FiberMark x.initial j (ne, we))
    (t : Y.ActionInput x na ns ne) (r : X.ActionInput x wa ws we)
    (d : GrassmannHomH (A.obj x) wa na)
    (l : D.grassmannHom i j) where
  algebraObj : (a.algebraDiagram.obj x).Obj
  actionData : a.moduleDiagram.ActionInput x algebraObj u.diagramObj v.diagramObj
  algebraClass : a.algebraRep.HElement x algebraObj
  pair : (a.transposition.split.app x).obj actionData.entry = (t.entry, r.entry)
  class_eq : HEq (a.transposition.diagonalClass algebraClass) d
  ν : GrassmannHomH a.modelCat ((a.transposition.cocone.leg _).obj u.diagramObj) ((a.transposition.cocone.leg _).obj v.diagramObj)
  coaction_eq (E z) : a.transposition.cocone.RealizesAction E actionData algebraClass z (act E ν z)
  ν' : GrassmannHomH a.modelCat u.modelObj v.modelObj
  same : HEq ν ν'
  intertwines : v.mark ◁ₕ ν' = l ▷ₕ u.mark

namespace Corresponds

variable {x}
    {u : a.FiberMark x.finalColor i (ns, ws)} {v : a.FiberMark x.initial j (ne, we)}
    {t : Y.ActionInput x na ns ne} {r : X.ActionInput x wa ws we}
    {d : GrassmannHomH (A.obj x) wa na} {l : D.grassmannHom i j}
    (s : a.Corresponds M P) (p : ActionComparison x u v t r d l)

include p

theorem inverseClassMap_actionComparison (b : P.VertexClass _ ns ws) :
    s.inverseClassMap v (P.actOnClass t r d b) =
      a.transposition.actOnKernel (a.kernel M) p.actionData p.algebraClass
        (s.inverseClassMap u b) := by
  apply eq_of_heq
  refine (s.inverseClassMap_heq v _).trans ?_
  exact (heq_of_eq (SegalKernel.mapVertexClass_actOnClass s.iso.inv t r d b)).trans
    (a.transposition.actOnKernel_heq _ _ t r p.pair p.class_eq (s.inverseClassMap_heq u b)).symm

theorem toModelClass_actionComparison (b : P.VertexClass _ ns ws) :
    s.toModelClass v (P.actOnClass t r d b) =
      act (a.equivalenceData.model M) p.ν' (s.toModelClass u b) := by
  apply componentH_inj _ _ v.join
  rw [componentH_act _ _ _ u.join v.join p.same,
    s.toModelClass_comparisonMap, s.toModelClass_comparisonMap, s.inverseClassMap_actionComparison p]
  exact ModuleCocone.RealizesAction.unique a.solution.hypotheses.equivalence.toLiftsToSegalRep
    (a.solution.evalFiber_actOnH _ p.actionData p.algebraClass _) (p.coaction_eq _ _)

theorem toModuleClass_actionComparison (b : P.VertexClass _ ns ws) :
    s.toModuleClass v (P.actOnClass t r d b) =
      l ▷ₕ s.toModuleClass u b := by
  rw [s.toModuleClass_eq, s.toModuleClass_eq, s.toModelClass_actionComparison p]
  exact a.equivalenceData.evalGenerator_classOfObj M _ _ p.intertwines _

end Corresponds

end KernelCorrespondence

end

end OAI.CategoryTheory.DG
