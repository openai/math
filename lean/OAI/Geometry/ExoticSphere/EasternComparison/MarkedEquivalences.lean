import OAI.CategoryTheory.BigradedDG.Morita.BasepointAlgebra
import OAI.CategoryTheory.BigradedDG.Morita.SplitKernels
import OAI.CategoryTheory.DG.ShiftedBarComparison
import OAI.Geometry.ExoticSphere.EasternComparison.PureMarks
import OAI.Geometry.Skein.Collar.CohomologyComparison

/-!
Gluing along an equivalence of marked categories and the induced map on basepoint endomorphisms.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedBimodule OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {S T : Type*} {X Y Z : PointedDGCat S}

abbrev markedCategory (X : PointedDGCat S) (s : S) := atObject X.dg (X.mark s)

def HasPureMark (P : MarkedBimodule X Y) (s : S) (c : KernelClass (markedCategory X s)
      (markedCategory Y s)) :
    Prop :=
  ∃ m : PureMark (P.bimodule.c (X.mark s) (Y.mark s)), m.val = P.mark s ∧ kernelClass P.bimodule m =
    c

namespace HasPureMark

variable {P P' : MarkedBimodule X Y} {Q : MarkedBimodule Y Z} {s : S}
variable {p p' : KernelClass (markedCategory X s) (markedCategory Y s)}
  {q : KernelClass (markedCategory Y s) (markedCategory Z s)}

lemma exists_of (clean : PureMarks P) (s : S) : ∃ p, HasPureMark P s p :=
  ⟨_, ⟨_, clean s⟩, rfl, rfl⟩

lemma eq (h : HasPureMark P s p) (k : HasPureMark P' s p') (e : P ≈ₛ P') : p = p' := by
  obtain ⟨m, w, rfl⟩ := h
  obtain ⟨m', w', rfl⟩ := k
  exact kernelClass_eq e.iso.hom (by rw [w, w', e.iso_mark])

lemma same (h : HasPureMark P s p) (e : P ≈ₛ P') : HasPureMark P' s p := by
  obtain ⟨m, w, rfl⟩ := h
  exact ⟨PureMark.map (DerivedHom.fiberH e.iso.hom) m, by
    change DerivedHom.mapGrassmannH _ _ = _
    rw [w, e.iso_mark],
    (kernelClass_eq e.iso.hom rfl).symm⟩

lemma reindex (f : T → S) (t : T) {c : KernelClass (markedCategory X (f t))
      (markedCategory Y (f t))}
    (h : HasPureMark P (f t) c) :
    HasPureMark (P.reindex f) t c := h

lemma comp (h : HasPureMark P s p) (k : HasPureMark Q s q) :
    HasPureMark (P ◆ₛ Q) s (p ≫ᶜ q) := by
  obtain ⟨m, w, rfl⟩ := h
  obtain ⟨n, w', rfl⟩ := k
  refine ⟨PureMark.pair (CategoryTheory.BigradedDG.Morita.Bimodule.insertPair ..) m n, ?_,
      kernelClass_join ..⟩
  change m.val ⋈ₕ n.val = P.mark s ⋈ₕ Q.mark s
  rw [w, w']

private lemma turn_kernelClass {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J} {i j}
    (U : CategoryTheory.BigradedDG.Morita.Bimodule A B) (m : PureMark (U.c i j)) :
    kernelClass U.transpose (i := j) (j := i) m = (kernelClass U m).transpose :=
  KernelClass.transpose_eq ⟨U, m.scalarComponent, m.gr⟩

private lemma split_kernelClass {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory
      I} {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J} {i j}
    (U : CategoryTheory.BigradedDG.Morita.LeftModule (A ⊠ B)) (m : PureMark (U.c (i, j) ())) :
    kernelClass (U.split ()) (i := i) (j := j) m =
      KernelClass.split (X := atObject A i) (Y := atObject B j) (kernelClass U m) :=
  KernelClass.split_eq (X := atObject A i) (Y := atObject B j) ⟨U, m.scalarComponent, m.gr⟩

lemma turn (h : HasPureMark P s p) : HasPureMark P.opBimodule s p.transpose := by
  obtain ⟨m, w, rfl⟩ := h
  exact ⟨m, w, turn_kernelClass P.bimodule m⟩

lemma split {U : MarkedBimodule (X.tensor Y) .unitCat}
    {u : KernelClass ((markedCategory X s).tensor (markedCategory Y s)) atObjectUnit}
    (h : HasPureMark U s u) : HasPureMark U.split s u.split := by
  obtain ⟨m, w, rfl⟩ := h
  exact ⟨m, w, split_kernelClass (A := X.dg) (B := Y.dg) U.bimodule m⟩

variable {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J}

lemma raw (i : S → I) (j : S → J) (U : CategoryTheory.BigradedDG.Morita.Bimodule A B)
    (x : ∀ s, U.grassmannH (i s) (j s))
    (m : PureMark (U.c (i s) (j s))) (e : m.val = x s) :
    HasPureMark (ofBimodule i j U x) s (kernelClass U m) :=
  ⟨m, e, rfl⟩

lemma arrow (s : S) {a : I → J} (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B a)
    (i : S → I) :
    HasPureMark (F.markedBimodule i) s (F.pointed (i s)).kernel :=
  ⟨PureMark.ofClass (F.degree_mark (i s)), rfl, kernelClass_halo _ _⟩

lemma unit (X : PointedDGCat S) (s : S) :
    HasPureMark (MarkedBimodule.id X) s (KernelClass.unit (markedCategory X s)) :=
  ⟨PureMark.ofClass (X.dg.one_degree (X.mark s)), rfl, kernelClass_halo _ _⟩

end HasPureMark

/-- `PointedFunctor` given by a `PointedDGCat` morphism. -/
def markedMap (f : X ⟶ Y) (s : S) : PointedFunctor (markedCategory X s) (markedCategory Y s) :=
  .marked _ _ f.map (f.map_mark s)

lemma hasPureMark_markedMap (f : X ⟶ Y) (s : S) :
    HasPureMark f.markedGraph s (markedMap f s).kernel := by
  induction f using PointedDGCat.induction with | @lift D a F =>
    let Y' : PointedDGCat S := ⟨D, a ∘ X.mark⟩
    change HasPureMark (PointedDGCat.ofQuasiFunctor X F).markedGraph s
      (PointedFunctor.marked (markedCategory X s) (markedCategory Y' s) F.markedMap rfl).kernel
    rw [PointedFunctor.marked_arrow]
    exact (HasPureMark.arrow s F X.mark).same (PointedDGCat.markedGraph_ofQuasiFunctor X F).symm

lemma markedMap_iso {f : X ⟶ Y} (h : MarkedDG.DKEquivalence f.map) (s : S) :
    (markedMap f s).IsEquivalence :=
  PointedFunctor.Presents.iso ⟨f.map_mark s, rfl⟩ h

/-- `PointedFunctor` through a common span. -/
def markedMapArc (a : DKSpan X Y) (s : S) :
    PointedFunctor (markedCategory X s) (markedCategory Y s) :=
  (markedMap_iso a.fst_dk s).inv ≫ᵥ markedMap a.snd s

lemma markedMapArc_iso (a : DKSpan X Y) (s : S) : (markedMapArc a s).IsEquivalence :=
  (markedMap_iso a.fst_dk s).iso_inv.compose (markedMap_iso a.snd_dk s)

lemma markedMap_markedMapArc (a : DKSpan X Y) (s : S) :
    markedMap a.fst s ≫ᵥ markedMapArc a s = markedMap a.snd s := by
  rw [markedMapArc, ←PointedFunctor.assoc, (markedMap_iso a.fst_dk s).compose_inv,
      PointedFunctor.unit_compose]

lemma hasPureMark_forward {a : DKSpan X Y} {m : PureEquiv X Y}
    (e : a.Realizes m) (s : S) :
    HasPureMark m.hom s (markedMapArc a s).kernel := by
  obtain ⟨c, k⟩ := HasPureMark.exists_of m.hom_pure s
  have h : (markedMapArc a s).kernel = c := by
    apply (markedMap_iso a.fst_dk s).morita.precancel_kernelClass
    rw [← PointedFunctor.kernel_compose, markedMap_markedMapArc]
    exact (hasPureMark_markedMap ..).eq ((hasPureMark_markedMap ..).comp k) e.commutesOver.symm
  rwa [h]

lemma HasPureMark.bwd {m : PureEquiv X Y} {s : S} {v : PointedFunctor (markedCategory X s)
      (markedCategory Y s)}
    (h : HasPureMark m.hom s v.kernel) (i : v.IsMoritaEquivalence) :
    HasPureMark m.inv s v.rightAdjoint := by
  obtain ⟨c, k⟩ := HasPureMark.exists_of m.inv_pure s
  have e := (h.comp k).eq (HasPureMark.unit ..) m.hom_inv
  rwa [i.precancel_kernelClass (i.kernel_rightAdjoint.trans e.symm)]

end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedBimodule OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG.ShiftedBarComparison

private lemma compositeKernel_eq {S : Type} {W E X Y : PointedDGCat S}
    {w : MarkedBimodule W X.op} {y : MarkedBimodule E Y}
    {p : MarkedBimodule Y X} {r : MarkedBimodule W E.op} {s : S}
    {u v c d}
    (west : HasPureMark w s u)
    (east : HasPureMark y s v)
    (nest : HasPureMark p s c)
    (rest : HasPureMark r s d)
    {n : ℤ} (e : n = 0) (h : ShiftedBarComparison n w y p r) :
    d = u ≫ᶜ c.transpose ≫ᶜ v.transpose := by
  subst n
  exact rest.eq (west.comp (nest.turn.comp east.turn))
    ((MarkedBimodule.shiftQ_zero _).symm.trans h.derivedIso)

private lemma pairedMark_eq {I J K : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    {C : CategoryTheory.BigradedDG.Morita.IndexedCategory K}
    {f : I × J → K} (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor (A ⊠ B) C f)
    {S : Type} (M : CategoryTheory.BigradedDG.Morita.LeftModule C) (i : S → I) (j : S → J)
    (z : ∀ s, M.grassmannH (f (i s, j s)) ())
    {s} {k} (e : f (i s, j s) = k)
    (m : PureMark (M.c k ())) (h : HEq (z s) m.val) :

    let v := PointedFunctor.of ((atObject A (i s)).tensor (atObject B (j s))) (atObject C k) F e
    HasPureMark (pairBimodule F M i j z) s (v.kernel ≫ᶜ kernelClass M m).split := by
  subst k
  dsimp only
  rw [← pairBimodule_eq]
  apply HasPureMark.split
  refine (HasPureMark.arrow s F _).comp ?_
  exact HasPureMark.raw (fun s => f (i s, j s)) (fun _ => ()) M z m (eq_of_heq h).symm

abbrev westCategory (A : MarkedBoundary) (a : A.Label) := atObject A.leftCat (A.leftObj a)

abbrev eastCategory (A : MarkedBoundary) (a : A.Label) := atObject A.rightCat (A.rightObj a)

abbrev pointedAt (A : MarkedBoundary) (a : A.Label) := atObject A.dg (A.modelObj a)

abbrev gluingMap {A B : MarkedBoundary} (D : ShiftedBarComparison.PairRegion A B)
    {a : A.Label} {b : B.Label} {i : D.PairObj} (e : D.meet a b = i) :
    PointedFunctor ((westCategory A a).tensor (eastCategory B b)) (atObject D.cat i) :=
  .of _ _ D.jointFunctor e

structure PointedEquivalence (A : MarkedBoundary) (a : A.Label)
    (x : PointedFunctor (eastCategory A a) (EasternComparison.pointedAt A a)) : Prop where
  iso : x.IsEquivalence
  hasPureMark : HasPureMark A.equiv.hom a x.kernel

abbrev reverseOrientation (A : MarkedBoundary) (a : A.Label) :
    PointedFunctor (westCategory A a) (eastCategory A a).op :=
  A.duality.pointed (A.leftObj a)

namespace PointedEquivalence

variable {A B : MarkedBoundary} {D : ShiftedBarComparison.PairRegion A B} {a : A.Label}
  {b : B.Label}
    {x : PointedFunctor (eastCategory A a) (EasternComparison.pointedAt A a)}
      {y : PointedFunctor (eastCategory B b) (EasternComparison.pointedAt B b)}

lemma east (hx : PointedEquivalence A a x) :
    HasPureMark (A.rightComparison (fun _ => a)) () x.kernel :=
  hx.hasPureMark.reindex (fun _ => a) ()

lemma west (hx : PointedEquivalence A a x) :
    HasPureMark (A.leftComparison (fun _ => a)) () ((reverseOrientation A a).kernel ≫ᶜ
        x.rightAdjoint.transpose) :=
  (HasPureMark.arrow () A.duality (fun _ => A.leftObj a)).comp <|
    ((hx.hasPureMark.bwd hx.iso.morita).reindex (fun _ => a) ()).turn

lemma split_eq (hx : PointedEquivalence A a x) (hy : PointedEquivalence B b y)
    {i : D.PairObj} (e : D.meet a b = i)
    {n : ℤ} (zero : n = 0)
    {P : CategoryTheory.BigradedDG.Morita.Bimodule B.dg A.dg}
      {M : CategoryTheory.BigradedDG.Morita.LeftModule D.cat}
    (t : FiberComparison D n P M)
    (w : PureMark (P.c (B.modelObj b) (A.modelObj a))) (m : PureMark (M.c i ()))
    (h : HEq (t.grassmann a b w.val) m.val) :
    ((gluingMap D e).kernel ≫ᶜ kernelClass M m).split =
      (reverseOrientation A a).kernel ≫ᶜ (y.kernel ≫ᶜ kernelClass P w ≫ᶜ
          x.rightAdjoint).transpose := by
  simp only [KernelClass.transpose_compose]
  rw [KernelClass.assoc x.rightAdjoint.transpose, ← KernelClass.assoc
      (reverseOrientation A a).kernel]
  exact compositeKernel_eq hx.west hy.east
    (HasPureMark.raw (fun _ => B.modelObj b) (fun _ => A.modelObj a) P (fun _ => w.val) w rfl)
    (pairedMark_eq D.jointFunctor M (fun _ => A.leftObj a) (fun _ => B.rightObj b)
      (fun _ => t.grassmann a b w.val) e m h)
    zero (t.comparison (fun _ => a) (fun _ => b) (fun _ => w.val))

end PointedEquivalence

/-! ## Charts from `ComparisonSpan` -/

open Skein.EnhancedSewing Skein.Collar Excision.ChamberSquare

variable {h : PhaseMode} {F : Skein.SpatialAlgebra.GlobalDiagram h}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan F E) {a : BoundaryColor h} (x : MarkedObject E a)

abbrev chart :
    PointedFunctor (markedCategory (MarkedObject.geometricFiber E F a) x)
      (markedCategory (MarkedObject.classFiber E a) x) :=
  markedMapArc (S.comparisonArc a) x

lemma chart_iso : (chart S x).IsEquivalence :=
  markedMapArc_iso ..

lemma chart_hasPureMark : HasPureMark (S.phaseMorphism a).hom x (chart S x).kernel :=
  hasPureMark_forward (S.realizes_phaseMorphism a) x

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

private lemma cancel_isoClass {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : DerivedHom A B) [_root_.CategoryTheory.IsIso f] {g h :
        CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass B C}
    (e : DerivedBimodule.quasiFunctorClass f ≫ₜ g = DerivedBimodule.quasiFunctorClass f ≫ₜ h) : g =
      h := by
  simpa only [←CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc,
      ←DerivedBimodule.quasiFunctorClass_comp, IsIso.inv_hom_id,
      DerivedBimodule.quasiFunctorClass_id,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id_comp]
    using congrArg (DerivedBimodule.quasiFunctorClass (inv f) ≫ₜ ·) e

private lemma cancel_mapBasepointEnd
    {A B C : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (l : DerivedHom A.basepointEnd B.basepointEnd) (r : DerivedHom A.basepointEnd C.basepointEnd)
      (c : DerivedHom B.basepointEnd C.basepointEnd)
    (i : _root_.CategoryTheory.IsIso l) (e : l ≫ c = r)
    {a : PointedFunctor A B} {b : PointedFunctor A C} {v : PointedFunctor B C}
    (h : a ≫ᵥ v = b)
    (ha : DerivedBimodule.quasiFunctorClass l = a.onBasepointEnd)
      (hb : DerivedBimodule.quasiFunctorClass r = b.onBasepointEnd) :
    v.onBasepointEnd = DerivedBimodule.quasiFunctorClass c := by
  apply cancel_isoClass l
  rw [← DerivedBimodule.quasiFunctorClass_comp, e, ha, hb, ← PointedFunctor.onBasepointEnd_compose,
      h]

section
variable {K : Type*} {X Y Z : PointedDGCat K}

private lemma markedMap_mapBasepointEnd
    (f : X.cat ⟶ Y.cat) (w : ∀ s, f.obj (X.mark s) = Y.mark s) (s : K) :
    DerivedBimodule.quasiFunctorClass (mapEnd (pointedMap (pointedCategory X.cat (X.mark s))
          (pointedCategory Y.cat (Y.mark s)) f (w s))) =
      (markedMap (PointedDGCat.strict (X := X) (Y := Y) f w) s).onBasepointEnd := by
  refine (PointedFunctor.algebraClass_endAlg _).trans (congrArg PointedFunctor.onBasepointEnd ?_)
  exact (PointedFunctor.marked_strict (X := markedCategory X s) (Y := markedCategory Y s) f
      (w s)).symm

private lemma span_mapBasepointEnd
    (l : X.cat ⟶ Y.cat) (r : X.cat ⟶ Z.cat)
    (t : ∀ s, l.obj (X.mark s) = Y.mark s)
    (u : ∀ s, r.obj (X.mark s) = Z.mark s) (s : K)
    (v : PointedFunctor (markedCategory Y s) (markedCategory Z s))
    (h : markedMap (PointedDGCat.strict (X := X) (Y := Y) l t) s ≫ᵥ v =
        markedMap (PointedDGCat.strict (X := X) (Y := Z) r u) s)
    (c : DerivedMap (pointedCategory Y.cat (Y.mark s)) (pointedCategory Z.cat (Z.mark s)))
    (i : _root_.CategoryTheory.IsIso (mapEnd (pointedMap (pointedCategory X.cat (X.mark s))
            (pointedCategory Y.cat (Y.mark s)) l (t s))))
    (e : mapEnd (pointedMap (pointedCategory X.cat (X.mark s)) (pointedCategory Y.cat (Y.mark s)) l
          (t s)) ≫ c =
      mapEnd (pointedMap (pointedCategory X.cat (X.mark s)) (pointedCategory Z.cat (Z.mark s)) r (u s))) :
    v.onBasepointEnd = DerivedBimodule.quasiFunctorClass c := by

  exact cancel_mapBasepointEnd (B := markedCategory Y s) (C := markedCategory Z s)
    (A := markedCategory X s)
    (mapEnd (pointedMap (pointedCategory X.cat (X.mark s)) (pointedCategory Y.cat (Y.mark s)) l (t s)))
    (mapEnd (pointedMap (pointedCategory X.cat (X.mark s)) (pointedCategory Z.cat (Z.mark s)) r (u s)))
    c i e h
    (markedMap_mapBasepointEnd (X := X) (Y := Y) l t s)
    (markedMap_mapBasepointEnd (X := X) (Y := Z) r u s)

end

lemma chart_mapBasepointEnd :
    (chart S x).onBasepointEnd =
      DerivedBimodule.quasiFunctorClass (S.pointedSpan x.closedExpression x.wire x.label x.wire_eq
          x.label_eq).hom :=
  span_mapBasepointEnd
    (X := (S.comparisonArc a).apex) (Y := MarkedObject.geometricFiber E F a)
      (Z := MarkedObject.classFiber E a)
    (S.toGeometric a) (S.toClasses a) MarkedObject.wire_eq MarkedObject.label_eq x _
    (markedMap_markedMapArc (S.comparisonArc a) x) _
    (S.coreToGeometricCert x.closedExpression x.wire x.wire_eq).isIso_hom
    (S.glazed ..)

end EasternComparison

end

end OAI.Geometry.ExoticSphere
