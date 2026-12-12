import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.DG.DerivedBimodule.Filtration
import OAI.CategoryTheory.DG.DerivedBimodule.Layers
import OAI.CategoryTheory.DG.DerivedBimodule.Strictification
import OAI.CategoryTheory.FilteredDG.ComparisonData

/-!
Restriction to a chosen column turns a bimodule filtration into a module filtration and identifies
its successive layers.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG BigradedDG.Morita.Pointed

variable {I : Type}

abbrev IndexedDG.Kernel (X : IndexedDG I) := Morita.Bimodule X.dg X.dg

namespace ModuleExtraction

structure IdentityOnObjects (A B : Morita.IndexedCategory I) where
  app : ∀ i j, Hom (A.homComplex i j) (B.homComplex i j)
  comp {i j k} (x y) : app i k ((A.compPair i j k).e x y) =
    (B.compPair i j k).e (app j k x) (app i j y)
  unit (i) : app i i (A.id i) = B.id i

abbrev IdentityOnObjects.toFunctor {A B : Morita.IndexedCategory I} (f : IdentityOnObjects A B) :
    Morita.DGFunctor A B where
  obj := id
  map := f.app
  map_comp := f.comp
  map_unit := f.unit

structure ModuleStructure (A : Morita.IndexedCategory I) (C : I → Cochain) where
  act : ∀ i j, Pairing (A.homComplex i j) (C i) (C j)
  assoc {i j k} (a b x) :
    (act j k).e a ((act i j).e b x) = (act i k).e ((A.compPair i j k).e a b) x
  unit (i x) : (act i i).e (A.id i) x = x

def ModuleStructure.toModule {A : Morita.IndexedCategory I} {C : I → Cochain}
    (r : ModuleStructure A C) :
    Morita.LeftModule A :=
  Morita.Bimodule.fromLeft { C := C, act := r.act, assoc' := @r.assoc } r.unit

abbrev graph {A B : Morita.IndexedCategory I} (f : IdentityOnObjects A B) (v : I) :
    KernelClass (atObject A v) (atObject B v) :=
  ((Morita.toQuasiFunctor f.toFunctor).pointed v).kernel

end ModuleExtraction

open ModuleExtraction in
structure ModuleExtraction (I : Type) where
  chosen : I
  baseDG : IndexedDG I → Morita.IndexedCategory I
  strict : ∀ {X Y : IndexedDG I}, (X ⟶ Y) → IdentityOnObjects (baseDG X) (baseDG Y)
  strict_id (X) (i j a) : (strict (𝟙 X)).app i j a = a
  moduleStructure : ∀ (X : IndexedDG I) (M : X.Kernel), ModuleStructure (baseDG X) (fun i => M.c i chosen)
  linear {X Y : IndexedDG I} (f : X ⟶ Y) {M : X.Kernel} {N : Y.Kernel}
      (p : DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat f) (IndexedDG.atMarkedSubcat f) M N) (i j a x) :
      p.app j chosen (((moduleStructure X M).act i j).e a x) =
        ((moduleStructure Y N).act i j).e ((strict f).app i j a) (p.app i chosen x)
  mapClass : ∀ {X Y : IndexedDG I}, DerivedHom X Y → KernelClass (atObject (baseDG X) chosen) (atObject (baseDG Y) chosen)
  mapClass_ho {X Y} (f : X ⟶ Y) : mapClass (ho f) = graph (strict f) chosen
  mapClass_id (X) : mapClass (𝟙 (Ho.of X)) = KernelClass.unit _
  mapClass_comp {X Y Z} (f : DerivedHom X Y) (g : DerivedHom Y Z) : mapClass (f ≫ g) = mapClass f ≫ᶜ mapClass g

namespace ModuleExtraction

variable (s : ModuleExtraction I) {X Y : IndexedDG I}

def toModule (X : IndexedDG I) (M : X.Kernel) := (s.moduleStructure X M).toModule

def mapOver (f : X ⟶ Y) {M : X.Kernel} {N : Y.Kernel}
    (p : DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat f) (IndexedDG.atMarkedSubcat f) M
        N) :
    DerivedBimodule.BimoduleMapOver (s.strict f).toFunctor (.id _) (s.toModule X M)
      (s.toModule Y N) where
  app i _ := p.app i s.chosen
  left a x := s.linear f p _ _ a x
  right {i _ _} x a := (p.app i s.chosen).map_smul x (a : ℂ)

def mapModule (X : IndexedDG I) {M N : X.Kernel} (p : M ⟶ N) :
    s.toModule X M ⟶ s.toModule X N :=
  DerivedBimodule.BimoduleMapOver.cut
    { app := fun i _ => p.app i s.chosen
      left := fun {i j _} a x =>
        (s.linear (𝟙 X) (DerivedBimodule.BimoduleMapOver.pure p) i j a x).trans (by rw [s.strict_id]; rfl)
      right := fun {i _ _} x a => (p.app i s.chosen).map_smul x (a : ℂ) }

def bimoduleFiltration (X : IndexedDG I) {M : X.Kernel} (p : DerivedBimodule.Filtration M) :
    DerivedBimodule.Filtration (s.toModule X M) where
  stage n := s.toModule X (p.stage n)
  layerSucc n := s.toModule X (p.layerSucc n)
  step n := s.mapModule X (p.step n)
  quotientMap n := s.mapModule X (p.quotientMap n)
  inclusion n := s.mapModule X (p.inclusion n)
  comm n := Morita.Bimodule.app_ext fun i _ x =>
    congrArg (fun f => f.app i s.chosen x) (p.comm n)
  exhaustiveEmbeddings i _ := p.exhaustiveEmbeddings i s.chosen
  shortExact n i _ := p.shortExact n i s.chosen

abbrev pointedBase (X : IndexedDG I) := atObject (s.baseDG X) s.chosen

def moduleClass (X : IndexedDG I) (M : X.Kernel) : KernelClass (s.pointedBase X) atObjectUnit :=
  DerivedBimodule.zeroMark (s.toModule X M)

def markedClass (X : IndexedDG I) (M : X.Kernel) {a : M.cohomology s.chosen s.chosen}
    (ha : Morita.Homogeneous 0 a) :
    KernelClass (s.pointedBase X) atObjectUnit :=
  Morita.PointedBimodule.kernelClass ⟨s.toModule X M, a, ha⟩

def identityClass (X : IndexedDG I) : KernelClass (s.pointedBase X) atObjectUnit :=
  s.markedClass X X.dg.diagonal (X.dg.one_degree s.chosen)

lemma markedClass_over (f : X ⟶ Y) {M : X.Kernel} {N : Y.Kernel}
    (p : DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat f) (IndexedDG.atMarkedSubcat f) M
        N) (w : p.Quasi)
    {a : M.cohomology s.chosen s.chosen} (ha : Morita.Homogeneous 0 a)
    {b : N.cohomology s.chosen s.chosen} (hb : Morita.Homogeneous 0 b)
    (e : mapH (p.app _ _) a = b) :
    s.markedClass X M ha = s.mapClass (ho f) ≫ᶜ s.markedClass Y N hb := by
  rw [s.mapClass_ho, graph, markedClass, markedClass, PointedFunctor.kernel_restrict]
  exact KernelClass.eq_of ⟨(s.mapOver f p).toBimoduleHom.toDerivedIso (fun i _ => w i _), e⟩

lemma moduleClass_over (f : X ⟶ Y) {M : X.Kernel} {N : Y.Kernel}
    (p : DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat f) (IndexedDG.atMarkedSubcat f) M
        N) (w : p.Quasi) :
    s.moduleClass X M = s.mapClass (ho f) ≫ᶜ s.moduleClass Y N :=
  s.markedClass_over f p w Morita.Homogeneous.zero Morita.Homogeneous.zero (CochainMap.map_zero _)

abbrev diagonalMap (f : X ⟶ Y) :
    DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat f) (IndexedDG.atMarkedSubcat f)
      X.dg.diagonal Y.dg.diagonal where
  app i j := (IndexedDG.atMarkedSubcat f).map j i
  left a x := (IndexedDG.atMarkedSubcat f).map_comp a x
  right x a := (IndexedDG.atMarkedSubcat f).map_comp x a

lemma identityClass_weakEq (f : X ⟶ Y) (w : WeakEq f) :
    s.identityClass X = s.mapClass (ho f) ≫ᶜ s.identityClass Y :=
  s.markedClass_over f (diagonalMap f) (fun i j => IndexedDG.weakEq.mp w j i) _ _
    ((Y.dg.homComplex _ _).cl_congr ((IndexedDG.atMarkedSubcat f).map_unit s.chosen))

lemma mapClass_transfer {x : KernelClass (s.pointedBase X) atObjectUnit}
    {y : KernelClass (s.pointedBase Y) atObjectUnit}
    (e : Ho.of X ≅ Ho.of Y) (w : x = s.mapClass e.hom ≫ᶜ y) :
    y = s.mapClass e.inv ≫ᶜ x := by
  rw [w, ← KernelClass.assoc, ← s.mapClass_comp, e.inv_hom_id, s.mapClass_id,
      KernelClass.unit_compose]

lemma hasLayers (X : IndexedDG I) {M : X.Kernel} (p : DerivedBimodule.Filtration M) :
    DerivedBimodule.HasLayers (s.moduleClass X M)
      (fun n => s.moduleClass X (p.derivedFiltration.layer n)) :=
  ⟨_,(s.bimoduleFiltration X p).derivedFiltration,rfl,fun | 0 => rfl | _+1 => rfl⟩

lemma isMarkedFiltration (X : IndexedDG I) {M : X.Kernel} (p : DerivedBimodule.Filtration M)
    {a : (p.stage 0).cohomology s.chosen s.chosen} (ha : Morita.Homogeneous 0 a)
    {b : M.cohomology s.chosen s.chosen} (hb : Morita.Homogeneous 0 b)
    (e : mapH ((p.inclusion 0).app _ _) a = b) :
    DerivedBimodule.IsMarkedFiltration (s.markedClass X (p.stage 0) ha) (s.markedClass X M hb)
      (fun n => s.moduleClass X (p.layerSucc n)) :=
  ⟨⟨s.toModule X M, b, hb⟩, (s.bimoduleFiltration X p).derivedFiltration, _, ha, rfl, rfl,
      (Morita.BimoduleMap.toZigzag_h _ _).trans e, fun _ => rfl⟩

end ModuleExtraction

end

/-! ## `Weight` layers as bimodules -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

variable {I : Type} {c d : GradingBounds}

namespace IndexedFiltered
open DG.DGCat.Subcomplexes
open BigradedDG.Subquotient

variable (X Y : IndexedFiltered c I)

private def subBimodule (D : HomSubcategory c) (P : ∀ i j : I, Subcomplex ((fiber i j).obj X))
    (l : ∀ i j k a b, a ∈ (D.part X.filteredCat (X.markedObj j) (X.markedObj k)).σ → b ∈ (P i j).σ →
      ((total.obj X).dg.compPair i j k).e a b ∈ (P i k).σ)
    (r : ∀ i j k a b, a ∈ (P j k).σ → b ∈ (D.part X.filteredCat (X.markedObj i) (X.markedObj j)).σ →
      ((total.obj X).dg.compPair i j k).e a b ∈ (P i k).σ) :
    ((subcategoryFunctor D).obj X).Kernel where
  underlying := {
    C := fun i j => (P i j).S
    leftAct := fun i j k => subpair _ _ _ _ (l i j k)
    rightAct := fun i j k => subpair _ _ _ _ (r i j k)
    assocLeft := @fun i _ _ _ x y z => Subtype.ext
      ((total.obj X).dg.assoc (i := i) x.val y.val z.val)
    assocRight := fun _ x y z => Subtype.ext
      ((total.obj X).dg.assoc x.val y.val z.val)

    assoc' := fun x y z => Subtype.ext
      ((total.obj X).dg.assoc x.val y.val z.val).symm
  }
  unital := {
    a := fun _ _ x => Subtype.ext ((total.obj X).dg.comp_id _ _ x.val)
    b := fun _ _ x => Subtype.ext ((total.obj X).dg.id_comp _ _ x.val)
  }

def weightBimodule (w : Weight) : (weightZero.obj X).Kernel :=
  subBimodule X (HomSubcategory.weightZero c) (fun i j => (X.filtration i j).weight w)
    (fun _ _ _ a b ha hb => by
      have h := X.filteredCat.comp_eigenspace (x := a) (y := b) (u := 0) (v := w) ha hb
      rw [zero_add] at h
      exact h)
    (fun _ _ _ a b ha hb =>
      X.filteredCat.comp_eigenspace (x := a) (y := b) (u := w) (v := 0) ha hb)

def stageBimodule (n : ℕ) (w : Weight) : (zeroPiece.obj X).Kernel :=
  subBimodule X (HomSubcategory.zeroPiece c) (fun i j => (X.filtration i j).piece n w)
    (fun _ _ _ a b ha hb => by
      have h := X.filteredCat.comp_eigenspace (x := a) (y := b) (u := 0) (v := w) ha.2 hb.2
      have k := X.filteredCat.comp_mem (x := a) (y := b) (m := 0) (n := n) ha.1 hb.1
      rw [zero_add] at h k
      exact ⟨k, h⟩)
    (fun _ _ _ a b ha hb =>
      ⟨X.filteredCat.comp_mem (x := a) (y := b) (m := n) (n := 0) ha.1 hb.1,
       X.filteredCat.comp_eigenspace (x := a) (y := b) (u := w) (v := 0) ha.2 hb.2⟩)

def weightBimoduleMap {X Y : IndexedFiltered c I} (f : X ⟶ Y) (w : Weight) :
    DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat (weightZero.map f))
      (IndexedDG.atMarkedSubcat (weightZero.map f))
      (X.weightBimodule w) (Y.weightBimodule w) where
  app i j := (weight j i w).map f
  left a x := by
    change _ = Pairing.e _ ((IndexedDG.fiber _ _).map (weightZero.map f) a) _
    rw [weightZero_map]
    exact Subtype.ext ((IndexedDG.atMarkedSubcat (total.map f)).map_comp a.val x.val)
  right x a := by
    change _ = Pairing.e _ _ ((IndexedDG.fiber _ _).map (weightZero.map f) a)
    rw [weightZero_map]
    exact Subtype.ext ((IndexedDG.atMarkedSubcat (total.map f)).map_comp x.val a.val)

def stepMap {X Y : IndexedFiltered c I} (f : X ⟶ Y) (n : ℕ) (w : Weight) :
    DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat (zeroPiece.map f))
      (IndexedDG.atMarkedSubcat (zeroPiece.map f))
      (X.stageBimodule n w) (Y.stageBimodule n w) where
  app i j := (piece j i n w).map f
  left a x := by
    change _ = Pairing.e _ ((IndexedDG.fiber _ _).map (zeroPiece.map f) a) _
    rw [zeroPiece_map]
    exact Subtype.ext ((IndexedDG.atMarkedSubcat (total.map f)).map_comp a.val x.val)
  right x a := by
    change _ = Pairing.e _ _ ((IndexedDG.fiber _ _).map (zeroPiece.map f) a)
    rw [zeroPiece_map]
    exact Subtype.ext ((IndexedDG.atMarkedSubcat (total.map f)).map_comp x.val a.val)

end IndexedFiltered

open IndexedFiltered

structure WeightProgression (c d : GradingBounds) where
  slope : Weight
  mask : FilteredCat.ShiftAllowed c d slope
  source : Weight
  step : ℕ → Weight
  add (n) : source + n • slope = step n
  surj : ∀ {V : Cochain} (P : WeightFiltration V) (_ : P.Fits c) (n),
    Function.Surjective (P.leadPiece slope n source (add n))

namespace WeightProgression

def first : WeightProgression .filtered .graded where
  slope := (1, 0)
  mask := firstShift
  source := 0
  step n := (n, 0)
  add n := Prod.ext (by simp) (by simp)
  surj P m _ := P.surjective_firstLeadPiece m _

def second (p : ℕ) : WeightProgression .gradedFiltered .bigraded where
  slope := (0, 1)
  mask := secondShift
  source := (p, 0)
  step n := (p, n)
  add n := Prod.ext (by simp) (by simp)
  surj P m _ := P.surjective_secondLeadPiece m _

variable (s : WeightProgression c d) (X : IndexedFiltered c I)

abbrev grade := grading (I := I) c d s.slope s.mask

abbrev leadZero : zeroPiece.obj X ⟶ weightZero.obj (s.grade.obj X) :=
  (IndexedFiltered.leadZero s.mask).app X

abbrev full : (zeroPiece.obj X).Kernel :=
  (X.weightBimodule s.source).res (IndexedDG.atMarkedSubcat (inclStageZero.app X))
    (IndexedDG.atMarkedSubcat (inclStageZero.app X))

abbrev layer (n : ℕ) : (zeroPiece.obj X).Kernel :=
  ((s.grade.obj X).weightBimodule (s.step n)).res
    (IndexedDG.atMarkedSubcat (s.leadZero X)) (IndexedDG.atMarkedSubcat (s.leadZero X))

abbrev stage (n : ℕ) := X.stageBimodule n s.source

def stageIncl (n : ℕ) : s.stage X n ⟶ s.stage X (n+1) :=
  DerivedBimodule.BimoduleMapOver.cut
    { app := fun i j => DGCat.Subcomplexes.submap _ _ (𝟙 _) fun _ h =>
        ⟨(X.filtration j i).F_mono (Nat.le_succ n) h.1, h.2⟩
      left := fun _ _ => rfl
      right := fun _ _ => rfl }

def toTotal (n : ℕ) : s.stage X n ⟶ s.full X :=
  DerivedBimodule.BimoduleMapOver.cut
    { app := fun i j => (X.filtration j i).inclStageZero n s.source
      left := fun _ _ => rfl
      right := fun _ _ => rfl }

def lead (n : ℕ) : s.stage X n ⟶ s.layer X n :=
  DerivedBimodule.BimoduleMapOver.cut
    { app := fun i j => (X.filtration j i).leadPiece s.slope n s.source (s.add n)
      left := fun {_ k j} a x => Subtype.ext
        ((FilteredCat.Grade.comp_leadingTerm X.filteredCat _ _ _ 0 n a.val x.val a.property.1
              x.property.1).trans
          ((X.filtration j k).leadingTerm_congr (zero_add _) rfl _ _)).symm
      right := fun x a => Subtype.ext
        (FilteredCat.Grade.comp_leadingTerm X.filteredCat _ _ _ n 0 x.val a.val x.property.1 a.property.1).symm }

lemma exhaustiveEmbeddings (i j) :
    DerivedBimodule.ExhaustiveEmbeddings (fun n => (s.toTotal X n).app i j) where
  injective n := fun _ _ e => Subtype.ext (congrArg (fun z => z.val) e)
  cover y := by
    obtain ⟨n, h⟩ := (X.filtration j i).exhaustive y.val
    exact ⟨n, fun m l => ⟨⟨y.val, (X.filtration j i).F_mono l h, y.property⟩, rfl⟩⟩

lemma shortExact (n i j) :
    DerivedBimodule.ShortExact ((s.stageIncl X n).app i j) ((s.lead X (n+1)).app i j) where
  injective := fun _ _ e => Subtype.ext (congrArg (fun z => z.val) e)
  surjective := s.surj (X.filtration j i) (X.filteredCat.fits _ _) (n+1)
  zero x := ((X.filtration j i).leadPiece_ker (s.add _) _).mpr x.property.1
  exact {y} h := ⟨⟨y.val, ((X.filtration j i).leadPiece_ker (s.add _) y).mp h, y.property.2⟩, rfl⟩

lemma iso_lead (i j) : IsIso (X := (s.stage X 0).c i j) ((s.lead X 0).app i j) := by
  rw [Chains.iso_iff]
  exact ⟨(injective_iff_map_eq_zero _).mpr fun x h =>
    Subtype.ext (((X.filtration j i).leadPiece_ker (s.add 0) x).mp h),
    s.surj (X.filtration j i) (X.filteredCat.fits _ _) 0⟩

def bimoduleFiltration : DerivedBimodule.Filtration (s.full X) where
  stage := s.stage X
  layerSucc n := s.layer X (n+1)
  step := s.stageIncl X
  quotientMap n := s.lead X (n+1)
  inclusion := s.toTotal X
  comm _ := rfl
  exhaustiveEmbeddings := s.exhaustiveEmbeddings X
  shortExact := s.shortExact X

abbrev zeroIncl (X : IndexedFiltered .filtered I) :=
  (subcategoryIncl (HomSubcategory.zeroPiece _)).app X

abbrev diagonalMap (X : IndexedFiltered .filtered I) :
    DerivedBimodule.BimoduleMapOver (IndexedDG.atMarkedSubcat (zeroIncl X))
      (IndexedDG.atMarkedSubcat (zeroIncl X))
      (first.full X) (total.obj X).dg.diagonal where
  app i j := ((X.filtration j i).weight 0).inclusion
  left _ _ := rfl
  right _ _ := rfl

lemma iso_diagonalMap (X : IndexedFiltered .filtered I) (i j) :
    IsIso (X := (first.full X).c i j) ((diagonalMap X).app i j) := by
  rw [Chains.iso_iff]
  exact ⟨fun _ _ => Subtype.ext, fun x =>
    ⟨⟨x, (X.filtration j i).zero_weight_filtered (X.filteredCat.fits _ _) x⟩, rfl⟩⟩

end WeightProgression

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace ModuleExtraction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG BigradedDG.Morita.Pointed
  IndexedFiltered

variable {I : Type} {c d : GradingBounds} (s : ModuleExtraction I)

def weightClass (X : IndexedFiltered c I) (w : Weight) :=
  s.moduleClass (IndexedFiltered.weightZero.obj X) (X.weightBimodule w)

lemma weightClass_iso [DerivedBimodule.HasCofModel (IndexedFiltered c I)]
    {X Y : IndexedFiltered c I}
    (e : Ho.of X ≅ Ho.of Y) (w : Weight) :
    s.weightClass X w = s.mapClass (homotopical_weightZero.map e.hom) ≫ᶜ s.weightClass Y w := by
  induction e using DerivedBimodule.iso_induct with
  | arr hw =>
    rw [WeakEq.isoHo_hom, Homotopical.map_ho]
    exact s.moduleClass_over _ (weightBimoduleMap _ w) (fun i j => homotopical_weight j i w hw)
  | symm f h => exact s.mapClass_transfer (homotopical_weightZero.lift.mapIso f) h
  | comp f g h k => rw [Iso.trans_hom,Homotopical.map_comp,s.mapClass_comp,KernelClass.assoc,← k,← h]

lemma identityClass_weightZero_iso [DerivedBimodule.HasCofModel (IndexedFiltered c I)]
    {X Y : IndexedFiltered c I}
    (e : Ho.of X ≅ Ho.of Y) :
    s.identityClass (IndexedFiltered.weightZero.obj X) = s.mapClass
      (homotopical_weightZero.map e.hom) ≫ᶜ s.identityClass (IndexedFiltered.weightZero.obj Y) := by
  induction e using DerivedBimodule.iso_induct with
  | arr hw =>
    rw [WeakEq.isoHo_hom, Homotopical.map_ho]
    exact s.identityClass_weakEq _ (homotopical_weightZero hw)
  | symm f h => exact s.mapClass_transfer (homotopical_weightZero.lift.mapIso f) h
  | comp f g h k => rw [Iso.trans_hom,Homotopical.map_comp,s.mapClass_comp,KernelClass.assoc,← k,← h]

section Flow
variable (t : WeightProgression c d) (X : IndexedFiltered c I)

lemma moduleClass_full :
    s.moduleClass (zeroPiece.obj X) (t.full X) =
      s.mapClass (ho (inclStageZero.app X)) ≫ᶜ s.weightClass X t.source :=
  s.moduleClass_over _ (DerivedBimodule.BimoduleMapOver.res (X.weightBimodule _) _ _)
    (Morita.BimoduleMap.quasiIso_id _)

lemma moduleClass_layer (n) :
    s.moduleClass (zeroPiece.obj X) (t.layer X n) =
      s.mapClass (ho (t.leadZero X)) ≫ᶜ s.weightClass (t.grade.obj X) (t.step n) :=
  s.moduleClass_over _ (DerivedBimodule.BimoduleMapOver.res ((t.grade.obj X).weightBimodule _) _ _)
    (Morita.BimoduleMap.quasiIso_id _)

lemma moduleClass_stage :
    s.moduleClass (zeroPiece.obj X) (t.stage X 0) = s.moduleClass (zeroPiece.obj X)
      (t.layer X 0) := by
  have q : (DerivedBimodule.BimoduleMapOver.pure (t.lead X 0)).Quasi := fun i j =>
    @WeakEq.iso _ _ _ _ _ _ (t.iso_lead X i j)
  exact (s.moduleClass_over (𝟙 _) (DerivedBimodule.BimoduleMapOver.pure (t.lead X 0)) q).trans
    (by rw [ho_id, s.mapClass_id, KernelClass.unit_compose])

lemma hasLayers_weightProgression :
    DerivedBimodule.HasLayers (s.mapClass (ho (inclStageZero.app X)) ≫ᶜ s.weightClass X t.source)
      (fun n => s.mapClass (ho (t.leadZero X)) ≫ᶜ s.weightClass (t.grade.obj X) (t.step n)) := by
  rw [← s.moduleClass_full]
  refine (congrArg (DerivedBimodule.HasLayers _) ?_).mp (s.hasLayers _ (t.bimoduleFiltration X))
  exact funext fun
  | 0 => (s.moduleClass_stage t X).trans (s.moduleClass_layer ..)
  | n+1 => s.moduleClass_layer ..

end Flow

lemma isMarkedFiltration_weightProgression (X : IndexedFiltered .filtered I) :
    DerivedBimodule.IsMarkedFiltration (s.identityClass (zeroPiece.obj X))
      (s.mapClass (ho (WeightProgression.zeroIncl X)) ≫ᶜ s.identityClass (total.obj X))
      (fun n => s.mapClass (ho (WeightProgression.first.leadZero X)) ≫ᶜ s.weightClass (firstGr.obj X) (n+1,0)) := by
  have cap := s.markedClass_over _ (WeightProgression.diagonalMap X)
    (fun i j => @WeakEq.iso _ _ _ _ _ _ (WeightProgression.iso_diagonalMap X i j))
    ((IndexedFiltered.weightZero.obj X).dg.one_degree s.chosen) ((total.obj X).dg.one_degree s.chosen) rfl
  change _ = _ ≫ᶜ s.identityClass _ at cap
  rw [← cap]
  have wages : (fun n => s.mapClass (ho (WeightProgression.first.leadZero X)) ≫ᶜ s.weightClass (firstGr.obj X) (n+1,0))
      = fun n => s.moduleClass (zeroPiece.obj X) (WeightProgression.first.layer X (n+1)) :=
    funext fun _ => (s.moduleClass_layer ..).symm
  rw [wages]
  exact s.isMarkedFiltration _ (WeightProgression.first.bimoduleFiltration X) ((zeroPiece.obj X).dg.one_degree s.chosen)
    ((IndexedFiltered.weightZero.obj X).dg.one_degree s.chosen) rfl

variable [DerivedBimodule.HasCofModel (IndexedFiltered .graded I)] (R : ComparisonData I)

lemma identityClass_zeroPieceIso :
    s.identityClass (IndexedFiltered.weightZero.obj R.secondGraded) =
      s.mapClass R.zeroPieceIso.hom ≫ᶜ s.identityClass (zeroPiece.obj R.first) := by
  rw [ComparisonData.zeroPieceIso]
  simp only [Iso.trans_hom, Iso.symm_hom, s.mapClass_comp, KernelClass.assoc]
  rw [← s.mapClass_transfer R.firstLead
    (s.identityClass_weakEq _ (@WeakEq.iso _ _ _ _ _ _ (iso_leadZero firstShift (by decide) R.first)))]
  rw [← s.mapClass_transfer (homotopical_weightZero.lift.mapIso R.firstComparison)
      (s.identityClass_weightZero_iso R.firstComparison)]
  erw [← s.identityClass_weakEq _ R.grVerticallyAcyclic.weakEq_inclStageZero]
  exact s.mapClass_transfer R.secondLead
    (s.identityClass_weakEq _ (@WeakEq.iso _ _ _ _ _ _ (iso_leadZero secondShift (by decide) R.second)))

lemma moduleClass_zeroPieceIso (w : Weight) :
    s.mapClass R.zeroPieceIso.hom ≫ᶜ (s.mapClass R.firstLead.hom ≫ᶜ s.weightClass (firstGr.obj R.first) w) =
      s.mapClass R.secondLead.inv ≫ᶜ (s.mapClass (ho (inclStageZero.app R.second)) ≫ᶜ s.weightClass
          R.second w) := by
  rw [ComparisonData.zeroPieceIso]
  simp only [Iso.trans_hom, Iso.symm_hom, s.mapClass_comp, KernelClass.assoc]
  rw [← KernelClass.assoc (s.mapClass R.firstLead.inv), ← s.mapClass_comp, R.firstLead.inv_hom_id,
    s.mapClass_id, KernelClass.unit_compose, ← s.mapClass_transfer (homotopical_weightZero.lift.mapIso R.firstComparison) (s.weightClass_iso R.firstComparison w)]
  rfl

lemma hasRefinement :
    DerivedBimodule.HasRefinement (s.identityClass (IndexedFiltered.weightZero.obj R.secondGraded))
      (s.mapClass R.compare ≫ᶜ s.identityClass (total.obj R.first))
      (fun n d => s.weightClass R.secondGraded (n+1, d)) := by
  rw [s.identityClass_zeroPieceIso R, ComparisonData.compare, s.mapClass_comp, KernelClass.assoc]
  refine ⟨_,(s.isMarkedFiltration_weightProgression R.first).prepend _,fun n => ?_⟩
  erw [s.moduleClass_zeroPieceIso R]
  have h : DerivedBimodule.HasLayers
      (s.mapClass (ho (inclStageZero.app R.second)) ≫ᶜ s.weightClass R.second (n+1, 0))
      (fun d => s.mapClass R.secondLead.hom ≫ᶜ s.weightClass R.secondGraded (n+1, d)) :=
    s.hasLayers_weightProgression (WeightProgression.second (n+1)) R.second
  simpa only [← KernelClass.assoc, ← s.mapClass_comp, R.secondLead.inv_hom_id, s.mapClass_id,
      KernelClass.unit_compose] using
    h.prepend (s.mapClass R.secondLead.inv)

end ModuleExtraction
end

end OAI.CategoryTheory.FilteredDG
