import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.IsoPath
import OAI.CategoryTheory.DG.PointwiseSplitExtension
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel
import OAI.RepresentationTheory.Graded.MatrixKernel

/-!
Lifted scalar matrix actions and a pushout along the degree-zero inclusion produce a positive model
of the disk diagram.
-/

/-! Pushouts along scalar equivalences. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization.ScalarPushout
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.DG.Truncation.IsoPath
open Function (Bijective)
open _root_.CategoryTheory.Limits

variable {A B C D : DGCat}

lemma full {i : A ⟶ B} (a : zeroCone.Supported A) (b : zeroCone.Supported B) (w : WeakEq i) :
    RepresentationTheory.Graded.FullyFaithfulOnChains i := by
  intro x y
  have s := (A.homComplex x y).toCohomology_bijective a.differential_eq_zero
  have t := (B.homComplex (i.obj x) (i.obj y)).toCohomology_bijective b.differential_eq_zero
  apply (t.of_comp_iff' _).mp
  exact ((quasi_iff_total _).mp (w.1 x y)).comp s

lemma strict {x y : B.Obj} (e : B.bundled.Iso x y) :
    Nonempty (StrictIso (Truncation.zeroCohomology.obj B) x y) :=
  ⟨⟨Truncation.ZeroCohomology.projectionH B e.val, Truncation.ZeroCohomology.projectionH B e.inv,
        (Truncation.ZeroCohomology.point_zeroCohomology _).zeroCone _,
    (Truncation.ZeroCohomology.point_zeroCohomology _).zeroCone _,
      (Truncation.ZeroCohomology.point_zeroCohomology _).differential_eq_zero _,
      (Truncation.ZeroCohomology.point_zeroCohomology _).differential_eq_zero _,
    (Truncation.ZeroCohomology.projectionH_mul ..).symm.trans
      ((congrArg _ e.inverse_laws.1).trans Truncation.ZeroCohomology.projectionH_one),
    (Truncation.ZeroCohomology.projectionH_mul ..).symm.trans ((congrArg _ e.inverse_laws.2).trans Truncation.ZeroCohomology.projectionH_one)⟩⟩

lemma lexNonnegative_of_zero (a : zeroCone.Supported A) : lexNonnegative.Supported A :=
  a.mono fun _ (e : _ = 0) => e ▸ lexNonnegative.zero

lemma cobase {i : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D} {p : C ⟶ D}
    (sq : IsPushout i f g p) (a : zeroCone.Supported A) (b : zeroCone.Supported B)
    (wi : WeakEq i) (l : Bijective f.obj) (h : evenDiagonalCone.Supported C) :
    WeakEq p ∧ Bijective g.obj ∧ evenDiagonalCone.Supported D := by
  choose t e using wi.2
  let k (x) :=
    (strict (e x).some.symm).some.map (Truncation.ZeroCohomology.inclusion
        (lexNonnegative_of_zero b))
  obtain ⟨q⟩ := extend sq l (sectioning (full a b wi) t k).some
  refine ⟨q.we, ?_, ?_⟩
  · have iso : IsIso (DGCat.objs.map f) := (isIso_iff_bijective _).mpr l
    exact (isIso_iff_bijective _).mp ((sq.map DGCat.objs).flip.isIso_inr_of_isIso iso)
  · intro x y d u m n
    exact h _ _ ((q.j.map x y).preservesDegree m) fun e => n (q.injective x y (e.trans
      (map_zero (RepresentationTheory.Graded.chainMap (q.j.map ..))).symm))

lemma fullyFaithfulAtZero_inclusion (h : lexNonnegative.Supported A) :
    Truncation.FullyFaithfulAtZero (Truncation.ZeroCohomology.inclusion h) := by
  intro x y
  constructor
  · intro a b e
    exact Subtype.ext ((Truncation.ZeroCohomology.onClasses_inclusion h _).symm.trans
      ((congrArg _ (congrArg Subtype.val e)).trans (Truncation.ZeroCohomology.onClasses_inclusion h _)))
  · intro y
    exact ⟨⟨_, Truncation.ZeroCohomology.onClasses_gr y.val⟩,
        Subtype.ext (Truncation.ZeroCohomology.inclusion_onClasses h y.property)⟩

lemma representative_inj {x y : A.Obj} :
    Function.Injective (Truncation.ZeroCohomology.representative (a := x) (b := y)) := by
  intro u v e
  rw [← (Truncation.ZeroCohomology.representative_representsAtZero u).eq,
      ← (Truncation.ZeroCohomology.representative_representsAtZero v).eq]
  exact congrArg _ (Cochain.cl_congr _ e)

lemma representative_bij (a : zeroCone.Supported A) :
    RepresentationTheory.Graded.FullyFaithfulOnChains (Truncation.ZeroCohomology.inclusion
        (lexNonnegative_of_zero a)) :=
  fun _ _ => ⟨representative_inj, fun u =>
    ⟨_, (Truncation.ZeroCohomology.representative_representsAtZero (A := A) _).unique (lexNonnegative_of_zero a) ⟨a.zeroCone u, a.differential_eq_zero u, rfl⟩⟩⟩

lemma monic (a : lexNonnegative.Supported A) : Mono (Truncation.ZeroCohomology.inclusion a) := by
  constructor
  intro B f g e
  have u x : f.obj x = g.obj x := DGCat.obj_congr e x
  refine DGCat.hom_ext u fun x y => CochainMap.eq_of_apply_eq fun m => representative_inj ?_
  exact (DGCat.on_comp_map f (Truncation.ZeroCohomology.inclusion a) (u x) (u y) rfl rfl m).trans
    (congrArg (fun l => RepresentationTheory.Graded.chainMap l m) (DGCat.on_congr e _ _ rfl rfl))

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {X Y : SplitDiagram J DGCat}

lemma mono (h : Truncation.StrictlySupported X) :
    Mono (Truncation.ZeroCohomologyDiagram.inclusion h) := by
  constructor
  intro Y f g e
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  have := monic (h x)
  exact (cancel_mono (Truncation.ZeroCohomology.inclusion (h x))).mp (congrArg (·.app x) e)

lemma inclusion_iso (h : ∀ x, zeroCone.Supported (X.obj x)) :
    IsIso (Truncation.ZeroCohomologyDiagram.inclusion (fun x => lexNonnegative_of_zero (h x))) := by
  refine @SplitDiagram.iso_of_iso_apps _ _ _ _ _ _ _ _ _ _ fun x =>
    iso (representative_bij (h x)) Function.bijective_id

lemma inclusion_we (h : Truncation.StrictlySupported X) :
    WeakEq (Truncation.zeroCohomologyDiagram.map (Truncation.ZeroCohomologyDiagram.inclusion
          h)) := by
  have := mono h
  have e := (cancel_mono (Truncation.ZeroCohomologyDiagram.inclusion h)).mp
    (Truncation.ZeroCohomologyDiagram.natural (Truncation.ZeroCohomologyDiagram.inclusion h) (fun _ => lexNonnegative_of_zero (Truncation.ZeroCohomology.point_zeroCohomology _)) h)
  rw [← e]
  have :=
    inclusion_iso (X := Truncation.zeroCohomologyDiagram.obj X)
      (fun _ => Truncation.ZeroCohomology.point_zeroCohomology _)
  exact WeakEq.iso _

lemma zeroProjection_iso {f : X ⟶ Y} (w : WeakEq (Truncation.zeroCohomologyDiagram.map f))
    (h : ∀ x, Bijective (f.app x).obj) :
    IsIso (Truncation.zeroCohomologyDiagram.map f) := by
  refine @SplitDiagram.iso_of_iso_apps _ _ _ _ _ _ _ _ _ _ fun x =>
    iso (full (Truncation.ZeroCohomology.point_zeroCohomology _) (Truncation.ZeroCohomology.point_zeroCohomology _) (w x)) (h x)

lemma app_push {V Z : SplitDiagram J DGCat}
    {i : V ⟶ X} {j : V ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (sq : IsPushout i j a b) (x : J) :
    IsPushout (i.app x) (j.app x) (a.app x) (b.app x) :=
  sq.map (SplitDiagram.forget J DGCat ⋙ (evaluation ..).obj ⟨x⟩)

end JetRealization.ScalarPushout

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization.PositiveReplacement
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
open Holonomy OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords

local notation "L" => (ReflectionContexts diskReflections)
local notation "Dpal" => (diskMatrixLabels L)

open _root_.CategoryTheory.Limits TransportEquivalence ScalarPushout
open Function (Bijective)

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
    {P : DiskOperations L}
variable {X Y Z : SplitDiagram L DGCat}

local notation "milk" => (RepresentationTheory.Graded.MatrixLabels.scalarDiagram (diskMatrixLabels L))
local notation "aim" => (fun x => lexNonnegative_of_zero (RepresentationTheory.Graded.MatrixLabels.concentrated (diskMatrixLabels L) x))

lemma scalarProjection_of_pushout (p : ScalarDiagram) (h : Truncation.StrictlySupported p.relabeled)
    (u : Truncation.StrictlySupported Z) (g : Z ⟶ p.relabeled) (w : WeakEq g)
    (c : Truncation.zeroCohomologyDiagram.obj Z ⟶ milk) (wc : WeakEq c)
    (eqn : c ≫ p.scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion u ≫ g) :
    ∃ a : Truncation.zeroCohomologyDiagram.obj p.relabeled ⟶ milk, IsIso a ∧ a ≫ p.scalarInclusion =
      Truncation.ZeroCohomologyDiagram.inclusion h ∧ Truncation.zeroCohomologyDiagram.map g ≫ a =
      c := by
  have wc' := Truncation.ZeroCohomologyDiagram.we wc (fun x => (aim x).cohomologicallySupported)
  have wa : WeakEq (Truncation.zeroCohomologyDiagram.map p.scalarInclusion) := by
    rw [← wc'.right, ← Truncation.zeroCohomologyDiagram.map_comp, eqn,
        Truncation.zeroCohomologyDiagram.map_comp]
    exact (inclusion_we u).comp (Truncation.ZeroCohomologyDiagram.we w
        (fun x => (h x).cohomologicallySupported))
  have iso := zeroProjection_iso wa (fun _ => Function.bijective_id)
  let a :=
    inv (Truncation.zeroCohomologyDiagram.map p.scalarInclusion) ≫
      Truncation.ZeroCohomologyDiagram.inclusion aim
  have := inclusion_iso (diskMatrixLabels L).concentrated
  have e : a ≫ p.scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion h := by
    unfold a
    rw [assoc, Truncation.ZeroCohomologyDiagram.natural p.scalarInclusion aim h,
        IsIso.inv_hom_id_assoc]

  have : IsIso a := by unfold a; infer_instance
  have := mono h
  have : Mono p.scalarInclusion := by
    rw [← IsIso.inv_hom_id_assoc a p.scalarInclusion, e]
    infer_instance
  refine ⟨a, inferInstance, e, (cancel_mono p.scalarInclusion).mp ?_⟩
  rw [assoc, e, eqn, Truncation.ZeroCohomologyDiagram.natural g u h]

lemma segal_via {f : X ⟶ Y} (w : WeakEq f) : X.Segal ↔ Y.Segal := by
  have e {x r s} {l : x ⟶ r} {k : x ⟶ s} (c : Cuts l k) :
      WeakEq (Y.split c) ↔ WeakEq (X.split c) := by
    rw [← (w x).right, f.split, ((w r).tensor (w s)).left]
  exact ⟨fun h _ _ _ _ _ c => (e c).mpr (h c), fun h _ _ _ _ _ c => (e c).mp (h c)⟩

lemma exists_positiveModel (F : P.DiskDiagram D Y) (t : InvertsReparametrizations Y)
    (d : JetBounds.LowDiagonals D)
    (p : ScalarDiagram) (here : ∀ x, evenDiagonalCone.Supported (p.relabeled.obj x))
    (a : Truncation.zeroCohomologyDiagram.obj p.relabeled ⟶ milk) (iso : IsIso a)
    (e : a ≫ p.scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion
        (fun x => (here x).lexNonnegative_of_evenDiagonal))
    (f : X ⟶ Y) (cr : SplitDiagram.matchingTrivialFib L DGCat f) (wf : WeakEq f)
    (g : X ⟶ p.relabeled) (wg : WeakEq g)
    (eqn : Truncation.zeroCohomologyDiagram.map f ≫ F.scalarRealization.zeroComparison F.segal =
        Truncation.zeroCohomologyDiagram.map g ≫ a) :
    Nonempty (PositiveModelSpan F) := by
  have y := F.lowerSupport t d
  have b := fun x => forward (wg x) ((y x).back (wf x).1)
  choose v vv using fun x =>
    ((DGCat.trivialFib_iff _).mp (SplitDiagram.matchingTrivialFib_trivialFib_app cr P.one)).1 (F.marks.atWord x)
  have gv (x : PhasedWord) : (g.app P.one).obj (v x) = P.single x := by
    have z :
        Truncation.zeroCohomologyDiagram.map g ≫ Truncation.ZeroCohomologyDiagram.inclusion
          (fun x => (here x).lexNonnegative_of_evenDiagonal) =
        Truncation.zeroCohomologyDiagram.map f ≫ F.scalarRealization.zeroComparison F.segal ≫ p.scalarInclusion := by rw [←e,←assoc,←eqn,assoc]
    exact (congrArg (fun k : Truncation.zeroCohomologyDiagram.obj X ⟶
          p.relabeled => (SplitDiagram.Hom.app k P.one).obj (v x)) z).trans
      ((congrArg F.scalarRealization.label (vv x)).trans (F.preservesLabels.single x))
  obtain ⟨l⟩ := (firstGenerator_strict (wg P.one) _ _ gv).mp
    ((firstGenerator_strict (wf P.one) _ _ vv).mpr (F.firstGenerator_marks d))
  have ps (x) : Truncation.FullyFaithfulAtZero (p.scalarInclusion.app x) := by
    rw [← IsIso.inv_hom_id_assoc a p.scalarInclusion, e]
    exact (Truncation.FullyFaithfulAtZero.of_ff (WeakEq.iso (inv a) x).1).comp
      (fullyFaithfulAtZero_inclusion (here x).lexNonnegative_of_evenDiagonal)
  let pellet : PositiveModel P := {
    toScalarDiagram := p
    segal := (segal_via wg).mp ((segal_via wf).mpr F.segal)
    invertsReparametrizations := (InvertsReparametrizations.iff wg).mp ((InvertsReparametrizations.iff wf).mpr t)
    supported := here
    cohomologicallySupported := fun x => (b x).mono fun _ => And.left
    one := fun x s t _ _ h v n => (b x s t h n).2 v
    zero := ps
    firstGenerator := l
    scalarProjection := a
    scalarProjection_iso := iso
    scalarProjection_inclusion := e }
  exact ⟨⟨lowerSupported y, F.scalarProjection_we t (lowerSupported y), pellet, X, f, g, wf, cr, wg,
        eqn⟩⟩

lemma span_of_pushout (F : P.DiskDiagram D Y) (t : InvertsReparametrizations Y)
    (d : JetBounds.LowDiagonals D)
    (f : X ⟶ Y) (cr : SplitDiagram.matchingTrivialFib L DGCat f) (wf : WeakEq f)
    (here : ∀ x, evenDiagonalCone.Supported (Z.obj x))
    (g : X ⟶ Z) (wg : WeakEq g)
    (c : Truncation.zeroCohomologyDiagram.obj Z ⟶ milk) (wc : WeakEq c)
    (m : Truncation.zeroCohomologyDiagram.map f ≫ F.scalarRealization.zeroComparison F.segal =
        Truncation.zeroCohomologyDiagram.map g ≫ c)
    (p : ScalarDiagram) (b : Z ⟶ p.raw)
    (sq : IsPushout c (Truncation.ZeroCohomologyDiagram.inclusion
          (fun x => (here x).lexNonnegative_of_evenDiagonal)) p.scalarMap b) :
    Nonempty (PositiveModelSpan F) := by
  have step := fun x => cobase (app_push sq x) (Truncation.ZeroCohomology.point_zeroCohomology _)
    ((Dpal).concentrated x) (wc x) Function.bijective_id (here x)
  let u : p.relabeled ⟶ p.raw := p.raw.relabelMap _
  have e : p.scalarInclusion ≫ u = p.scalarMap := SplitDiagram.relabelLift_map ..
  have : IsIso u :=
    @SplitDiagram.iso_of_iso_apps _ _ _ _ _ _ _ _ _ _ fun x =>
      Truncation.IsoPath.iso (fun _ _ => Function.bijective_id) (step x).2.1
  have hx (x) : evenDiagonalCone.Supported (p.relabeled.obj x) := fun s t => (step x).2.2 _ _
  have wb : WeakEq (b ≫ inv u) := WeakEq.comp (fun x => (step x).1) (WeakEq.iso _)
  have eh :
      c ≫ p.scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion
        (fun x => (here x).lexNonnegative_of_evenDiagonal) ≫ b ≫ inv u := by
    rw [← cancel_mono u, assoc, e, assoc, assoc, IsIso.inv_hom_id, comp_id, sq.w]

  obtain ⟨a, i, l, j⟩ :=
    scalarProjection_of_pushout p (fun x => (hx x).lexNonnegative_of_evenDiagonal) _ _ wb _ wc eh
  refine exists_positiveModel F t d p hx a i l f cr wf _ (wg.comp wb) ?_
  rw [Truncation.zeroCohomologyDiagram.map_comp, assoc, j, m]

lemma span_of_equivalence (F : P.DiskDiagram D Y) (t : InvertsReparametrizations Y)
    (d : JetBounds.LowDiagonals D)
    (f : X ⟶ Y) (cr : SplitDiagram.matchingTrivialFib L DGCat f) (wf : WeakEq f)
    (here : ∀ x, evenDiagonalCone.Supported (Z.obj x))
    (g : X ⟶ Z) (wg : WeakEq g) (ob : ∀ x, Bijective (g.app x).obj) :
    Nonempty (PositiveModelSpan F) := by
  have y := lowerSupported (F.lowerSupport t d)
  have sf := Truncation.ZeroCohomologyDiagram.we wf y.cohomologicallySupported
  have sg :=
    Truncation.ZeroCohomologyDiagram.we wg
      (fun x => (here x).lexNonnegative_of_evenDiagonal.cohomologicallySupported)
  have := zeroProjection_iso sg ob
  let c :=
    inv (Truncation.zeroCohomologyDiagram.map g) ≫ Truncation.zeroCohomologyDiagram.map f ≫
      F.scalarRealization.zeroComparison F.segal
  have wc : WeakEq c := (WeakEq.iso _).comp (sf.comp (F.scalarProjection_we t y))
  have sq :=
    IsPushout.of_hasPushout c (Truncation.ZeroCohomologyDiagram.inclusion
        (fun x => (here x).lexNonnegative_of_evenDiagonal))
  exact span_of_pushout F t d f cr wf here g wg c wc (IsIso.hom_inv_id_assoc ..).symm
    ⟨_, _⟩ _ sq

def HasScalarLift : Prop :=
  ∀ (x : L) (A : DGCat) (c : Truncation.zeroCohomology.obj A ⟶ (Dpal).scalarCategory x),
    WeakEq c → Truncation.PositiveRegion.high.HasEdgeLifts A

theorem of_scalarLift (h : HasScalarLift) : PositiveReplacement := by
  intro R b D P Y F t d
  have : PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DGCat) := sifted_tensor ..
  have w := SplitDiagram.weakEq_augmentation Y
  refine span_of_equivalence F t d _ (SplitDiagram.matchingTrivialFib_augmentation _) w
    (Z := evenDiagonalCone.reflectedDiagram _) (fun _ => evenDiagonalCone.supported_reflection _)
    (evenDiagonalCone.projectDiagram _) ?_ (fun _ => Function.bijective_id)
  have y := F.lowerSupport t d
  have wf :=
    (Truncation.ZeroCohomologyDiagram.we w (lowerSupported y).cohomologicallySupported).comp
      (F.scalarProjection_we t (lowerSupported y))
  exact fun x => we_evenDiagonalCone ((SplitDiagram.underlyingCofibrant_replacement _).cofibrant_obj
      x)
    (((y x).back (w x).1).mono fun _ => And.left)
    (h x _ _ (wf x))

end JetRealization.PositiveReplacement

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
open Holonomy OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords

local notation "L" => (ReflectionContexts diskReflections)

open OAI.RepresentationTheory.Graded.MatrixKernel OAI.CategoryTheory.DG.Truncation.PositiveRegion

namespace ScalarAction

open OAI.RepresentationTheory.Algebraic

variable {G : Type} [Group G] {O : CoordinateRing G}
    {A : DGCat} {F : DegreeZeroLift A} {X : A.Obj → RepresentationTheory.Graded.MatrixModule O}

structure Lift (F : DegreeZeroLift A) (X : A.Obj → RepresentationTheory.Graded.MatrixModule O) where
  acts {a b} : ScalarIntertwiner X a b →ₗ[ℂ] A.homComplex a b
  maps_id (a : A.Obj) : acts (identityMatrix X a) = A.unit a
  maps_comp {a b c} (u : ScalarIntertwiner X b c) (v : ScalarIntertwiner X a b) :
    acts (compose u v) = (A.comp a b c).e (acts u) (acts v)
  range {a b} : LinearMap.range (acts (a := a) (b := b)) = F.sub a b
  grade {a b} (u : ScalarIntertwiner X a b) : acts u ∈ (A.homComplex a b).G 0

variable (s : Lift F X)

def Lift.mat : ScalarBimodule X (fun a b => A.homComplex a b) where
  left := (A.comp _ _ _).e ∘ₗ s.acts
  right := (A.comp _ _ _).e.flip ∘ₗ s.acts
  left_identityMatrix x := by simp only [LinearMap.comp_apply,s.maps_id]; exact A.units.after _ _ x
  right_identityMatrix x := by simp only [LinearMap.comp_apply,s.maps_id]; exact A.units.before _ _ x
  left_compose f g x := by simp only [LinearMap.comp_apply,s.maps_comp]; exact (A.assoc' ..).symm
  right_compose f g x := by simp only [LinearMap.comp_apply,s.maps_comp]; exact A.assoc' ..
  left_right f g x := A.assoc' ..

lemma Lift.closed {a b} (u : ScalarIntertwiner X a b) :
    (A.homComplex a b).d (s.acts u) = 0 := by
  apply F.closed; rw [← s.range]; exact ⟨_, rfl⟩

lemma Lift.chainCompatible_actions : s.mat.RespectsComplex (fun a b => (A.homComplex a b).cx) where
  left {a b c} u := by
    change RepresentationTheory.Graded.ChainCompatible _ _ ((A.comp a b c).e (s.acts u))
    constructor
    · intro i x h; simpa using (A.comp a b c).deg (s.grade u) h
    · intro x
      exact ((A.comp a b c).diff (s.grade u) x |>.trans (by simp [s.closed])).symm
  right {a b c} u := by
    change RepresentationTheory.Graded.ChainCompatible _ _ ((A.comp a b c).e.flip (s.acts u))
    constructor
    · intro i x h; simpa using (A.comp a b c).deg h (s.grade u)
    · refine (A.homComplex b c).cx.spans _ ?_ ?_
      · intro x y h k; rw [map_add, map_add, h, k, map_add, map_add]
      intro i x h
      exact ((A.comp a b c).diff ((A.homComplex b c).cx.mem_component.mpr h) (s.acts u) |>.trans
          (by simp [s.closed])).symm

lemma Lift.proj (r : Reductive O) (i : Degree) :
    ∃ p, s.mat.RespectsEnd p ∧
    (∀ a b x, p a b x ∈ (A.homComplex a b).G i ⊓ LinearMap.range (A.homComplex a b).d) ∧
    (∀ a b x, x ∈ (A.homComplex a b).G i → x ∈ LinearMap.range (A.homComplex a b).d → p a b x =
        x) := by
  have h : s.mat.RespectsEnd (fun a b => (A.homComplex a b).cx.d) :=
    ⟨fun f x => ((s.chainCompatible_actions.left f).d x).symm, fun f x => ((s.chainCompatible_actions.right f).d x).symm⟩
  obtain ⟨q, hq, e⟩ := ScalarBimodule.Respects.pseudoinverse r h
  refine ⟨fun a b => (A.homComplex a b).cx.proj i ∘ₗ (A.homComplex a b).cx.d ∘ₗ q a b, ⟨?_, ?_⟩, ?_,
      ?_⟩
  · intro _ _ _ f x
    simp only [LinearMap.comp_apply, hq.left, h.left]
    exact ((s.chainCompatible_actions.left f).grade.proj ..).symm
  · intro _ _ _ f x
    simp only [LinearMap.comp_apply, hq.right, h.right]
    exact ((s.chainCompatible_actions.right f).grade.proj ..).symm
  · intro a b x
    exact ⟨⟨_, rfl⟩, _, ((A.homComplex a b).cx.proj_d ..).symm⟩
  · rintro a b x hx ⟨y, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
    exact (A.homComplex a b).cx.mem_component.mp hx

include s in
lemma Lift.exists_edgeLift (r : Reductive O) (i : Degree) : Nonempty (LowerEdge F i) := by
  obtain ⟨p, hp, bound, fix⟩ := s.proj r i
  refine ⟨{
    sub := fun a b => (A.homComplex a b).G i ⊓ LinearMap.ker (p a b)
    left := ?_
    right := ?_
    inj := ?_
    identifiesRep := ?_ }⟩
  · intro a b c x y h
    rw [← s.range] at h
    obtain ⟨u, rfl⟩ := h
    rintro ⟨hy, py⟩
    change p a b y = 0 at py
    exact ⟨(s.chainCompatible_actions.left u).grade hy, (hp.left u y).trans (by rw [py, map_zero])⟩
  · rintro a b c y x ⟨hy, py⟩ h
    rw [← s.range] at h
    obtain ⟨u, rfl⟩ := h
    change p b c y = 0 at py
    exact ⟨(s.chainCompatible_actions.right u).grade hy, (hp.right u y).trans
        (by rw [py, map_zero])⟩
  · rintro a b x ⟨hx, px⟩ h
    exact (fix a b x hx h).symm.trans px
  · intro a b x h
    obtain ⟨g, t⟩ := bound a b x
    have g' := Submodule.sub_mem _ h g
    refine ⟨_, g', ⟨g', ?_⟩, ?_⟩
    · change p a b _ = 0
      rw [map_sub, fix _ _ _ g t, sub_self]
    · simpa using t

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {loc : RepresentationTheory.Graded.SlotSystem J} {P : RepresentationTheory.Graded.MatrixLabels
        loc O} {x : J}

abbrev labelModule (c : Truncation.zeroCohomology.obj A ⟶ P.scalarCategory x)
    (a : (Truncation.zeroCohomology.obj A).Obj) :=
  P.matrixModule (c.obj a)

lemma exists_edgeLifts {c : Truncation.zeroCohomology.obj A ⟶ P.scalarCategory x} (w : WeakEq c)
    (r : Reductive (RepresentationTheory.Graded.powers O (loc.slotsAt x)))
    (S : Truncation.PositiveRegion) : S.HasEdgeLifts A := by
  intro B f h
  have t := Truncation.ZeroCohomology.point_zeroCohomology A
  have full := ScalarPushout.full t (P.concentrated x) w
  let e (a b : (Truncation.zeroCohomology.obj A).Obj) :
      (Truncation.zeroCohomology.obj A).homComplex a b ≃ₗ[ℂ] ScalarIntertwiner (labelModule c) a b :=
    LinearEquiv.ofBijective (RepresentationTheory.Graded.chainMap (c.map a b)) (full a b)
  have eu (a) :
      e a a ((Truncation.zeroCohomology.obj A).unit a) = identityMatrix (labelModule c) a :=
    c.map_unit a
  have ec (a b d u v) : e a d (((Truncation.zeroCohomology.obj A).comp a b d).e u v) =
      compose (e b d u) (e a b v) :=
    c.map_comp u v
  have : Nonempty (Lift (Truncation.Restriction.mat f h) (labelModule (A := A) c)) := by
    refine ⟨{
      acts := fun {a b} => RepresentationTheory.Graded.chainMap (f.map a b) ∘ₗ (e a b).symm.toLinearMap
      maps_id := ?_
      maps_comp := ?_
      range := ?_
      grade := fun u => (f.map _ _).preservesDegree (t.zeroCone _) }⟩
    · intro a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← eu, (e a a).symm_apply_apply]
      exact f.map_unit a
    · intro a b d u v
      obtain ⟨u, rfl⟩ := (e b d).surjective u
      obtain ⟨v, rfl⟩ := (e a b).surjective v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← ec, LinearEquiv.symm_apply_apply]
      exact f.map_comp u v
    · intro a b
      exact LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (e a b).symm.surjective)
  obtain ⟨s⟩ := this
  exact ⟨fun i _ => Classical.choice (s.exists_edgeLift r i)⟩

end ScalarAction

theorem positiveReplacement : PositiveReplacement :=
  PositiveReplacement.of_scalarLift fun _ _ _ w => ScalarAction.exists_edgeLifts w
    (LabelledWord.reductive .lifted _) _

end JetRealization

end

end OAI.Geometry.ExoticSphere
