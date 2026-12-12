import OAI.Geometry.Skein.FamiliesOfLabels
import OAI.Geometry.Skein.GenerationBySimpleObjects
import OAI.Geometry.Skein.SignedDisk.WebSector.Generators
import OAI.Geometry.Skein.SignedDisk.WebSector.Trace

/-!
Shifted generators with scalar endomorphisms give a Morita criterion for the disk action.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskAction
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open Skein.SignedDisk.WebSector Skein.DiskEnhancement OAI.CategoryTheory.DG.MarkedDG
  Skein.SignedDisk
open Skein.DiskEnhancement.IndexedFamily (onLabels)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {A B C D : Morita.BundledCategory}

lemma inducedMap_times (F : A ⥤₀ B) (G : C ⥤₀ D) :
    onLabels (CategoryTheory.TwistedComplex.tensorFunctor F G) = onLabels F ⊗ₘ onLabels G :=
  strict_tensor F G

lemma inducedMap_comp (G : B ⥤₀ C) (F : A ⥤₀ B) :
    onLabels (CategoryTheory.TwistedComplex.comp G F) = onLabels F ≫ onLabels G :=
  strict_comp F G

lemma inducedMap_map (F : A ⥤₀ B) {x y} (u : A.cohomology x y) :
    (onLabels F).map u = Morita.BundledCategory.StrictFunctor.mapCohomology F u :=
  (marked_map (Morita.toQuasiFunctor F) u).trans (Morita.toQuasiFunctor_cohomology F x y u)

variable {W X Y Z : MarkedDG}

section
-- Cancellation with a nonzero tensor factor.
open TensorProduct
open Function

private lemma exists_tensorSlice (V T : Cochain) (p : Morita.Cohomology T →ₗ[ℂ] ℂ) :
    ∃ q : Morita.Cohomology (tensor V T) →ₗ[ℂ] Morita.Cohomology V,
      ∀ x y, q (Morita.crossProduct x y) = p y • x := by
  let e : Morita.Cohomology V ⊗[ℂ] Morita.Cohomology T ≃ₗ[ℂ] Morita.Cohomology (tensor V T) :=
    LinearEquiv.ofBijective (Morita.Kunneth.tensorComparison V T).map Morita.Kunneth.tensorComparison_bijective
  refine ⟨(TensorProduct.rid ℂ _).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id p ∘ₗ e.symm.toLinearMap, fun x y => ?_⟩
  rw [show Morita.crossProduct x y = e (x ⊗ₜ[ℂ] y) from rfl]
  simp

private lemma bijective_of_tensor {V V' T : Cochain}
    (f : Morita.CohomologyMap V V')
    (g : Morita.CohomologyMap (tensor V T) (tensor V' T))
    (h : ∀ x y, g (Morita.crossProduct x y) = Morita.crossProduct (f x) y)
    (b : Bijective g) {t : Morita.Cohomology T} (ne : t ≠ 0) : Bijective f := by
  obtain ⟨p, r⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  obtain ⟨q, s⟩ := exists_tensorSlice V T p
  obtain ⟨q', s'⟩ := exists_tensorSlice V' T p
  constructor
  · intro x y a
    have e : Morita.crossProduct x t = Morita.crossProduct y t := b.injective (by rw [h, h, a])
    simpa [s, r] using congrArg q e

  have fac z : f (q z) = q' (g z) := by
    induction z using Morita.Kunneth.induction with
    | zero => simp
    | add => simp [*]
    | outer => rw [s,h,s',map_smul]
  intro y
  obtain ⟨z, gz⟩ := b.surjective (Morita.crossProduct y t)
  exact ⟨q z, by rw [fac, gz, s', r, one_smul]⟩

lemma fullyFaithful_of_tensor {f : X ⟶ Y} {i : Z.Obj} (b : QuasiFullyFaithful (f ⊗ₘ 𝟙 Z))
    (ne : Z.dg.one i ≠ 0) : QuasiFullyFaithful f := by
  intro x y
  refine bijective_of_tensor _ _ ?_ (b (x, i) (y, i)) ne
  intro u v
  exact (MarkedDG.tensor_map f (𝟙 Z) u v).trans (by rw [id_map]; rfl)

end

attribute [local irreducible] CategoryTheory.TwistedComplex.twisted
attribute [local instance] CoherentScalar.rules

variable {a b c d s t : BoundaryDegree}

abbrev sector (a b : BoundaryDegree) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory := WebComplexes a b .special

abbrev sectorCategory (a b : BoundaryDegree) := (sector a b).underlying.indexed

abbrev binaryMap (F : A.tensorProduct B ⥤₀ C) :
    A.underlying.indexed ⊗ B.underlying.indexed ⟶ C.underlying.indexed :=
  onLabels F

abbrev sectorBinary (L : BinaryOp (webModel a b) (webModel c d) (webModel s t)) :
    sectorCategory a b ⊗ sectorCategory c d ⟶ sectorCategory s t :=
  binaryMap (L.onComplexes .special)

lemma fullyFaithful_binaryMap {F : A.tensorProduct B ⥤₀ C} (h : Full.FullyFaithful F) :
    QuasiFullyFaithful (binaryMap F) := by
  change QuasiFullyFaithful (onLabels F)
  intro x y
  rw [funext (inducedMap_map _)]
  exact h.classes ..

lemma fullyFaithful_juxtaposition (l : s = a+c) (r : t = b+d) :
    QuasiFullyFaithful (sectorBinary (beside l r)) :=
  fullyFaithful_binaryMap (Full.together l r)

abbrev unitPoint (a : BoundaryDegree) : 𝟙_ MarkedDG ⟶ sectorCategory a a :=
  onLabels (throughFunctor a .special)

def FullyFaithfulEmptyUnit : Prop := QuasiFullyFaithful (unitPoint 0)

lemma fullyFaithfulEmptyUnit (l : (0 : BoundaryDegree) = 0 + 0)
    (h : EquivalentArrows (((unitPoint 0) ⊗ₘ 𝟙 (sectorCategory 0 0)) ≫ sectorBinary (beside l l))
      (λ_ _).hom)
    {i} (n : (sectorCategory 0 0).dg.one i ≠ 0) :
    FullyFaithfulEmptyUnit :=
  fullyFaithful_of_tensor ((fullyFaithful_juxtaposition l l).of_comp (h.symm.qff (qff_of_iso _))) n

lemma concentrated_of_vanishing {V : Cochain} (d : Concentrated V) :
    CoherentScalar.PureDegreeZero V :=
  fun _ _ h n => by_contra fun e => n (d.vanishes h e)

lemma rigid_of_generators {F : A ⥤₀ B} (h : ScalarCenter F) : CoherentScalar (onLabels F) := by
  obtain ⟨_, _, g, s, t, k⟩ := h
  refine CoherentScalar.of_simple g (fun i j => concentrated_of_vanishing (s i j))
    (fun i j => concentrated_of_vanishing (t i j))
    (fun u b c => k u b ?_)
  intro i j x
  exact inducedMap_map F x ▸ c i j x

def RepresentedInSector (f : X ⟶ sectorCategory a b) : Prop :=
  ∃ (A : Morita.BundledCategory) (F : A ⥤₀ sector a b), DotRigid F ∧
    ∃ p : X ⟶ A.underlying.indexed, MarkedDG.Morita p ∧ EquivalentArrows (p ≫ onLabels F) f

namespace RepresentedInSector

variable {f g : X ⟶ sectorCategory a b}

lemma congr (e : EquivalentArrows f g) : RepresentedInSector f → RepresentedInSector g := by
  rintro ⟨A, F, h, p, m, k⟩
  exact ⟨A, F, h, p, m, k.trans e⟩

lemma precomp {w : W ⟶ X} (d : MarkedDG.Morita w) :
    RepresentedInSector f → RepresentedInSector (w ≫ f) := by
  rintro ⟨A, F, h, p, m, k⟩
  exact ⟨A, F, h, _, d.comp m, by rw [Category.assoc]; exact k.pre _⟩

lemma ofSectorFunctor {F : A ⥤₀ sector a b} (h : DotRigid F) : RepresentedInSector (onLabels F) :=
  ⟨_, _, h, 𝟙 _, morita_of_iso _, by rw [id_comp]; exact .refl _⟩

lemma morita (m : MarkedDG.Morita f) : RepresentedInSector f := by
  have e : RepresentedInSector (𝟙 (sectorCategory a b)) :=
    ofSectorFunctor (DotRigid.id a b .special)
  exact comp_id f ▸ precomp m e

lemma unitPoint (a : BoundaryDegree) : RepresentedInSector (DiskAction.unitPoint a) :=
  ofSectorFunctor (DotRigid.throughFunctor a .special)

lemma rigid : RepresentedInSector f → CoherentScalar f := by
  rintro ⟨A, F, h, p, m, _, v⟩
  exact ((CoherentScalar.pre_iff m.qff m.generates _).mpr (rigid_of_generators h.scalarCenter)).comparison v

private lemma combine
    (K : B.tensorProduct D ⥤₀ sector s t)
    {f : X ⟶ B.underlying.indexed} {g : Y ⟶ D.underlying.indexed}
    {F : A ⥤₀ B} {G : C ⥤₀ D}
    {p : X ⟶ A.underlying.indexed} {q : Y ⟶ C.underlying.indexed}
    (m : MarkedDG.Morita p) (n : MarkedDG.Morita q)
    (u : EquivalentArrows (p ≫ onLabels F) f) (v : EquivalentArrows (q ≫ onLabels G) g)
    (h : DotRigid (CategoryTheory.TwistedComplex.comp K (CategoryTheory.TwistedComplex.tensorFunctor
            F G))) :
    RepresentedInSector ((f ⊗ₘ g) ≫ binaryMap K) := by
  refine ⟨_, _, h, p ⊗ₘ q, m.tensor n, ?_⟩
  rw [inducedMap_comp, inducedMap_times]
  have w := (u.tensor v).post (binaryMap K)
  rw [← tensorHom_comp_tensorHom, Category.assoc] at w
  exact w

lemma binary (L : BinaryOp (webModel a b) (webModel c d) (webModel s t))
    (pane : Restrictions L)
    {f : X ⟶ sectorCategory a b} {g : Y ⟶ sectorCategory c d} :
    RepresentedInSector f → RepresentedInSector g → RepresentedInSector ((f ⊗ₘ g) ≫
        sectorBinary L) := by
  rintro ⟨A, F, h, p, m, k⟩ ⟨B, G, i, q, n, v⟩
  exact combine _ m n k v (DotRigid.composePair L pane h i)

end RepresentedInSector

def FactorsThroughSector (f : X ⟶ Y) : Prop :=
  ∃ (a b : BoundaryDegree) (p : Y ⟶ sectorCategory a b), QuasiFullyFaithful p ∧
    RepresentedInSector (f ≫ p)

def sectorClass (d : FullyFaithfulEmptyUnit) : MapClass where
  Special := FactorsThroughSector
  unit := ⟨0, 0, unitPoint 0, d, by rw [id_comp]; exact .unitPoint _⟩
  coherentScalar := by
    rintro _ _ _ ⟨_, _, _, h, k⟩
    exact (CoherentScalar.post_iff _ h).mp k.rigid
  equivalentArrows := by
    rintro _ _ _ _ e ⟨_, _, _, h, k⟩
    exact ⟨_, _, _, h, .congr (e.post _) k⟩
  pre := by
    rintro _ _ _ _ _ s ⟨_, _, _, h, k⟩
    exact ⟨_, _, _, h, by rw [Category.assoc]; exact .precomp s.morita k⟩
  reflect := by
    rintro _ _ _ _ _ ⟨_, _, _, h, k⟩ w
    exact ⟨_, _, _, w.comp h, by rwa [← Category.assoc]⟩
  tensor := by
    rintro _ _ _ _ _ _ ⟨_, _, _, h, k⟩ ⟨_, _, _, u, v⟩
    refine ⟨_, _, _, (h.tensor u).comp (fullyFaithful_juxtaposition rfl rfl), ?_⟩
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    exact .binary _ (restrictionsY ..) k v

def classOfMorita (d : FullyFaithfulEmptyUnit) {p : X ⟶ sectorCategory a b}
    (m : MarkedDG.Morita p) :
    Admissibility (sectorClass d) X where
  Admissible f := RepresentedInSector (f ≫ p)
  special k := ⟨_, _, _, m.qff, k⟩
  dk h := .morita (h.morita.comp m)
  pre s k := by rw [Category.assoc]; exact .precomp s.morita k
  equivalentArrows e := RepresentedInSector.congr (e.post _)

def cellClasses {N : Type*} (S : EnrichedComposition N)
    (d : FullyFaithfulEmptyUnit)
    (w : N → BoundaryDegree)
    {p : ∀ x y, S.cell x y ⟶ sectorCategory (w x) (w y)}
    (m : ∀ x y, MarkedDG.Morita (p x y))
    (point : ∀ x, EquivalentArrows (unitPoint (w x)) ((S.cell x x).point (S.unit x) ≫ p x x))
    (stacked : ∀ x y z,
      EquivalentArrows ((p x y ⊗ₘ p y z) ≫ sectorBinary (stack _ _ _)) (S.mul x y z ≫ p x z)) :
    S.AdmissibilitySystem (sectorClass d) where
  atCell x y := classOfMorita d (m x y)
  point x := RepresentedInSector.congr (point x) (.unitPoint _)
  mul x y z {X Y f g} s t := by
    change RepresentedInSector _
    rw [Category.assoc]
    refine RepresentedInSector.congr ((stacked x y z).pre _) ?_
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    exact .binary _ (restrictionsX ..) s t

variable {x y x' y' : A} {i j k : Degree}
variable (p : A.ShiftedIso x x' i) (q : A.ShiftedIso y y' j)

private lemma conj_cancel (u : A.cohomology x' y') :
    q.val ⋄ (q.inv ⋄ (u ⋄ p.val)) ⋄ p.inv = u := by
  simp only [← Morita.cohomComp_assoc]
  rw [q.cancel.1, Morita.id_cohomComp, Morita.cohomComp_assoc, p.cancel.1, Morita.cohomComp_id]

private lemma conj_ne_zero {u : A.cohomology x' y'} (n : u ≠ 0) :
    q.inv ⋄ (u ⋄ p.val) ≠ 0 := by
  intro h
  exact n ((conj_cancel p q u).symm.trans (by rw [h]; simp))

include p q in
lemma shift_concentrated (e : i.1 = j.1) (b : CoherentScalar.PureDegreeZero (A.homComplex x y)) :
    CoherentScalar.PureDegreeZero (A.homComplex x' y') := by
  intro _ _ g n
  have h := b _ _ (q.grInv.mul (g.mul p.gr)) (conj_ne_zero p q n)
  simpa [e, add_comm] using h

private lemma conj_graded {u : A.cohomology x' x'} (g : Morita.Homogeneous k u) :
    Morita.Homogeneous k (p.inv ⋄ (u ⋄ p.val)) := by
  have h := p.grInv.mul (g.mul p.gr)
  rwa [show -i + (k + i) = k by abel] at h

include p in
lemma shift_scalarEnd (b : PositiveSimple A.underlying.indexed x) :
    PositiveSimple A.underlying.indexed x' where
  low _ _ g n := b.low _ _ (conj_graded p g) (conj_ne_zero p p n)
  scalar u g := by
    obtain ⟨c, h⟩ := b.scalar _ (conj_graded p g)
    refine ⟨c, (conj_cancel p p u).symm.trans ?_⟩
    rw [h]
    simp [p.cancel.1]

lemma morita_of_shiftedGenerators {f : X ⟶ A.underlying.indexed} (ff : QuasiFullyFaithful f)
    {I : Type} (y : I → A) (x : I → X.Obj)
    (h : ∀ i, ∃ k : ℤ, Nonempty (A.ShiftedIso (y i) (f.obj (x i)) (0, k)))
    (gen : A.Generates y)
    (bare : ∀ i j, CoherentScalar.PureDegreeZero (A.homComplex (y i) (y j))) :
    HasPureGenerators X ∧ MarkedDG.Morita f := by
  choose k k' using h
  have fill : A.Generates (f.obj ∘ x) := by
    apply Morita.BundledCategory.generates_iff.mpr
    intro z
    refine (gen.builtFrom z).bind ?_
    rintro _ ⟨i, rfl⟩
    exact .shift (k' i).some.symm (.of ⟨i, rfl⟩)
  refine ⟨⟨_, x, Morita.BundledCategory.generates_iff.mpr (fun z => ?_), fun i j => ?_⟩, ff, ?_⟩
  · apply (Morita.BundledCategory.BuiltFrom.map_iff f.modelOp ff.modelOp).mp
    exact (fill.builtFrom _).mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  · exact (ff.pureDegreeZero _ _).mp (shift_concentrated (k' i).some (k' j).some rfl (bare i j))
  · exact fun M u => fill M (fun _ => u _)

end Excision.DiskAction

end

end OAI.Geometry.ExoticSphere
