import OAI.CategoryTheory.BigradedDG.Morita.BasepointSupport
import OAI.Geometry.ExoticSphere.Charge.SlotProjectors
import OAI.Geometry.ExoticSphere.Charge.TensorRetracts
import OAI.Geometry.ExoticSphere.Pages.SeparatingSeam

/-!
Base change at the two annular collars identifies the localized pairing used to bound the cable
coefficient.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {X Y W T A : PointedCategory}

def CornerBaseChange (loc : PointedFunctor X Y) :=
  loc.onBasepointEnd.asPointedFunctor.rightAdjoint ≫ᶜ X.basepointInclusion.kernel =
    Y.basepointInclusion.kernel ≫ᶜ loc.rightAdjoint

def GeneratorBounds (wave : PointedFunctor A W) (S : Completion A) (tag : PointedFunctor T S.tgt)
    (j : PointedFunctor X W) (loc : PointedFunctor X Y) :=
  ∀ i : T, ∃ b b' a w x y,
    tag.Represents i b ∧ S.tgt.category.RetractOfCopies b b' 0 ∧ S.embed.Represents a b' ∧
    wave.Represents a w ∧ j.Represents x w ∧
    loc.Represents x y ∧ Y.GeneratedByBasepointAndOrthogonal y

variable {B M : PointedCategory}

lemma transport_bound
    (wave : PointedFunctor A W) (S : Completion A) (tag : PointedFunctor T S.tgt)
    (window : PointedFunctor B W) (soak : PointedFunctor B M)
    (j : PointedFunctor X W) (loc : PointedFunctor X Y)
    (t : GeneratorBounds wave S tag j loc) (l : CornerBaseChange loc) (ff : j.FullyFaithful)
    (π : PointedFunctor B (alg X.basepointEnd)) (hπ : π.IsEquivalence)
    (win : window = π ≫ᵥ X.basepointInclusion ≫ᵥ j)
    (fac : ∃ m, soak = π ≫ᵥ loc.onBasepointEnd.asPointedFunctor ≫ᵥ m)
    {c : KernelClass M T} (hFactor : c = soak.rightAdjoint ≫ᶜ Seam.westernFactor window wave S tag) :
    c.PreservesEvaluation ∧ ∀ i, c.BoundedByBasepoint i := by
  obtain ⟨m, fac⟩ := fac
  rw [Seam.westernFactor, win, fac, PointedFunctor.kernel_compose, PointedFunctor.kernel_compose,
      PointedFunctor.rightAdjoint_compose,
      PointedFunctor.rightAdjoint_compose] at hFactor
  simp only [KernelClass.assoc] at hFactor
  rw [← KernelClass.assoc π.rightAdjoint, hπ.morita.rightAdjoint_kernel, KernelClass.unit_compose,
      ← KernelClass.assoc loc.onBasepointEnd.asPointedFunctor.rightAdjoint, l] at hFactor
  simp only [← KernelClass.assoc] at hFactor
  rw [hFactor]
  constructor
  · repeat' first | apply KernelClass.PreservesEvaluation.compose | apply KernelClass.PreservesEvaluation.kernel | apply KernelClass.PreservesEvaluation.rightAdjoint
    · exact Y.fullyFaithful_basepointInclusion
    · exact ff
    · exact S.morita.fullyFaithful
  intro i
  obtain ⟨_, _, _, _, _, _, si, p, sb, sw, sj, sl, v⟩ := t i
  rw [KernelClass.boundedByBasepoint_rightAdjoint si]
  apply KernelClass.BoundedByBasepoint.of_by p.retractOfShifts
  rintro _ _ ⟨rfl, rfl⟩
  rw [KernelClass.boundedByBasepoint_kernel S.morita.fullyFaithful sb,
      KernelClass.boundedByBasepoint_rightAdjoint sw, KernelClass.boundedByBasepoint_kernel ff sj,
      KernelClass.boundedByBasepoint_rightAdjoint sl]
  exact ⟨v.boundedByBasepoint (.rightAdjoint m), rfl⟩

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed

namespace CornerBaseChange

variable {X Y Z X' Y' : PointedCategory} {v : PointedFunctor X Y}

lemma iso_corner (h : v.FullyFaithful) : v.onBasepointEnd.asPointedFunctor.IsEquivalence where
  fullyFaithful := by
    rw [← Y.fullyFaithful_basepointInclusion.compose_iff,
        PointedFunctor.onBasepointEnd_basepointInclusion]
    exact X.fullyFaithful_basepointInclusion.compose h
  essentiallySurjective := fun | () => ⟨_, v.onBasepointEnd.asPointedFunctor.represents_basepoint⟩

lemma of_ff (h : v.FullyFaithful) : CornerBaseChange v := by
  rw [CornerBaseChange, ← KernelClass.unit_compose Y.basepointInclusion.kernel,
      ← (iso_corner h).morita.rightAdjoint_kernel,
      KernelClass.assoc v.onBasepointEnd.asPointedFunctor.rightAdjoint, ← PointedFunctor.kernel_compose, PointedFunctor.onBasepointEnd_basepointInclusion, PointedFunctor.kernel_compose]
  simp only [KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.compose_unit]

lemma seq {w : PointedFunctor Y Z} (h : CornerBaseChange v) (k : CornerBaseChange w) :
    CornerBaseChange (v ≫ᵥ w) := by
  rw [CornerBaseChange, PointedFunctor.onBasepointEnd_compose,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp,
      PointedFunctor.rightAdjoint_compose, PointedFunctor.rightAdjoint_compose,
      KernelClass.assoc, h, ← KernelClass.assoc, k, KernelClass.assoc]

private lemma square {a : PointedFunctor X X'} {b : PointedFunctor Y Y'} {w : PointedFunctor X' Y'}
    (ha : a.IsEquivalence) (hb : b.IsEquivalence) (sq : v ≫ᵥ b = a ≫ᵥ w) :
    v.rightAdjoint ≫ᶜ a.kernel = b.kernel ≫ᶜ w.rightAdjoint := by
  rw [← KernelClass.compose_unit w.rightAdjoint, ← ha.morita.rightAdjoint_kernel,
      ← KernelClass.assoc w.rightAdjoint,
      ← PointedFunctor.rightAdjoint_compose, ← sq, PointedFunctor.rightAdjoint_compose]
  simp only [KernelClass.assoc]
  rw [← KernelClass.assoc b.kernel, hb.fullyFaithful.kernel_rightAdjoint, KernelClass.unit_compose]

lemma box {w : PointedFunctor X' Y'} (h : CornerBaseChange v) (k : CornerBaseChange w) :
    CornerBaseChange (v.tensor w) := by
  have sq :
      (v.tensor w).onBasepointEnd.asPointedFunctor ≫ᵥ tensorComparison Y.basepointEnd Y'.basepointEnd =
        tensorComparison X.basepointEnd X'.basepointEnd ≫ᵥ v.onBasepointEnd.asPointedFunctor.tensor w.onBasepointEnd.asPointedFunctor := by
    have e :=
      (v.onBasepointEnd.asPointedFunctor.tensor
          w.onBasepointEnd.asPointedFunctor).onBasepointEnd_basepointInclusion
    rw [PointedFunctor.onBasepointEnd_tensor, PointedFunctor.onBasepointEnd_asPointedFunctor,
        PointedFunctor.onBasepointEnd_asPointedFunctor] at e
    rw [PointedFunctor.onBasepointEnd_tensor]
    exact e

  rw [CornerBaseChange, ← Charge.ExteriorAction.box_corner, ← Charge.ExteriorAction.box_corner Y Y',
      PointedFunctor.kernel_compose, PointedFunctor.kernel_compose, ← KernelClass.assoc]
  have t := square (X := alg (X.tensor X').basepointEnd) (Y := alg (Y.tensor Y').basepointEnd)
    (iso_tensorComparison X.basepointEnd X'.basepointEnd) (iso_tensorComparison Y.basepointEnd Y'.basepointEnd) sq
  rw [t,
       KernelClass.assoc, PointedFunctor.rightAdjoint_tensor, PointedFunctor.kernel_tensor, KernelClass.compose_tensor, h, k,
       ← KernelClass.compose_tensor, ← PointedFunctor.kernel_tensor, ← PointedFunctor.rightAdjoint_tensor, ← KernelClass.assoc]

lemma of_localization {I L : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {D : Set (CategoryTheory.BigradedDG.Morita.PolynomialRing L)}
    (t : CategoryTheory.BigradedDG.Morita.PolynomialLocalization A D)
      (b : CategoryTheory.BigradedDG.Morita.FractionCalculus) (i : I) : CornerBaseChange
      (t.map.pointed i) := by
  rw [CornerBaseChange, PointedFunctor.onBasepointEnd_pointedFunctor,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism]
  exact (b.bimoduleFractions (t.endMap_isLocalization i)).baseChangeL
    (b.bimoduleFractions t.isLocalization) (Charge.ExteriorAction.denoms_incl t i)
    (Charge.ExteriorAction.endMap_comp_basepointInclusion t i).symm

end CornerBaseChange

open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

structure PairIdentification {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (π : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
      (CategoryTheory.BigradedDG.Morita.tensorPower A (Fin 2)) (A ▪ A)) :
    Prop where
  iso : π.asPointedFunctor.IsEquivalence
  first : (CategoryTheory.BigradedDG.Morita.includePowerFactor A (0 : Fin 2)).algebraClass ≫ₜ π = (CategoryTheory.BigradedDG.Morita.includeLeft A A).algebraClass
  last : (CategoryTheory.BigradedDG.Morita.includePowerFactor A (1 : Fin 2)).algebraClass ≫ₜ π = (CategoryTheory.BigradedDG.Morita.includeRight A A).algebraClass

section
variable {A B M : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {π : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
    (CategoryTheory.BigradedDG.Morita.tensorPower A (Fin 2)) (A ▪ A)}

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.tensorFamily
  CategoryTheory.BigradedDG.Morita.tensorMapFamily
  CategoryTheory.BigradedDG.Morita.AlgebraMorphism.prod CategoryTheory.BigradedDG.Morita.includeLeft
  CategoryTheory.BigradedDG.Morita.includeRight

private lemma exists_pair_factor (b : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    {wash : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B}
    {S : Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology A)}
    (h : CategoryTheory.BigradedDG.Morita.IsLocalization
        (CategoryTheory.BigradedDG.Morita.generatedFamilies S) wash)
    (k : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (A ▪ A) M)
    (l : ∃ m, (CategoryTheory.BigradedDG.Morita.includeLeft A A).algebraClass ≫ₜ k =
        wash.algebraClass ≫ₜ m)
    (r : ∃ m, (CategoryTheory.BigradedDG.Morita.includeRight A A).algebraClass ≫ₜ k =
        wash.algebraClass ≫ₜ m) :
    ∃ m, k = wash.algebraClass.tensor wash.algebraClass ≫ₜ m := by
  have ok (f : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A (A ▪ A))
      (q : ∃ m, f.algebraClass ≫ₜ k = wash.algebraClass ≫ₜ m)
      (x) (hx : x ∈ S) :
      IsUnit (k.representative.ring (f.ring x)) := by
    obtain ⟨m, e⟩ := q
    rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_algebraMap, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_representative, ← ofMorphism_algebraMap,
        ← comp_algebraMap, e, comp_algebraMap]
    exact (h.inverts (fun _ => x) (Submonoid.subset_closure hx) ()).map m.algebraMap
  have i :
      CategoryTheory.BigradedDG.Morita.InvertsAll
        (CategoryTheory.BigradedDG.Morita.generatedFamilies (factors S S)) k.representative := by
    apply inverts_generatedFamilies
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ok _ l x hx
    · exact ok _ r x hx
  let u := b.extendAlong (h.tensor h) k.representative i
  refine ⟨u.lift.algebraClass, ?_⟩
  rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_tensor, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp]
  exact (ofMorphism_representative k).symm.trans (ofMorphism_eq.mpr ⟨u.commutes⟩).symm

lemma PairIdentification.factor (h : PairIdentification π)
    (b : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    {wash : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B}
      {S : Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology A)}
      (loc : CategoryTheory.BigradedDG.Morita.IsLocalization
        (CategoryTheory.BigradedDG.Morita.generatedFamilies S) wash)
    (u : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
        (CategoryTheory.BigradedDG.Morita.tensorPower B (Fin 2)) M) :
    ∃ m, (CategoryTheory.BigradedDG.Morita.tensorPowerMap _ wash).algebraClass ≫ₜ u =
      π ≫ₜ wash.algebraClass.tensor wash.algebraClass ≫ₜ m := by
  let t := (CategoryTheory.BigradedDG.Morita.tensorPowerMap (Fin 2) wash).algebraClass ≫ₜ u
  obtain ⟨k, e⟩ := asPointedFunctor_bijective.surjective (h.iso.inv ≫ᵥ t.asPointedFunctor)
  have p : π ≫ₜ k = (CategoryTheory.BigradedDG.Morita.tensorPowerMap _ wash).algebraClass ≫ₜ u := by
    apply asPointedFunctor_bijective.injective
    rw [asPointedFunctor_comp, e, ← PointedFunctor.assoc, h.iso.compose_inv,
        PointedFunctor.unit_compose]
  have f (i : Fin 2) :
      ∃ m, ((CategoryTheory.BigradedDG.Morita.includePowerFactor A i).algebraClass ≫ₜ π) ≫ₜ k =
        wash.algebraClass ≫ₜ m := by
    rw [assoc, p, ← assoc, tensorPower_var, assoc]
    exact ⟨_, rfl⟩
  obtain ⟨m,q⟩ := exists_pair_factor b loc k (h.first ▸ f 0) (h.last ▸ f 1)
  exact ⟨m, (by rw [← q, p])⟩

end

open Skein.EnhancedSewing Decomposition AnnularWords Charge.Collar CableEvaluation
  Excision.ChamberOverlap PageEstimates Skein.VacuumPlacement

variable {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {rail : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R)
    ()}

abbrev torusCategory (R : PhasedCategories) := chamberCategory R models.torus.cylinder

variable (S : AnnularAction H rail pin)

abbrev raw := atObject S.slot.target emptyTangle

abbrev localizedCompletion := Completion.hull (raw S) (S.slot.perfectHull H)

abbrev localizedHull := (localizedCompletion S).tgt

def localization : PointedFunctor (LocalizedCable.torusCategory R) (raw S) :=
  S.slot.map.pointed emptyTangle

def localizationToHull : PointedFunctor (LocalizedCable.torusCategory R) (localizedHull S) :=
  LocalizedCable.localization S ≫ᵥ (localizedCompletion S).embed

lemma localizationToHull_sends (x : LocalizedCable.torusCategory R) :
    (localizationToHull S).Represents x ((S.slot.toPerfect H).obj x) :=
  PointedFunctor.represents_compose (PointedFunctor.represents_pointedFunctor S.slot.map emptyTangle
      x)
    (PointedFunctor.represents_pointedFunctor (S.slot.perfectHull H).inclusion emptyTangle _)

abbrev loc := (localizationToHull S).tensor (localizationToHull S)

lemma cornerBaseChange (z : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    CornerBaseChange (loc S) :=
  have h : CornerBaseChange (localizationToHull S) :=
    .seq (.of_localization S.slot z emptyTangle)
      (.of_ff (localizedCompletion S).morita.fullyFaithful)
  h.box h

variable {r : HeightSplitting} {P : SeamDecomposition r} (F : CollarData H rail pin P)
    {π : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (TwoSlotAlgebra models R)
        (vacuumEnd models R ▪ vacuumEnd models R)}

lemma factor (z : CategoryTheory.BigradedDG.Morita.FractionCalculus) (b : PairIdentification π)
    (m : CableLocalization F) :
    ∃ u, (factorMap F m).pointed () = π.asPointedFunctor ≫ᵥ
      (loc F.annular).onBasepointEnd.asPointedFunctor ≫ᵥ u := by
  let d := (LocalizedCable.localization F.annular).tensor (LocalizedCable.localization F.annular)
  let c := (localizedCompletion F.annular).embed.tensor (localizedCompletion F.annular).embed
  have e : loc F.annular = d ≫ᵥ c := (PointedFunctor.compose_tensor ..).symm
  have i : c.onBasepointEnd.asPointedFunctor.IsEquivalence := CornerBaseChange.iso_corner
    ((localizedCompletion F.annular).morita.fullyFaithful.tensor (localizedCompletion F.annular).morita.fullyFaithful)
  obtain ⟨u, h⟩ :=
    b.factor z (F.annular.slot.endMap_isLocalization emptyTangle).of_generated m.map.algebraClass
  refine ⟨i.inv ≫ᵥ u.asPointedFunctor, ?_⟩
  rw [e, PointedFunctor.onBasepointEnd_compose, CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, PointedFunctor.assoc,
      ← PointedFunctor.assoc c.onBasepointEnd.asPointedFunctor,
      i.compose_inv, PointedFunctor.unit_compose, ← CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp]
  erw [← asPointedFunctor_comp]
  unfold d LocalizedCable.localization factorMap
  erw [PointedFunctor.onBasepointEnd_tensor, PointedFunctor.onBasepointEnd_pointedFunctor, ← h,
      ← ofMorphism_comp]
  exact (asPointedFunctor_ofMorphism _).symm

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement Skein.EnhancedSewing Decomposition AnnularWords Charge.Collar
  CableEvaluation Manifold.Collars.InteriorCuts
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

abbrev torusModelCylinder := models.torus.cylinder

abbrev pair : ChamberFamily := (.pair (.one torusModelCylinder) (.one torusModelCylinder))

def pairedSlots : Placement (.ofFamily Overlap.cableTori) pair where
  component i := if i = (0 : Fin 2) then ⟨.inl (), .refl _⟩ else ⟨.inr (), .refl _⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · have h := sigma_mk_injective e
      exact congrArg _ (show x = y from h)
    · exact False.elim (Sum.inl_ne_inr (congrArg Sigma.fst e))
    · exact False.elim (Sum.inr_ne_inl (congrArg Sigma.fst e))
    · have h := sigma_mk_injective e
      exact congrArg _ (show x = y from h)

lemma pairedSlots_cover : pairedSlots.Surjective := by
  rintro ⟨(_|_),x⟩
  · exact ⟨⟨(0 : Fin 2), x⟩, rfl⟩
  · exact ⟨⟨(1 : Fin 2), x⟩, rfl⟩

variable {R : PhasedCategories} (C : AlgebraAction R .lifted)

abbrev torusFactor (R : PhasedCategories) := VacuumData.one R .lifted torusModelCylinder

def tensorPair :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (TwoSlotAlgebra models R)
      (vacuumEnd models R ▪ vacuumEnd models R) :=
  C.mapAlgebra (.ofFamily R .lifted Overlap.cableTori) ((torusFactor R).pair (torusFactor R))
    pairedSlots

private lemma iso_of_cover {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {f : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    f.asPointedFunctor.IsEquivalence := by
  apply PointedFunctor.iso_of_inverse (g := h.inv.asPointedFunctor)
  · rw [← CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, h.left, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_id]
  · rw [← CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, h.right, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_id]

lemma map_factor (i : Fin 2) :
    (CategoryTheory.BigradedDG.Morita.includePowerFactor (vacuumEnd models R) i).algebraClass ≫ₜ
      tensorPair C =
      C.mapAlgebra (torusFactor R) ((torusFactor R).pair (torusFactor R))
        ((Placement.inclusion (.ofFamily Overlap.cableTori) i).seq pairedSlots) := by
  erw [C.seq (torusFactor R) (.ofFamily R .lifted Overlap.cableTori)]
  erw [C.ofFamily_inclusion Overlap.cableTori i]
  rfl

lemma pairIdentification : PairIdentification (tensorPair C) where
  iso := iso_of_cover (C.surjective _ _ _ pairedSlots_cover)
  first := (map_factor C 0).trans (C.inl (torusFactor R) (torusFactor R))
  last := (map_factor C 1).trans (C.inr (torusFactor R) (torusFactor R))

def pairedInsertion :
    Skein.TangleCategory.SplitPlace torusModelCylinder.inside torusModelCylinder.inside twoTorusBands where
  l := torusBandInclusion 0
  r := torusBandInclusion 1
  disjointRanges := Set.disjoint_left.mpr (by
    rintro _ ⟨_, rfl⟩ ⟨_, e⟩; exact one_ne_zero (congrArg Prod.fst e))

lemma pairedInsertion_cover :
    Set.range pairedInsertion.l.f ∪ Set.range pairedInsertion.r.f = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨i, x⟩
  fin_cases i
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨x, rfl⟩

abbrev pairedTori (R : PhasedCategories) :=
  (LocalizedCable.torusCategory R).tensor (LocalizedCable.torusCategory R)

def tensorEquiv (R : PhasedCategories) :
    PointedFunctor (pairedTori R) (chamberCategory R twoTorusBands.withoutBoundary) :=
  binaryPushforward R .lifted torusModelCylinder torusModelCylinder twoTorusBands.withoutBoundary pairedInsertion

lemma tensorEquiv_corner (R : PhasedCategories) :
    (tensorEquiv R).onBasepointEnd = (binaryAction R .lifted torusModelCylinder torusModelCylinder
        twoTorusBands.withoutBoundary pairedInsertion).algebraClass :=
  PointedFunctor.onBasepointEnd_of _ (R.emptyBoundaryOps.binary_empty .lifted torusModelCylinder torusModelCylinder
      twoTorusBands.withoutBoundary pairedInsertion)

lemma slotAction_id :
    tensorPair C ≫ₜ (tensorEquiv R).onBasepointEnd = Overlap.slotAction C
      twoTorusBands.withoutBoundary (.refl twoTorusBands) := by
  erw [tensorEquiv_corner, ← C.two]
  unfold tensorPair
  erw [← C.seq]
  apply congrArg
  apply Placement.ext
  rintro (i : Fin 2)
  fin_cases i <;> rfl

variable {r : HeightSplitting} {P : SeamDecomposition r} {t : Overlap.CableEmbedding P}

def pairedAction (R : PhasedCategories) (u : BoundaryAttachment t) :
    PointedFunctor (pairedTori R) (chamberCategory R t.W.withoutBoundary) :=
  tensorEquiv R ≫ᵥ pushforward R .lifted twoTorusBands.withoutBoundary t.W.withoutBoundary
    u.torusEmbedding

lemma pairedAction_iso (D : CategoryAction R .lifted) (u : BoundaryAttachment t) :
    (pairedAction R u).IsEquivalence :=
  (binaryPushforward_cover D torusModelCylinder torusModelCylinder twoTorusBands.withoutBoundary pairedInsertion
      pairedInsertion_cover).compose
    (pushforward_iso_of_compresses D twoTorusBands.withoutBoundary t.W.withoutBoundary
        u.torusEmbedding u.compresses)

lemma slotAction_eq (u : BoundaryAttachment t) :
    Overlap.slotAction C t.W.withoutBoundary u.torusEmbedding = tensorPair C ≫ₜ
      (pairedAction R u).onBasepointEnd := by
  erw [pairedAction, PointedFunctor.onBasepointEnd_compose, ← assoc, slotAction_id,
      Overlap.slotAction_post]
  rfl

lemma outerAction_eq (u : BoundaryAttachment t) :
    Overlap.outerAction C u = (tensorPair C).asPointedFunctor ≫ᵥ
      (pairedTori R).basepointInclusion ≫ᵥ pairedAction R u := by
  rw [Overlap.outerAction, slotAction_eq, CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, PointedFunctor.assoc]
  exact congrArg ((tensorPair C).asPointedFunctor ≫ᵥ ·)
    (pairedAction R u).onBasepointEnd_basepointInclusion

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement Skein.EnhancedSewing Decomposition AnnularWords Charge.Collar
  CableEvaluation Manifold.Collars.InteriorCuts Manifold.TorusGluing

abbrev annulusModelCylinder := models.annulus.cylinder

variable {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {rail : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R)
    ()}
    (S : AnnularAction H rail pin) (Z : AnnulusInTorus models)

lemma core_placement_eq (a : AnnulusAttachment) : a.embedding = Z.strip.comp (S.map a.twist) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext p
  obtain ⟨⟨x, y⟩, w⟩ := p
  change _ = (S.map a.twist).f (Z.strip.f _)
  rw [Z.fixed]
  have s := a.angle_eq x y w
  have c := S.chart a.twist (x, Circle.exp y.val) w
  rw [a.neg] at c
  refine Prod.ext (s.1.trans c.1.symm) (Subtype.ext ?_)
  rw [s.2, c.2]
  norm_num

private lemma objects_equiv {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    {a b} (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B a)
      (G : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B b)
    (e : CategoryTheory.BigradedDG.Morita.DerivedEquivalence F.bimodule G.bimodule) (i) :
    B.bundled.Isomorphic (a i) (b i) :=
  let r : CategoryTheory.BigradedDG.Morita.Bimodule.RepresentsRow (F.mark i) :=
    ⟨F.degree_mark _, F.universal _⟩
  let s : CategoryTheory.BigradedDG.Morita.Bimodule.RepresentsRow (G.mark i) :=
    ⟨G.degree_mark _, G.universal _⟩
  (s.compare_right (r.map e)).choose.isIsomorphic

lemma through_sends (t : TorusMatrix) (x : LocalizedCable.torusCategory R) :
    (pushforward R .lifted torusModelCylinder torusModelCylinder (S.map t) ≫ᵥ localizationToHull S).Represents x
      ((S.through t).act.obj ((S.slot.toPerfect H).obj x)) := by
  let e := S.through t
  exact PointedFunctor.represents_compose (pushforward_sends ..)
    ((localizationToHull_sends S _).change_right
      ((objects_equiv _ _ e.extendsAct.some x).symm))

lemma via_zone (k : AnnularModelAt R rail models .lifted) (w : Word .lifted) :
    (pushforward R .lifted annulusModelCylinder torusModelCylinder Z.strip).Represents (k.words.obj w)
      ((onTorus Z R k.words).obj w) := by
  have eq :
      (onTorus Z R k.words).obj w = (R.emptyBoundaryOps.one .lifted annulusModelCylinder torusModelCylinder Z.strip).obj (k.words.obj w) := by
    by_cases h : w.n = 0
    · simp only [WordRealization.obj, h, ite_true]
      exact (R.emptyBoundaryOps.unary_empty ..).symm
    · simp only [WordRealization.obj, onTorus, ite_eq_right h]
  rw [eq]
  exact pushforward_sends ..

variable {S}

def GeneratedByLines (T : TorusLines S) (k : AnnularModelAt R rail models .lifted) :=
  ∀ w : Word .lifted, S.category.RetractOfShifts ((S.slot.toPerfect H).obj
      ((onTorus Z R k.words).obj w))
    (fun y d => d = 0 ∧ ∃ v, y = T.labelObject v)

variable {Z} {T : TorusLines S} {k : AnnularModelAt R rail models .lifted}

lemma tile_vac (T : TorusLines S) (i) :
    T.labelObject i = (localizedHull S).basepoint ∨ Subsingleton (S.category.cohomology
        (T.labelObject i) (localizedHull S).basepoint) := by
  by_cases h : i = 0
  · exact Or.inl (h.symm ▸ T.zero)
  · right
    change Subsingleton (S.category.cohomology _ S.unit)
    rw [← T.zero]
    exact (T.orth i 0 (by simp [EqualUpToSign, h])).1

lemma GeneratedByLines.bounded_core (l : GeneratedByLines Z T k) (w : Word .lifted)
    (t : TorusMatrix) :
    (localizedHull S).GeneratedByBasepointAndOrthogonal ((S.through t).act.obj
      ((S.slot.toPerfect H).obj ((onTorus Z R k.words).obj w))) := by
  refine ((l w).map (S.through t).act).trans ?_
  rintro _ _ ⟨_, ⟨rfl, i, rfl⟩, rfl⟩
  exact (T.turn t i).use ⟨tile_vac T _, add_zero _⟩

lemma GeneratedByLines.bounded_inserted_core (D : CategoryAction R .lifted)
    (l : GeneratedByLines Z T k) (a : AnnulusAttachment) (w : Word .lifted)
      (x : LocalizedCable.torusCategory R)
    (s : (pushforward R .lifted annulusModelCylinder torusModelCylinder a.embedding).Represents (k.words.obj w) x) :
    ∃ y, (localizationToHull S).Represents x y ∧ (localizedHull S).GeneratedByBasepointAndOrthogonal
      y := by
  refine ⟨_, ?_, l.bounded_core w a.twist⟩
  apply s.compose_iff.mp
  rw [← PointedFunctor.kernel_compose, core_placement_eq S Z,
      pushforward_comp D annulusModelCylinder torusModelCylinder torusModelCylinder, PointedFunctor.assoc]
  exact PointedFunctor.represents_compose (via_zone Z k w) (through_sends S a.twist _)

def pairedInsertionMap (a : AnnulusAttachment) :=
  postpose (halves models.annulus) a.embedding

lemma pair_send (D : CategoryAction R .lifted) (k : AnnularModelAt R rail models .lifted)
    (a : AnnulusAttachment) (v w : Word .lifted) (x : LocalizedCable.torusCategory R)
    (s : (binaryPushforward R .lifted annulusModelCylinder annulusModelCylinder torusModelCylinder
          (pairedInsertionMap a)).Represents
      (k.words.obj v, k.words.obj w) x) :
    (pushforward R .lifted annulusModelCylinder torusModelCylinder a.embedding).Represents
      (k.words.obj (v.append w)) x := by
  have r := (stack_sends R rail .lifted models.annulus (k.words.obj v) (k.words.obj w)).change_right
    ⟨k.tensorIso.app v w⟩
  erw [pairedInsertionMap, binaryPushforward_post D annulusModelCylinder annulusModelCylinder annulusModelCylinder
      torusModelCylinder] at s
  exact r.compose_iff.mp s

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere
