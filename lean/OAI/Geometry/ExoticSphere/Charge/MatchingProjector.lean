import OAI.CategoryTheory.BigradedDG.Morita.KernelRigidity
import OAI.CategoryTheory.BigradedDG.Morita.OppositeKernels
import OAI.CategoryTheory.BigradedDG.Morita.PairingWithCycles
import OAI.Geometry.ExoticSphere.Charge.CapProjection
import OAI.Geometry.ExoticSphere.Charge.MatchingCoefficients
import OAI.Geometry.ExoticSphere.Charge.SlotProjectors
import OAI.Geometry.ExoticSphere.Charge.TensorRetracts

/-!
The unit retract makes restriction through the localization a projector. We use common denominators
to identify its action on the matching.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.ExteriorAction
open OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.Pointed.KernelClass

lemma HasUnitRetract.projector {X S : PointedCategory}
    {D : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {f : PointedFunctor S X} {d : PointedFunctor S (alg D)}
    (h : HasUnitRetract f d) (hf : f.FullyFaithful)
    (hd : d.rightAdjoint ≫ᶜ d.kernel = unit _) :
    (restrictionProjector f d).Projector := by
  refine Rigid.projector ?_ (restrictionProjector_sq hf hd) h
  apply Rigid.prepend_rightAdjoint _ hf
  have hu := rigid_unit D
  rw [← assoc]
  apply Rigid.append_kernel _ hf
  simpa only [unit_compose] using
    (hu.append_rightAdjoint hu hd).prepend_kernel hu hd

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence Collar
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

section

variable {A : Morita.DGAlgebra} {P Q : Morita.PointedLeftModule A ()}
  {D : Set (Morita.AlgebraCohomology A)}

lemma LocalizesLeft.iff (p : Morita.PointedMap P Q) :
    LocalizesLeft D p ↔ p.map.LocalizesLeft (Morita.constantFamilies D) := by
  constructor
  · intro h i j
    exact {
      action_bijective s hs := h.action_bijective (s ()) hs
      kernel_torsion x hx :=
        let ⟨s, hs, e⟩ := h.kernel_torsion x hx
        ⟨fun _ => s, hs, e⟩
      clearsDenominators y :=
        let ⟨s, hs, x, e⟩ := h.clearsDenominators y
        ⟨fun _ => s, hs, x, e⟩
    }
  · intro h
    exact {
      action_bijective s hs := (h () ()).action_bijective (fun _ => s) hs
      kernel_torsion x hx :=
        let ⟨s, hs, e⟩ := (h () ()).kernel_torsion x hx
        ⟨s (), hs, e⟩
      clearsDenominators y :=
        let ⟨s, hs, x, e⟩ := (h () ()).clearsDenominators y
        ⟨s (), hs, x, e⟩
    }

lemma localizesLeft_iff :
    (∃ p : Morita.PointedMap P Q, LocalizesLeft D p) ↔ KernelClass.LocalizesLeft
      (Morita.constantFamilies D) P.kernelClass Q.kernelClass := by
  simp only [LocalizesLeft.iff, KernelClass.localizesLeft_iff]

end

attribute [local irreducible] Morita.tensorFamily matchMap Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.pointed

variable {S E : Morita.DGAlgebra}

namespace ParameterLocalization

variable (f : ParameterLocalization S E) (b : Morita.FractionCalculus)

abbrev matchMap := (ExteriorAction.matchMap f.w).pointed ()

abbrev localizedAlgebra := alg (f.matchLocalization b).target

abbrev completion := (f.matchLocalization b).map.pointed ()

abbrev localizedMap := (f.localizedArrow b).pointed ()

lemma through_eq : f.localizedMap b = f.matchMap ≫ᵥ f.completion b :=
  PointedFunctor.then_pointedFunctor ..

lemma cancel_first {Y : PointedCategory} (c d : KernelClass (alg (matchingAlgebra E)) Y)
    (e : f.matchMap.kernel ≫ᶜ c = f.matchMap.kernel ≫ᶜ d) (b : Morita.FractionCalculus) :
    c = d := by
  have w : f.matchMap.rightAdjoint ≫ᶜ f.matchMap.kernel = KernelClass.unit _ :=
    f.loc_restrictionProjector.counit_eq_id b ()
  rw [← KernelClass.unit_compose c, ← KernelClass.unit_compose d, ← w, KernelClass.assoc, e,
      KernelClass.assoc]

end ParameterLocalization

attribute [local irreducible] ParameterLocalization.matchLocalization

variable {A : Morita.DGAlgebra} {f : ParameterLocalization S E}
variable {q : Morita.PointedLeftModule (matchingAlgebra E) ()}
  {μ : Morita.AlgebraMorphism (matchingAlgebra S) A} {H : Morita.PointedLeftModule A ()}

namespace CommonLocalization

variable (d : CommonLocalization f.w f.t₀ q μ H)
include d

lemma evaluate_eq : d.evaluate = f.sourceEvaluation :=
  MvPolynomial.algHom_ext fun i => (d.pins i).trans (f.evaluate_X i).symm

lemma common_denominators (b : Morita.FractionCalculus) :
    KernelClass.LocalizesLeft f.sourceDenominators (μ.pointedBimodule.comp H).kernelClass
      (f.matchMap.kernel ≫ᶜ q.kernelClass) := by
  have x := localizesLeft_iff.mp ⟨_, d.toH_localizesLeft⟩
  have y := localizesLeft_iff.mp ⟨_, d.toQ_localizesLeft⟩
  rw [d.evaluate_eq] at x y
  rw [ParameterLocalization.matchMap, PointedFunctor.kernel_pointedFunctor, ← KernelClass.comp_eq]
  exact (f.loc_direct b).localizationL_shift b (fun _ h => Set.image_mono denominators_handleD h) x
    y

lemma localized_eq (b : Morita.FractionCalculus) :
    (f.completion b).kernel ≫ᶜ (f.localizedMap b).rightAdjoint ≫ᶜ
      (μ.pointedBimodule.comp H).kernelClass
      = q.kernelClass := by
  refine f.cancel_first _ _ ?_ b
  rw [← KernelClass.assoc, ← PointedFunctor.kernel_compose, ← ParameterLocalization.through_eq]
  exact ((f.loc_direct b).localizationL_iff b).mp (d.common_denominators b)

end CommonLocalization
end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere

/-! All slot cells have a clear pass at individual localization, by the torus lines orthogonal
blocks. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Skein.EnhancedSewing AnnularWords Decomposition Incidence Collar

section labelled

variable {A B C D : Morita.DGAlgebra}

def vacuumInclusion (X : PointedCategory) {A : Morita.DGAlgebra} (h : A = X.basepointEnd) :
    PointedFunctor (alg A) X :=
  h.symm ▸ X.basepointInclusion

def VacuumLocal (X : PointedCategory) (d : Morita.AlgebraMorphism A C) : Prop :=
  ∃ h : A = X.basepointEnd, HasUnitRetract (vacuumInclusion X h) (d.pointed ())

variable {X Y : PointedCategory}

lemma vacuumLocal_iff (d : Morita.AlgebraMorphism A C) (h : A = X.basepointEnd) :
    VacuumLocal X d ↔ HasUnitRetract (vacuumInclusion X h) (d.pointed ()) :=
  ⟨fun ⟨_, k⟩ => k, fun k => ⟨h, k⟩⟩

lemma VacuumLocal.prod {d : Morita.AlgebraMorphism A C} {e : Morita.AlgebraMorphism B D}
    (h : VacuumLocal X d) (k : VacuumLocal Y e) : VacuumLocal (X.tensor Y)
      (Morita.AlgebraMorphism.prod d e) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, k⟩ := k
  exact ⟨rfl, h.prod k⟩

attribute [local irreducible] Morita.AlgebraMorphism.prod Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.pointed PointedFunctor.of HasUnitRetract

lemma VacuumLocal.tensorFamily {ι : Type} {A C : ι → Morita.DGAlgebra} {X : ι → PointedCategory}
    (d : ∀ i, Morita.AlgebraMorphism (A i) (C i)) (h : ∀ i, VacuumLocal (X i) (d i)) (l : List ι) :
    VacuumLocal ⟨_, Skein.VacuumPlacement.VacuumData.objectProduct (fun i => (X i).category)
        (fun i => (X i).basepoint) l⟩ (Morita.tensorMapList d l) := by
  induction l with
  | nil => exact ⟨rfl, HasUnitRetract.empty atObjectUnit⟩
  | cons i l ih => exact without_expected_type (h i).prod ih

end labelled

variable {m : Models} {R : PhasedCategories}

abbrev PointedProduct (X : Skein.VacuumPlacement.VacuumData R .lifted) : PointedCategory :=
  ⟨X.category, X.vac⟩

variable {D : Morita.DGAlgebra} (w : Morita.AlgebraMorphism (vacuumEnd m R) D)

abbrev src (m : Models) (R : PhasedCategories) :=
  atObject (torusCategory m R).underlying emptyTangle

lemma vacuumLocal_group (h : VacuumLocal (src m R) w) (ι : Type) [Fintype ι] :
    VacuumLocal (PointedProduct (Skein.VacuumPlacement.VacuumData.ofFamily R .lifted
          (fun _ : ι => m.torus.cylinder)))
      (Morita.tensorMapFamily (fun _ : ι => w)) :=
  VacuumLocal.tensorFamily (fun _ => w) (fun _ => h) _

lemma vacuumLocal_chamberProduct (h : VacuumLocal (src m R) w) :
    VacuumLocal (PointedProduct (chamberProduct R m)) (matchMap w) :=
  without_expected_type (vacuumLocal_group w h (Fin 9)).prod (vacuumLocal_group w h (Fin 2))

variable {r : HeightSplitting}

namespace ChamberEquivalence

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.pointed
  PointedFunctor.of HasUnitRetract matchMap

variable (d : ChamberEquivalence R m r)

def chamberMap : PointedFunctor (PointedProduct (chamberProduct R m)) (pointedMatch R r) :=
  PointedFunctor.of _ _ d.chamber d.vacuum_eq

lemma chamberMap_iso : d.chamberMap.IsEquivalence := by
  exact ⟨(PointedFunctor.fullyFaithful_of ..).mpr d.fullyFaithful,
    (PointedFunctor.essentiallySurjective_of_represents d.chamberMap d.obj
      (PointedFunctor.represents_of (X := PointedProduct (chamberProduct R m)) (Y := pointedMatch R r) d.chamber d.vacuum_eq)).mpr d.essentiallySurjective⟩

def join : PointedFunctor (alg (matchingAlgebra (vacuumEnd m R))) (pointedMatch R r) :=
  d.μ.pointed () ≫ᵥ (pointedMatch R r).basepointInclusion

private theorem square {X Y : PointedCategory} {A : Morita.DGAlgebra} (h : A = X.basepointEnd)
    {a : X → Y} (F : Morita.QuasiFunctor X.A Y.A a) (e : a X.basepoint = Y.basepoint) :
    (show Morita.AlgebraMorphism A Y.basepointEnd from h.symm ▸ F.toEnd _ _ e).pointed
      () ≫ᵥ Y.basepointInclusion =
      (vacuumInclusion X h) ≫ᵥ PointedFunctor.of X Y F e := by
  subst A
  have H := (PointedFunctor.of X Y F e).onBasepointEnd_basepointInclusion
  rw [PointedFunctor.onBasepointEnd_of,
      Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism] at H
  exact H

lemma join_eq :
    d.join =
      (vacuumInclusion (PointedProduct (chamberProduct R m)) chamberProduct_vac) ≫ᵥ d.chamberMap :=
  square (X := PointedProduct (chamberProduct R m)) (Y := pointedMatch R r) chamberProduct_vac
    d.chamber d.vacuum_eq

private lemma corner_fullyFaithful {X : PointedCategory} {A : Morita.DGAlgebra}
    (h : A = X.basepointEnd) :
    (vacuumInclusion X h).FullyFaithful := by
  subst A
  exact X.fullyFaithful_basepointInclusion

lemma join_fullyFaithful : d.join.FullyFaithful := by
  rw [join_eq]
  exact (corner_fullyFaithful (X := PointedProduct (chamberProduct R m)) chamberProduct_vac).compose
    d.chamberMap_iso.fullyFaithful

variable {H : Morita.PerfectHulls} {b : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd m R)
    ()}
variable {S : AnnularAction H b pin}

lemma hasUnitRetract_join (p : Morita.FractionCalculus) (T : TorusLines S) :
    HasUnitRetract d.join ((matchMap (S.slot.endMap emptyTangle)).pointed ()) := by
  rw [join_eq]
  have h : VacuumLocal (src m R) (S.slot.endMap emptyTangle) := ⟨rfl, hasUnitRetract_slot p T⟩
  have e :=
    (vacuumLocal_iff _ (X := PointedProduct (chamberProduct R m)) chamberProduct_vac).mp
      (vacuumLocal_chamberProduct _ h)
  exact e.postcomp _ d.chamberMap_iso.morita.rightAdjoint_kernel

end ChamberEquivalence

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.ExoticSphere.Incidence
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
  OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Sweep
  OAI.Geometry.ExoticSphere.Charge.Collar OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

section Alg

variable {A B C S W T : Morita.DGAlgebra}
variable {f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S W}
  {p : MatchingAction f.t} {τ : Slot → Morita.AlgebraMorphism S T.op}

attribute [local irreducible]
  Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.matchLocalization
  KernelClass.compose KernelClass.oppositeModule Morita.QuasiFunctor.rightAdjointData

lemma Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_eq (F : Morita.AlgebraMorphism A B) :
    F.pointedKernel.kernelClass = (F.pointed ()).kernel :=
  (PointedFunctor.kernel_pointedFunctor F ()).symm

lemma Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology (F : Morita.AlgebraMorphism A B) :
    F.algebraHomologyMap = F.algebraClass.onCohomology := rfl

lemma Geometry.ExoticSphere.Charge.ExteriorAction.back_pt {F : Morita.AlgebraMorphism A B}
    (d : Morita.RightAdjoint F) :
    (F.pointed ()).rightAdjoint = d.pointedBimodule.kernelClass :=
      PointedFunctor.rightAdjoint_pointedFunctor d ()

attribute [local irreducible] Morita.QuasiFunctor.pointed Morita.QuasiFunctor.algebraClass
  Morita.QuasiFunctor.pointedKernel
  Morita.PointedBimodule.kernelClass

lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.delta_on
    {P : Morita.AlgebraBimodule.Marked T (matchingAlgebra W)}
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f p τ P)
      (q : Morita.PointedLeftModule (matchingAlgebra W) ())
    (v : Slot → Morita.AlgebraMorphism W A)
    (n : Morita.PointedRightModule A ()) (track : Morita.AlgebraMorphismClass T.op A)
    (read : n.kernelClass ≫ᶜ track.asPointedFunctor.rightAdjoint =
        (P.kernelClass ≫ᶜ q.kernelClass).oppositeModule)
    (slot : ∀ s, ((τ s).algebraClass ≫ₜ track).onCohomology =
        (f.w.algebraClass ≫ₜ (v s).algebraClass).onCohomology) :
    p.MatchedCapDecomposition v q n := by
  induction track using ind with | ofAlgebraClass F =>
  rw [asPointedFunctor_ofMorphism, Geometry.ExoticSphere.Charge.ExteriorAction.back_pt
      F.rightAdjointData, ← KernelClass.comp_eq, ← KernelClass.comp_eq,
    ← KernelClass.oppositeModule_eq] at read
  apply h.matchedCapDecomposition q v F.rightAdjointData n (KernelClass.eq_iff.mp read.symm).some
  intro s a
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology,
      Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology,
      Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology,
      Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology, ← comp_onCohomology, slot,
      comp_onCohomology]

def Geometry.ExoticSphere.Charge.ExteriorAction.InvertsSlot
    (u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology T.op)
    (z : KernelClass atObjectUnit (alg T.op)) : Prop :=
  ∃ (a : Morita.PointedRightModule T.op ()) (_ : a.kernelClass = z),
    ∀ r ∈ Morita.NonvanishingPolynomials slotCap, Function.Bijective fun x => a.rightAction x
      (u r).val

lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.invertsSlot
    {P : Morita.AlgebraBimodule.Marked T (matchingAlgebra W)}
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f p τ P)
    (b : Morita.FractionCalculus) {u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology
        T.op} (k : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables f τ u)
    (tail : KernelClass (f.localizedAlgebra b) atObjectUnit) :
    Geometry.ExoticSphere.Charge.ExteriorAction.InvertsSlot u (P.kernelClass ≫ᶜ
        (f.completion b).kernel ≫ᶜ tail).oppositeModule := by
  rw [← tail.rep_eq, ← KernelClass.assoc,
      Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.completion,
      ← Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_eq, ← KernelClass.comp_eq,
    ← KernelClass.comp_eq, ← KernelClass.oppositeModule_eq]
  exact ⟨_, rfl, fun r m => Morita.PointedBimodule.opClass_leftAction_bijective _ (k.gr r)
    (Morita.PointedBimodule.leftAction_comp_bijective _ _ ((Geometry.ExoticSphere.Charge.ExteriorAction.resolve T).map_degree (k.gr r)) (h.bij b k m))⟩

def Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing
    (f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S W)
    (p : MatchingAction f.t) (τ : Slot → Morita.AlgebraMorphism S T.op)
    (b : Morita.FractionCalculus) (q : Morita.PointedLeftModule (matchingAlgebra W) ())
      (z : KernelClass atObjectUnit (alg T.op)) : Prop :=
  ∃ (P : Morita.AlgebraBimodule.Marked T (matchingAlgebra W)) (tail : KernelClass
      (f.localizedAlgebra b) atObjectUnit),
    Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f p τ P ∧ q.kernelClass =
      (f.completion b).kernel ≫ᶜ tail ∧
    z = (P.kernelClass ≫ᶜ q.kernelClass).oppositeModule

variable {b : Morita.FractionCalculus} {q : Morita.PointedLeftModule (matchingAlgebra W) ()}
  {z : KernelClass atObjectUnit (alg T.op)}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing.matchedCapDecomposition
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing f p τ b q z)
    (v : Slot → Morita.AlgebraMorphism W A)
    (n : Morita.PointedRightModule A ()) (track : Morita.AlgebraMorphismClass T.op A)
    (read : n.kernelClass ≫ᶜ track.asPointedFunctor.rightAdjoint = z)
    (slot : ∀ s, ((τ s).algebraClass ≫ₜ track).onCohomology =
        (f.w.algebraClass ≫ₜ (v s).algebraClass).onCohomology) :
    p.MatchedCapDecomposition v q n := by
  obtain ⟨_, _, s, _, rfl⟩ := h
  exact s.delta_on q v n track read slot

lemma Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing.invertsSlot
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing f p τ b q z)
    {u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology T.op}
      (k : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables f τ u) :
    Geometry.ExoticSphere.Charge.ExteriorAction.InvertsSlot u z := by
  obtain ⟨_, _, s, e, rfl⟩ := h
  rw [e]
  exact s.invertsSlot b k _

lemma Geometry.ExoticSphere.Charge.ExteriorAction.localizedPairing_restrictionProjector
    {X : PointedCategory}
    (j : PointedFunctor (alg (matchingAlgebra S)) X)
    (g : KernelClass (alg T) X) (h : KernelClass X atObjectUnit)
    (light : ∀ P : Morita.AlgebraBimodule.Marked T (matchingAlgebra S), P.kernelClass =
        g ≫ᶜ j.rightAdjoint →
      Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f p τ (P.comp (Geometry.ExoticSphere.Charge.ExteriorAction.matchMap f.w).pointedKernel))
    (dawn : (f.completion b).kernel ≫ᶜ (f.localizedMap b).rightAdjoint ≫ᶜ j.kernel ≫ᶜ h =
        q.kernelClass) :
    Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedPairing f p τ b q
      (g ≫ᶜ Geometry.ExoticSphere.Charge.ExteriorAction.restrictionProjector j
        (f.localizedMap b) ≫ᶜ h).oppositeModule := by
  refine ⟨_, _, light _ (g ≫ᶜ j.rightAdjoint).rep_eq, dawn.symm, ?_⟩
  rw [KernelClass.comp_eq, KernelClass.rep_eq,
      Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_eq, ← dawn,
      Geometry.ExoticSphere.Charge.ExteriorAction.restrictionProjector,
    ← Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.matchMap]
  simp only [f.through_eq, PointedFunctor.kernel_compose, KernelClass.assoc]

lemma Geometry.ExoticSphere.Charge.ExteriorAction.through_projector {X : PointedCategory}
    (j : PointedFunctor (alg (matchingAlgebra S)) X) (ff : j.FullyFaithful)
    (ok : Geometry.ExoticSphere.Charge.ExteriorAction.HasUnitRetract j f.matchMap)
      (b : Morita.FractionCalculus) :
    (Geometry.ExoticSphere.Charge.ExteriorAction.restrictionProjector j
        (f.localizedMap b)).Projector :=
  Geometry.ExoticSphere.Charge.ExteriorAction.HasUnitRetract.projector (by rw [f.through_eq]; exact ok.extend _) ff
    ((f.loc_direct b).counit_eq_id b ())

variable {X N D : Morita.DGAlgebra} {iv : Morita.AlgebraMorphism N X.op}
  {R : Morita.AlgebraMorphism N A}
  {G : Morita.PointedLeftModule A ()} {Z : Morita.AlgebraMorphism T A}

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.RestrictionPair.reflect
    (u : Morita.AlgebraBimodule.Marked T X)
    (h : Morita.AlgebraBimodule.RestrictionPair (iv.pointedKernel.comp u.op) R G Z)
    (μ : Morita.AlgebraMorphism D X) (r : Morita.RightAdjoint μ) (k : Morita.AlgebraMorphism D.op N)
    (compat : Morita.PointedEquivalence ((k.compose iv).pointedBimodule) r.pointedBimodule.op)
    (P : Morita.AlgebraBimodule.Marked T D)
    (pair : P.kernelClass = u.kernelClass ≫ᶜ (μ.pointed ()).rightAdjoint) :
    Morita.AlgebraBimodule.RestrictionPair P.op (k.compose R) G Z := by
  have c :
      (k.pointedKernel.comp iv.pointedKernel).kernelClass = r.pointedBimodule.op.kernelClass := by
    rw [← Morita.QuasiFunctor.composePointedBimodule]
    unfold Morita.QuasiFunctor.pointedKernel
    exact KernelClass.eq_of compat
  apply (h.pre k).transfer
  exact (KernelClass.eq_iff.mp (by
    rw [KernelClass.transpose_eq P, pair, KernelClass.transpose_compose,
        Geometry.ExoticSphere.Charge.ExteriorAction.back_pt r,
      ← KernelClass.transpose_eq, ← c, KernelClass.comp_eq, KernelClass.comp_eq,
      KernelClass.comp_eq, KernelClass.transpose_eq, KernelClass.assoc])).some

lemma Geometry.ExoticSphere.Charge.ExteriorAction.pt_entry (v : Morita.AlgebraMorphism D C)
    (t : Morita.AlgebraMorphism C A) (a : Morita.PointedLeftModule A ()) :
    ((v.compose t).pointedBimodule.comp a).kernelClass =
      (v.pointed ()).kernel ≫ᶜ (t.pointedBimodule.comp a).kernelClass := by
  rw [PointedFunctor.kernel_pointedFunctor]
  have k : (v.compose t).pointedBimodule = v.pointedBimodule.comp t.pointedBimodule := rfl
  rw [k, KernelClass.comp_eq, KernelClass.comp_eq, KernelClass.comp_eq]
  exact KernelClass.assoc ..

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.RestrictionPair.atPair
    (v : Morita.AlgebraMorphism (N ▪ T) A) (u : Morita.AlgebraBimodule.Marked T X)
    (h : (Geometry.ExoticSphere.Charge.ExteriorAction.restrictPair iv u).kernelClass =
        (Geometry.ExoticSphere.Charge.ExteriorAction.restrictLeftModule v G).kernelClass) :
    Morita.AlgebraBimodule.RestrictionPair (iv.pointedKernel.comp u.op)
      ((Morita.includeLeft N T).compose v) G ((Morita.includeRight N T).compose v) := by
  apply Morita.AlgebraBimodule.RestrictionPair.joined v
  unfold Morita.QuasiFunctor.pointedKernel
  exact (KernelClass.eq_iff.mp h.symm).some

end Alg

lemma Geometry.ExoticSphere.Charge.ExteriorAction.separate_good
    (L : Set Geometry.ExoticSphere.Incidence.Seam) :
    Geometry.ExoticSphere.Charge.Collar.denominators L ⊆ Morita.NonvanishingPolynomials slotCap := by
  apply (Submonoid.closure_le (S := Morita.NonvanishingPolynomials.asSubmonoid slotCap)).mpr
  simp only [Set.iUnion_subset_iff]
  rintro i _ _ ⟨p, m, rfl⟩
  exact (Morita.NonvanishingPolynomials.rename_iff ..).mpr m

variable {m : Models} {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}
variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()}
variable {F : CollarData H rail pin P}
variable {w : Slot → TorusCollar m r.positiveBoundary}
variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {d : Geometry.ExoticSphere.Charge.ExteriorAction.BoundaryMap R r}
  {v : Geometry.ExoticSphere.Charge.ExteriorAction.SlotEmbedding m P}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.oppositeRight_eq
    (z : KernelClass (alg (Geometry.ExoticSphere.Charge.ExteriorAction.slotAlgebra R r))
      atObjectUnit) :
    Geometry.ExoticSphere.Charge.ExteriorAction.oppositeRight z = z.oppositeModule := by
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.oppositeRight, KernelClass.oppositeModule_eq,
      KernelClass.rep_eq]

def Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedSquare.respectsVariablesEvaluation
    (b : Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedSquare N v d) :
    Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology
      (Geometry.ExoticSphere.Charge.ExteriorAction.slotAlgebra R r).op :=
  d.isoT.inv.algebraMap.comp b.slotEvaluation

def Geometry.ExoticSphere.Charge.ExteriorAction.evaluationOfAction (F : CollarData H rail pin P)
    (hs : CentralDegreeZero (Morita.toEnd pin.val)) :
      Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization
      (vacuumEnd m R) F.annular.algebra where
  evaluate := F.annular.slot.endEval emptyTangle
  w := F.annular.slot.endMap emptyTangle
  central := by
    rw [show F.annular.slot.endEval emptyTangle _ = Morita.toEnd pin.val from F.annular.pinned]
    exact hs
  localization := F.annular.slot.endMap_isLocalization emptyTangle

variable (hs : CentralDegreeZero (Morita.toEnd pin.val))

lemma Geometry.ExoticSphere.Charge.ExteriorAction.evaluation_pin :
    (Geometry.ExoticSphere.Charge.ExteriorAction.evaluationOfAction F hs).t₀.val = pin.val :=
  F.annular.pinned

lemma Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedSquare.respectsVariables
    (b : Geometry.ExoticSphere.Charge.ExteriorAction.LocalizedSquare N v d) :
    Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables
      (Geometry.ExoticSphere.Charge.ExteriorAction.evaluationOfAction F hs)
      (v.τ R) b.respectsVariablesEvaluation := by
  intro s
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.evaluation_pin,
      Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_eq_onCohomology, respectsVariablesEvaluation,
      AlgHom.comp_apply, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.algebraMap_cls,
    ← b.slotCompatibility, Geometry.ExoticSphere.Charge.ExteriorAction.BoundaryMap.slotRaw, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_onCohomology, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_onCohomology, d.isoT.left, id_onCohomology]

variable {K : Geometry.Skein.BallOperations} {Q : FilmEvaluation K R}
  {s : Geometry.ExoticSphere.Detection.SewnEvaluation Q}
variable {bars : BarDecomposition P} {c : CapDecomposition bars} {e : EastCharts c}
variable {σ : Geometry.ExoticSphere.Width.PageRows R e}
  {β : Geometry.ExoticSphere.Width.PageLocalization s e σ}

namespace Geometry.ExoticSphere.Charge.ExteriorAction.CapProjection

variable (a : CapProjection β d)

def capBimodule :
    Morita.AlgebraBimodule.Marked (slotAlgebra R r) (vacuumAlgebra R (matchChamber r)) :=
  (a.cap ≫ᶜ (pointedMatch R r).basepointInclusion.rightAdjoint).rep

attribute [local irreducible] Morita.AlgebraBimodule.RestrictionPair Morita.QuasiFunctor.compose
  Morita.includeLeft Morita.includeRight capEval Morita.PointedBimodule.kernelClass vacuumFoot

lemma slotRestriction :
    Morita.AlgebraBimodule.RestrictionPair (A := capAlgebra R r) (N := vacuumAlgebra R
        (matchChamber r).neg) (T := slotAlgebra R r)
    ((invVac R (matchChamber r)).pointedKernel.comp a.capBimodule.op)
    (matchToCap s r) (capEval s e) (slotsToCap s r) := by
  refine Morita.AlgebraBimodule.RestrictionPair.atPair (A := capAlgebra R r) (T := slotAlgebra R r)
    (N := vacuumAlgebra R (matchChamber r).neg) (X := vacuumAlgebra R (matchChamber r))
    (iv := invVac R (matchChamber r)) (G := capEval s e)
    (capInclusion s r) a.capBimodule ?_
  have k := a.match_cap
  rw [capView, capRead] at k
  rw [capBimodule]
  exact k

variable {h : HandleCoefficients F bars} {u : CableCoefficient F}
  {p : MatchingAction F.annular.parameter}
variable (k : MatchComparison β v h u p)

attribute [local irreducible] Morita.QuasiFunctor.pointedKernel ChamberEquivalence.μ invVac
  barModuleEval KernelClass.compose Morita.QuasiFunctor.pointed

lemma slotRestriction_pair (P : Morita.AlgebraBimodule.Marked (slotAlgebra R r)
      (matchingAlgebra (vacuumEnd m R)))
    (pair : P.kernelClass = a.cap ≫ᶜ k.meet.join.rightAdjoint) :
    Morita.AlgebraBimodule.RestrictionPair P.op (k.μNeg.compose (matchToCap s r)) (capEval s e)
      (slotsToCap s r) := by
  obtain ⟨_, ⟨e'⟩⟩ := k.compat
  refine Morita.AlgebraBimodule.RestrictionPair.reflect a.capBimodule a.slotRestriction k.meet.μ _ _
    e' P ?_
  rw [pair, ChamberEquivalence.join, PointedFunctor.rightAdjoint_compose, capBimodule,
      KernelClass.rep_eq, KernelClass.assoc]

lemma barModule_pair :
    k.meet.join.kernel ≫ᶜ a.barModule =
      ((k.meet.μ.compose (matchToBar s r)).pointedBimodule.comp (barModuleEval β)).kernelClass := by
  rw [ChamberEquivalence.join, PointedFunctor.kernel_compose, KernelClass.assoc, a.match_barModule,
      pt_entry, barModuleRead]

attribute [local irreducible] DiagonalCompatibility SlotActions LocalizedPairing
  MatchingAction.capMap Morita.tensorFamily ParameterLocalization.matchLocalization

lemma localizedPairing (b : Morita.FractionCalculus) :
    LocalizedPairing (evaluationOfAction F hs) p (v.τ R) b (pageCoefficient h u)
      (oppositeRight (a.cap ≫ᶜ restrictionProjector k.meet.join
            ((evaluationOfAction F hs).localizedMap b) ≫ᶜ a.barModule)) := by
  rw [oppositeRight_eq]
  apply localizedPairing_restrictionProjector
  · intro P pair
    exact DiagonalCompatibility.slotActions k.compatible (a.slotRestriction_pair k P pair) b
  · rw [a.barModule_pair k]
    exact CommonLocalization.localized_eq (f := evaluationOfAction F hs) k.localization b

def realizesProjection (rail : CylinderOps) (w : Slot → TorusCollar m r.positiveBoundary)
    (β : Width.PageLocalization s e σ) :
    Morita.PointedRightModule (ZeroWidthSubcategory R rail w) (emptyThinWire R rail w) :=
  Morita.restrictRight (underlyingWire _ w) (emptyThinWire R rail w) β.easternModule

private lemma end_sub {I J : Type} {B : Morita.IndexedCategory J} (f : I → J) (i : I)
    (z : Morita.PointedRightModule B (f i)) :
    Morita.atEndRight (Morita.restrictRight f i z) = Morita.atEndRight z := rfl

lemma end_realizesProjection :
    Morita.atEndRight (realizesProjection rail w β) = rightCapModule β := by
  rw [rightCapModule, realizesProjection, end_sub]
  rfl

end Geometry.ExoticSphere.Charge.ExteriorAction.CapProjection

end

end OAI
