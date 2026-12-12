import OAI.CategoryTheory.BigradedDG.Morita.Localization
import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.CableEvaluation
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
Simultaneously placing the two cable collars gives the coefficient action before and after joint
localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Cable
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open Skein.EnhancedSewing AnnularWords Decomposition Incidence Collar CableEvaluation
  Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
open Morita.AlgebraMorphismClass
open scoped Morita

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.compose Morita.tensorMapFamily
  PhasedCategories.post factorMap

variable {M : Models} {R : PhasedCategories}
variable {r : HeightSplitting} {P : SeamDecomposition r} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable (F : CollarData H b pin P)

lemma legOrder_bij : Bijective cableSlots := by
  constructor
  · change ∀ ⦃i j⦄, cableSlots i = cableSlots j → i = j
    decide
  · change ∀ d, ∃ i, cableSlots i = d
    decide

def cablePlacement :
    Placement (.ofFamily fun _ : Fin 2 => M.torus.cylinder) (.one (negativePortPiece P 7)) where
  component i := ⟨(), ((F.v 7).lay (cableSlots i)).rightEmbedding⟩
  inj := by
    rintro ⟨i, z, w⟩ ⟨j, y, t⟩ e
    have place : (((F.v 7).lay (cableSlots i)).rightEmbedding.f (z, w)) =
        (((F.v 7).lay (cableSlots j)).rightEmbedding.f (y, t)) :=
      by have := sigma_mk_injective e; exact this
    obtain ⟨h, -, hz⟩ := (F.v 7).chart (cableSlots i) z w
    obtain ⟨g, -, hy⟩ := (F.v 7).chart (cableSlots j) y t
    have through := (negativePortPiece P 7).body.collar.emb.injective
      (hz.symm.trans ((congrArg _ place).trans hy))
    have pass := (P.seamBoundary 7).equiv.injective (Prod.mk.inj through).1
    have same := legOrder_bij.1 (Prod.mk.inj pass).1
    subst j
    exact congrArg _ (((F.v 7).lay (cableSlots i)).rightEmbedding.inj place)

variable (C : AlgebraAction R .lifted)

def raw : Morita.AlgebraMorphismClass (TwoSlotAlgebra M R) (CablePortAlgebra P R) :=
  C.mapAlgebra (.ofFamily R .lifted _) (.one R .lifted _) (cablePlacement F)

lemma raw_factor (i) :
    (Morita.includePowerFactor (vacuumEnd M R) i).algebraClass ≫ₜ raw F C =
      (R.post _ _ _ ((F.v 7).lay (cableSlots i)).rightEmbedding).algebraClass :=
  C.singleComponent_inclusion _ _ (cablePlacement F) i

attribute [local irreducible] Morita.tensorFamily raw

open MvPolynomial (rename X)

lemma legOrder_mem (p : Morita.PolynomialRing (Fin 2)) :
    rename cableSlots p ∈ seamDenominators 7 ↔ p ∈ cableMatches := by
  change rename (incidentCap 7) (rename cableSlots p) ≠ 0 ↔ rename (matchCap ∘ cableMatch) p ≠ 0
  rw [MvPolynomial.rename_rename, show incidentCap 7 ∘ cableSlots = matchCap ∘
      cableMatch from funext cableSlots_pin]

lemma legOrder_image : rename cableSlots '' cableMatches = seamDenominators 7 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; exact (legOrder_mem p).2 hp
  · intro y hy
    obtain ⟨p, rfl⟩ := MvPolynomial.rename_surjective _ legOrder_bij.2 y
    exact ⟨_, (legOrder_mem p).1 hy, rfl⟩

lemma single_good (i : Fin 2) (p : Morita.PolynomialRing Unit) (hp : p ≠ 0) :
    rename (fun _ => i) p ∈ cableMatches := by
  change rename (matchCap ∘ cableMatch) (rename (fun _ => i) p) ≠ 0
  rw [MvPolynomial.rename_rename]
  intro e
  exact hp (MvPolynomial.rename_injective ((matchCap ∘ cableMatch) ∘ (fun _ => i))
    (fun _ _ _ => rfl) (e.trans (map_zero _).symm))

abbrev slotTrace : Morita.AlgebraCohomology (vacuumEnd M R) :=
  F.annular.slot.endEval emptyTangle (X ())

variable (h : CentralDegreeZero (slotTrace F))

def sourceDenominators : Set (Morita.EndFamily (TwoSlotAlgebra M R)) :=
  Morita.constantFamilies (evalFactors _ h '' cableMatches)

def targetDenominators : Set (Morita.EndFamily (CablePortAlgebra P R)) :=
  Morita.constantFamilies ((F.v 7).vertex.endEval emptyTangle '' seamDenominators 7)

lemma raw_trace :
    (raw F C).algebraMap.comp (evalFactors (Fin 2) h) =
      ((F.v 7).vertex.endEval emptyTangle).comp (rename cableSlots) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, evalFactors_X, MvPolynomial.rename_X]
  rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_algebraMap, ← comp_algebraMap, raw_factor]
  exact (congrArg (R.post _ _ _ ((F.v 7).lay (cableSlots i)).rightEmbedding).mapCohomology
      F.annular.pinned).trans
    ((F.v 7).degreeShift (cableSlots i)).symm

lemma raw_denoms :
    (raw F C).representative.MatchesDenominators (sourceDenominators F h)
      (targetDenominators F) := by
  apply Morita.QuasiFunctor.matchesDenominators_of_image
  refine Eq.trans ?_ (congrArg (Set.image ((F.v 7).vertex.endEval emptyTangle)) legOrder_image)
  rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_algebraMap, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_representative, Set.image_image, Set.image_image]
  exact Set.image_congr (fun x _ => DFunLike.congr_fun (raw_trace F C h) x)

lemma denom_eq :
    sourceDenominators F h = Morita.generatedFamilies (evalFactors _ h '' cableMatches) := by
  refine Set.Subset.antisymm (fun _ hs => Submonoid.subset_closure hs) ?_
  intro s hs
  change s () ∈ evalFactors _ h '' cableMatches
  change s () ∈ Submonoid.closure (evalFactors _ h '' cableMatches) at hs
  refine Submonoid.closure_induction (fun _ hx => hx) ?_ ?_ hs
  · exact ⟨1, (show rename (matchCap ∘ cableMatch) (1 : Morita.PolynomialRing (Fin 2)) ≠ 0 by rw [map_one]; exact one_ne_zero), map_one _⟩
  · rintro _ _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p*q, ?_, map_mul _ _ _⟩
    change rename (matchCap ∘ cableMatch) (p*q) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hq

abbrev localizeVertex : Morita.AlgebraMorphism (CablePortAlgebra P R) (F.v 7).algebra :=
  (F.v 7).vertex.endMap emptyTangle

lemma target_loc : Morita.IsLocalization (targetDenominators F) (localizeVertex F) :=
  (F.v 7).vertex.endMap_isLocalization _

abbrev localizeSlots :
    Morita.AlgebraMorphism (TwoSlotAlgebra M R) (Morita.tensorPower F.annular.algebra (Fin 2)) :=
  Morita.tensorPowerMap _ (F.annular.slot.endMap emptyTangle)

lemma jointMap_loc (m : CableLocalization F) :
    Morita.IsLocalization (sourceDenominators F h) (factorMap F m) := by
  rw [denom_eq]
  unfold factorMap
  exact Morita.TensorPowerLocalization.of_tensorPower (F.annular.slot.endEval emptyTangle) h
    (F.annular.slot.endMap_isLocalization emptyTangle).of_generated m single_good

lemma jointMap_class (m : CableLocalization F) :
    (factorMap F m).algebraClass = (localizeSlots F).algebraClass ≫ₜ m.map.algebraClass := by
  unfold factorMap
  exact OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp ..

variable (z : Morita.FractionCalculus)

/-- A cable market. -/
def localizedPair : CableLocalization F :=
  tensorPowerLocalization z (h.localize (F.annular.slot.endMap_isLocalization emptyTangle)) _

variable (m : CableLocalization F)

def localizedExtension :
    Morita.LocalizationLift (factorMap F m) ((raw F C).representative.compose (localizeVertex F)) :=
  z.extendAlong (jointMap_loc F h m) _
    ((raw_denoms F C h).inverts (target_loc F).inverts)

def extendedMap : Morita.AlgebraMorphism m.target (F.v 7).algebra :=
  (localizedExtension F C h z m).lift

lemma extendedMap_eq :
    (factorMap F m).algebraClass ≫ₜ (extendedMap F C h z m).algebraClass =
      raw F C ≫ₜ (localizeVertex F).algebraClass :=
  calc
    _ = (raw F C).representative.algebraClass ≫ₜ (localizeVertex F).algebraClass := by
      rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq]
      exact ⟨(localizedExtension F C h z m).commutes⟩
    _ = _ := by rw [OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_representative]

attribute [local irreducible] extendedMap

def cableAction : CableCoefficient F where
  map := m.map.compose (extendedMap F C h z m)
  via i := by
    rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp]
    apply (F.annular.slot.endMap_isLocalization emptyTangle).cancel_algebraClass z
    rw [← assoc, ← tensorPower_var]
    change ((Morita.includePowerFactor _ i).algebraClass ≫ₜ (localizeSlots F).algebraClass) ≫ₜ _ = _
    rw [assoc, ← assoc (localizeSlots F).algebraClass, ← jointMap_class, extendedMap_eq,
      ← assoc, raw_factor, ← ofMorphism_comp, ← ofMorphism_comp]
    exact (ofMorphism_eq.mpr ((F.v 7).compatible (cableSlots i))).symm

lemma cableAction_class :
    (cableAction F C h z m).map.algebraClass = m.map.algebraClass ≫ₜ
      (extendedMap F C h z m).algebraClass :=
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp ..

attribute [local irreducible] cableAction

def vacuumModule : KernelClass (alg (TwoSlotAlgebra M R)) atObjectUnit :=
  (raw F C).asPointedFunctor.kernel ≫ᶜ (alg (CablePortAlgebra P R)).basepointEvaluation

lemma extend_vacuum :
    ((factorMap F m).pointed ()).rightAdjoint ≫ᶜ vacuumModule F C =
      ((extendedMap F C h z m).pointed ()).kernel ≫ᶜ (alg (F.v 7).algebra).basepointEvaluation := by
  have sq := congrArg asPointedFunctor (extendedMap_eq F C h z m).symm
  simp only [asPointedFunctor_comp, asPointedFunctor_ofMorphism] at sq
  have bc := (z.bimoduleFractions (jointMap_loc F h m)).baseChangeL
    (z.bimoduleFractions (target_loc F)) (raw_denoms F C h) sq
  rw [vacuumModule, ← KernelClass.assoc]
  unfold asPointedFunctor
  rw [bc, KernelClass.assoc, PointedFunctor.rightAdjoint_basepointEvaluation]

lemma restrict_vacuum :
    (m.map.pointed ()).kernel ≫ᶜ ((factorMap F m).pointed ()).rightAdjoint ≫ᶜ vacuumModule F C =
      (cableAction F C h z m).coeff.kernelClass := by
  have e := congrArg asPointedFunctor (cableAction_class F C h z m)
  simp only [asPointedFunctor_comp, asPointedFunctor_ofMorphism] at e
  rw [extend_vacuum F C h z m, CableCoefficient.coeff, Morita.QuasiFunctor.kernelClass_left, e,
      PointedFunctor.kernel_compose, KernelClass.assoc]

lemma left_fractions :
    KernelClass.LocalizesLeft (sourceDenominators F h) (vacuumModule F C)
      (((localizeSlots F).pointed ()).kernel ≫ᶜ (cableAction F C h z m).coeff.kernelClass) := by
  have e := congrArg asPointedFunctor (jointMap_class F m)
  simp only [asPointedFunctor_comp, asPointedFunctor_ofMorphism] at e
  rw [← restrict_vacuum, ← KernelClass.assoc, ← PointedFunctor.kernel_compose, ← e,
    (z.bimoduleFractions (jointMap_loc F h m)).localizationL_iff]

variable {a : Pages.Page H R} {b' : a.CornerData}

def coefficientComparison (p : CableEmbedding b' M P) (fits : p.fill.algebraClass = raw F C) :
    CoefficientFactorization p (cableAction F C h z m) where
  localization := m
  rightAdjoint := (factorMap F m).rightAdjointData
  via := by
    apply KernelClass.eq_iff.mp
    have pay : p.eval.kernelClass = vacuumModule F C := by
      rw [CableEmbedding.eval, Morita.QuasiFunctor.kernelClass_left, vacuumModule, ← fits,
          asPointedFunctor_ofMorphism]
    rw [KernelClass.comp_eq, KernelClass.comp_eq, pay, ← restrict_vacuum,
      PointedFunctor.rightAdjoint_pointedFunctor (factorMap F m).rightAdjointData]
    rfl

end Charge.Cable

end

end OAI.Geometry.ExoticSphere
