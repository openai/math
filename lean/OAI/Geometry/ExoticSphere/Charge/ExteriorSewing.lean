import OAI.Geometry.ExoticSphere.Charge.IdempotentLift
import OAI.Geometry.ExoticSphere.Charge.MatchingProjector
import OAI.Geometry.ExoticSphere.EasternComparison.EasternTransposition

/-!
Extension of scalars compares the exterior pairing with its eastern localization before projection.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.ExteriorSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing AnnularWords
  Decomposition Incidence Sweep Collar

/-- Through the free localization change. -/
def freeExtension
    {r : HeightSplitting} {P : SeamDecomposition r} {M : Models} {R : PhasedCategories}
    {H : Morita.PerfectHulls} {b : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
    {F : CollarData H b pin P} {w : Slot → TorusCollar M r.positiveBoundary}
    (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (z : Morita.PointedRightModule (ZeroWidthSubcategory R b w) (emptyThinWire R b w)) :
      InducedModule N z :=
  ⟨_, .refl _⟩

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

/-! ## Pairing before projection -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.ExteriorSewing

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG ExteriorAction
  EasternComparison
open Skein.EnhancedSewing Decomposition Sweep

section

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}
  {e : V → ℤ} {X Y : PointedAction A v}
  {T : MarkedPairing e X Y} {T' : T.RestrictedPairing}

lemma port_frame (ℓ : Comparison T T') (O : RepresentedKernel T)
    (p : KernelClass Y.pointedCategory T'.targetPointed) (pp : T'.RepresentsComparison p) :
    p ≫ᶜ ℓ.pointedMap.kernel ≫ᶜ O.moduleClass = O.kernel.bimoduleClass ≫ᶜ
      X.pointedCategory.basepointEvaluation := by
  obtain ⟨O', a⟩ := T'.exists_representation (ℓ.pointedMap.kernel ≫ᶜ O.moduleClass)
  have eq :=
    restrictionProperties.preservesKernelClass
      ((ℓ.compatibleClasses_iff _ _ restrictionProperties.reflectsIso).mp a)
  rw [← a, ← eq]
  exact pp O'

end

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : BarDecomposition P}
  {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R e}
  {β : Width.PageLocalization s e σ}

def PairingIdentity {d : BoundaryMap R r} (a : CapProjection β d) : Prop :=
  ((rightCapModule β).kernelClass ≫ᶜ a.bcFactorization.toBoundary.asPointedFunctor.rightAdjoint) ≫ᶜ
    a.bcFactorization.fromSlotAlgebra.asPointedFunctor.rightAdjoint =
    oppositeRight (a.cap ≫ᶜ a.barModule)

section

variable {D : Morita.DGAlgebra} {port : DerivedHom (slotAlgebra R r) D}
  {stand : DerivedHom D (negativeAlgebra R r)}

def NegativePairing (w : CompatibleFactorization β port stand) : Prop :=
  (pointedAlgebraMap port).kernel ≫ᶜ (pointedAlgebraMap stand).kernel ≫ᶜ
    (Morita.atEndLeft (westModule β)).kernelClass =
    w.guest ≫ᶜ w.host

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V} {ε : V → ℤ}
  {X W Y : PointedAction A v}
  {H : MarkedPairing ε X W} {G : MarkedPairing ε W Y} {Z : MarkedPairing ε X Y}

lemma neg_projection {m : PointedFunctor (pointedMatch R r) W.pointedCategory}
    {t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory}
    {z : PointedFunctor (negativeCategory R r) Z.targetPointed}
    (g : RestrictedGluing (Z := Z) m t z H G port stand)
    (h : GluingData (Z := Z) β m t z H G) :
    NegativePairing (g.compatibleFactorization h) := by
  unfold NegativePairing
  rw [← evaluationL, h.realizesGluedMark, ← KernelClass.assoc _ z.kernel,
      ← KernelClass.assoc (pointedAlgebraMap stand).kernel,
    g.factors_through, KernelClass.assoc, ← KernelClass.assoc (pointedAlgebraMap port).kernel, g.factorization]
  dsimp only [RestrictedGluing.compatibleFactorization]
  simp only [KernelClass.assoc]
  rw [port_frame _ _ _ g.realizesComposite, ComposeKernel.fitting_factorization h.comp_eq,
      KernelClass.assoc,
    ← KernelClass.assoc m.rightAdjoint, h.adjoint_comp, KernelClass.unit_compose]

open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

private lemma pair_flip (w : CompatibleFactorization β port stand) (neg : NegativePairing w)
    {B : Morita.DGAlgebra} (align : D.op = B)
    (board : Morita.AlgebraMorphismClass (slotAlgebra R r).op B) (alight :
        Morita.AlgebraMorphismClass B (positiveAlgebra R r))
    (hb : board = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : alight ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand)) :
    ((rightCapModule β).kernelClass ≫ᶜ alight.asPointedFunctor.rightAdjoint) ≫ᶜ
      board.asPointedFunctor.rightAdjoint =
      oppositeRight (w.guest ≫ᶜ w.host) := by
  subst B
  unfold NegativePairing at neg
  rw [oppositeKernel_eq, KernelClass.assoc (KernelClass.oppositeModule _),
      ← PointedFunctor.rightAdjoint_compose,
    ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, ha, hb,
    CompatibleFactorization.pageAction_eq, ← neg, pointedAlgebraMap_face, pointedAlgebraMap_face]

lemma pairing_identity_of_comparison (w : CompatibleFactorization β port stand)
    (neg : NegativePairing w)
    {d : BoundaryMap R r} (p : BcFactorization d) (align : D.op = p.intermediateTarget)
    (hb : p.fromSlotAlgebra = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : p.toBoundary ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand)) :
    PairingIdentity (w.comparisonData p align hb ha) :=
  pair_flip w neg align _ _ hb ha

end

open OAI.CategoryTheory.DG.GrassmannH Skein.Collar Skein.SeamAction Excision.ChamberSquare
open Skein.SpatialAlgebra

variable {S : PhasePair} {μ : S.Reflection} [HasTransposition]
variable (C : SewingOperations μ) (A : RegionComparison μ (C.diagram .lifted))
variable {Q' : FilmEvaluation K μ.diskAction} {s' : Detection.SewnEvaluation Q'}
  {σ' : Width.PageRows μ.diskAction e}

theorem pairingIdentity_extended [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]
    [BarGluing.HasBarGluing] [ProjectorLift.ProjectorLiftCriterion]
    [BarBaseChange] [DerivedBimodule.HasCofModel Morita.DGAlgebra]
    (β' : Width.PageLocalization s' e σ')
    (ff : ExtendsFullyFaithful A.realization)
    (align : C.sewingAction .lifted = A.realizationData)
    (hs : s'.sewing = C.sewing) :
    PairingIdentity (A.comparisonData C β' ff align hs) := by
  unfold RegionComparison.comparisonData FullyFaithfulComparison.comparisonData
  exact pairing_identity_of_comparison _ (neg_projection ..) ..

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.ExteriorSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Skein.EnhancedSewing Decomposition Sweep AnnularWords Collar ExteriorAction
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {R : PhasedCategories} {m : Models} {w : Slot → TorusCollar m r.positiveBoundary}
variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()}
variable {F : CollarData H rail pin P}
variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {d : BoundaryMap R r} {v : SlotEmbedding m P}

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} {s : Detection.SewnEvaluation Q}
variable {bars : BarDecomposition P} {c : CapDecomposition bars} {e : EastCharts c}
variable {σ : Width.PageRows R e} {β : Width.PageLocalization s e σ}

def exteriorAction (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (p : BcFactorization d) :
    Morita.AlgebraMorphismClass (slotAlgebra R r).op N.algebra :=
  p.fromSlotAlgebra ≫ₜ p.through N

def denominators (b : LocalizedSquare N v d) :
    Set (Morita.AlgebraCohomology (slotAlgebra R r).op) :=
  b.respectsVariablesEvaluation '' Collar.denominators Set.univ

def ExteriorFractions (b : LocalizedSquare N v d) (p : BcFactorization d)
    (n : Morita.PointedRightModule N.algebra ()) (obs : KernelClass atObjectUnit
        (alg (slotAlgebra R r).op)) :
    Prop :=
  KernelClass.LocalizesRight (Morita.constantFamilies (ExteriorSewing.denominators b))
    obs (n.kernelClass ≫ᶜ (exteriorAction N p).asPointedFunctor.rightAdjoint)

structure LocalizedProjection (b : LocalizedSquare N v d) (p : BcFactorization d)
    (src : Morita.PointedRightModule N.algebra ()) (obs : KernelClass atObjectUnit
        (alg (slotAlgebra R r).op)) where
  target : Morita.PointedRightModule N.algebra ()
  path : Morita.PointedMap src target
  fractions : ExteriorFractions b p target obs

structure ExteriorComparison (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (β : Width.PageLocalization s e σ) where
  actionDiagram : BoundaryMap R r
  restriction : CapProjection β actionDiagram
  pairing_eq : PairingIdentity restriction
  extension : InducedModule N (CapProjection.realizesProjection rail w β)

  fractions :
    KernelClass.LocalizesRight (Morita.constantFamilies (N.rawEvaluation '' Collar.denominators Set.univ))
      (rightCapModule β).kernelClass ((Morita.atEndRight extension.all).kernelClass ≫ᶜ (localizePositive N).asPointedFunctor.rightAdjoint)

  exteriorFractions {v : SlotEmbedding m P} (b : LocalizedSquare N v actionDiagram) :
    ExteriorFractions b restriction.bcFactorization (Morita.atEndRight extension.all) (oppositeRight (restriction.cap ≫ᶜ restriction.barModule))
  /-- Project through the same passage. -/
  projection {v : SlotEmbedding m P} (b : LocalizedSquare N v actionDiagram)
    (k : KernelClass (pointedMatch R r) (pointedMatch R r)) (hk : k.Projector) :
    LocalizedProjection b restriction.bcFactorization (Morita.atEndRight extension.all) (oppositeRight (restriction.cap ≫ᶜ k ≫ᶜ restriction.barModule))

attribute [local irreducible] KernelClass.compose KernelClass.LocalizesRight

lemma image_denominators (b : LocalizedSquare N v d) (p : BcFactorization d) :
    p.fromSlotAlgebra.algebraMap '' ExteriorSewing.denominators b = b.den p := by
  rw [b.den_eq, ExteriorSewing.denominators, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => by
    rw [LocalizedSquare.respectsVariablesEvaluation, AlgHom.comp_apply, ←comp_algebraMap,
        BcFactorization.fromSlotAlgebra,
      ← assoc, d.isoT.right, id_comp]
    rfl

lemma composite_denominators (b : LocalizedSquare N v d) (p : BcFactorization d) :
    (p.fromSlotAlgebra ≫ₜ p.toBoundary).algebraMap '' ExteriorSewing.denominators b =
      N.rawEvaluation '' Collar.denominators Set.univ := by
  rw [← b.image_denominators p, ← image_denominators, Set.image_image]
  exact Set.image_congr fun _ _ => comp_algebraMap ..

private lemma exteriorFractions_of_raw (b : LocalizedSquare N v d)
    (a : CapProjection β d) (pair : PairingIdentity a)
    (n : Morita.PointedRightModule N.algebra ())
    (wet : KernelClass.LocalizesRight (Morita.constantFamilies
          (N.rawEvaluation '' Collar.denominators Set.univ))
      (rightCapModule β).kernelClass (n.kernelClass ≫ᶜ (localizePositive N).asPointedFunctor.rightAdjoint)) :
    ExteriorFractions b a.bcFactorization n (oppositeRight (a.cap ≫ᶜ a.barModule)) := by
  rw [← composite_denominators b a.bcFactorization] at wet
  unfold PairingIdentity at pair
  rw [KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp] at pair
  rw [ExteriorFractions, exteriorAction, BcFactorization.through,
    ← assoc, asPointedFunctor_comp, PointedFunctor.rightAdjoint_compose, ← KernelClass.assoc, ← pair]
  exact wet.restrict _

variable (T : BcCancellation) (b₉ : Morita.FractionCalculus)

include b₉

private lemma corner (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (z : Morita.PointedRightModule (ZeroWidthSubcategory R rail w) (emptyThinWire R rail w)) :
    (Morita.atEndRight (freeExtension N z).all).kernelClass =
      (Morita.atEndRight z).kernelClass ≫ᶜ ((localizePositive N).asPointedFunctor).kernel := by
  rw [localizePositive, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism]
  exact Morita.PolynomialLocalization.restrictEnd_extend b₉ N.full z

private lemma extension_fractions :
    KernelClass.LocalizesRight (Morita.constantFamilies (N.rawEvaluation '' Collar.denominators
          Set.univ))
      (rightCapModule β).kernelClass
      ((Morita.atEndRight (freeExtension N (CapProjection.realizesProjection rail w
              β)).all).kernelClass ≫ᶜ
        (localizePositive N).asPointedFunctor.rightAdjoint) := by
  have tide : Localizes (N.rawEvaluation '' Collar.denominators Set.univ) (localizePositive N) :=
    (b₉.bimoduleFractions (N.full.endMap_isLocalization (emptyThinWire R rail w))).localizesAlgebraClass
  apply tide.localizesR_iff.mpr
  rw [corner b₉, CapProjection.end_realizesProjection]

include T

def ofFractions (b : LocalizedSquare N v d) (p : BcFactorization d)
    (z : Morita.PointedRightModule (ZeroWidthSubcategory R rail w) (emptyThinWire R rail w))
    (intermediateKernel : KernelClass atObjectUnit (alg p.intermediateTarget))
    (obs : KernelClass atObjectUnit (alg (slotAlgebra R r).op))
    (ref : PointedMap ((Morita.atEndRight z).kernelClass ≫ᶜ
          p.toBoundary.asPointedFunctor.rightAdjoint) intermediateKernel)
    (look : intermediateKernel ≫ᶜ p.fromSlotAlgebra.asPointedFunctor.rightAdjoint = obs) :
    LocalizedProjection b p (Morita.atEndRight (freeExtension N z).all) obs := by
  let n := intermediateKernel ≫ᶜ (p.through N).asPointedFunctor.kernel
  refine ⟨n.rep, (ref.append (p.through N).asPointedFunctor.kernel).toMap _ _ ?_ n.rep_eq, ?_⟩
  · rw [corner b₉]
    exact (b.rightCapModule p T b₉ _).symm
  have wets : KernelClass.LocalizesRight (Morita.constantFamilies (b.den p))
      intermediateKernel (n ≫ᶜ (p.through N).asPointedFunctor.rightAdjoint) :=
    (b.is_localization p T b₉).localizesR_iff.mpr rfl
  rw [← image_denominators] at wets
  rw [←look, ExteriorFractions, n.rep_eq, exteriorAction, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp,
      PointedFunctor.rightAdjoint_compose,
    ← KernelClass.assoc n]
  exact wets.restrict _

def assembleComparison (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (a : CapProjection β d) (pair : PairingIdentity a)
    (sight : ∀ k : KernelClass (pointedMatch R r) (pointedMatch R r), k.Projector →
        ExteriorProjection a k) :
    ExteriorComparison N β where
  actionDiagram := d
  restriction := a
  pairing_eq := pair
  extension := freeExtension N (CapProjection.realizesProjection rail w β)
  fractions := extension_fractions b₉
  exteriorFractions b := exteriorFractions_of_raw b a pair _ (extension_fractions b₉)
  projection b k hk := by
    let w := sight k hk
    refine ofFractions T b₉ b a.bcFactorization _ w.module _ ?_ w.restriction_eq
    rw [CapProjection.end_realizesProjection]
    exact w.map

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere
