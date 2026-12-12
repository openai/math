import OAI.CategoryTheory.BigradedDG.Morita.EnvelopingModules
import OAI.CategoryTheory.BigradedDG.Morita.Localization
import OAI.Geometry.ExoticSphere.Charge.LocalizedSquare

/-!
Changing the gluing of a cap factors the comparison of bar modules through a Beck–Chevalley square.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {R : PhasedCategories} {r : HeightSplitting}

structure BcFactorization (d : BoundaryMap R r) where
  intermediate : ArrowDiagram Morita.DGAlgebra
  fromSource : DerivedHom d.north intermediate
  toTarget : DerivedHom intermediate d.south
  route : fromSource ≫ toTarget = d.map
  iso : _root_.CategoryTheory.IsIso (hoEval 0 toTarget)
  bc : DerivedBimodule.ArrowBaseChange fromSource

namespace BcFactorization

variable {d : BoundaryMap R r} (p : BcFactorization d)

abbrev intermediateTarget := p.intermediate.obj 1

def fromSlotAlgebra : Morita.AlgebraMorphismClass (slotAlgebra R r).op p.intermediateTarget :=
  d.viaT ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 p.fromSource)

def toBoundary : Morita.AlgebraMorphismClass p.intermediateTarget (positiveAlgebra R r) :=
  DerivedBimodule.quasiFunctorClass (hoEval 1 p.toTarget) ≫ₜ d.isoZ.inv

end BcFactorization

abbrev pointedMatch (R : PhasedCategories) (r : HeightSplitting) : PointedCategory :=
  atObject (R.emptyBoundaryCategory .lifted (matchChamber r)) emptyTangle

variable {P : SeamDecomposition r} {b : BarDecomposition P} {c : CapDecomposition b}
variable {K : Skein.BallOperations} {Q : FilmEvaluation K R}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R e}

def restrictPair {T X N : Morita.DGAlgebra} (iv : Morita.AlgebraMorphism N X.op)
    (v : Morita.PointedBimodule T X () ()) :
    Morita.PointedLeftModule (N ▪ T) () :=
  Morita.atEndLeft ((iv.pointedBimodule.comp v.op).unsplit)

def restrictLeftModule {N T A : Morita.DGAlgebra} (u : Morita.AlgebraMorphism (N ▪ T) A)
    (G : Morita.PointedLeftModule A ()) :
    Morita.PointedLeftModule (N ▪ T) () :=
  u.pointedBimodule.comp G

def capInclusion (s : Detection.SewnEvaluation Q) (r : HeightSplitting) :
    Morita.AlgebraMorphism (vacuumAlgebra R (matchChamber r).neg ▪ slotAlgebra R r)
      (capAlgebra R r) :=
  vacuumFoot s.sewing.gluing R (s.polygonGluing r).right

def capView (g : KernelClass (alg (slotAlgebra R r)) (pointedMatch R r)) :
    Morita.PointedLeftModule (vacuumAlgebra R (matchChamber r).neg ▪ slotAlgebra R r) () :=
  restrictPair (T := slotAlgebra R r) (invVac R (matchChamber r))
    (g ≫ᶜ (pointedMatch R r).basepointInclusion.rightAdjoint).rep

def capRead (s : Detection.SewnEvaluation Q) (e : EastCharts c) :
    Morita.PointedLeftModule (vacuumAlgebra R (matchChamber r).neg ▪ slotAlgebra R r) () :=
  restrictLeftModule (capInclusion s r) (capEval s e)

def barModuleRead (β : Width.PageLocalization s e σ) :
    Morita.PointedLeftModule (matchAlgebra R r) () :=
  (matchToBar s r).pointedBimodule.comp (barModuleEval β)

def rightCapModule (β : Width.PageLocalization s e σ) :
    Morita.PointedRightModule (positiveAlgebra R r) () :=
  Morita.atEndRight β.easternModule

def oppositeRight (a : KernelClass (alg (slotAlgebra R r)) atObjectUnit) :
    KernelClass atObjectUnit (alg (slotAlgebra R r).op) :=
  a.rep.oppositeModule.kernelClass

attribute [local irreducible] rightCapModule capView capRead barModuleRead oppositeRight

/-- The projected paste. -/
structure CapProjection (β : Width.PageLocalization s e σ) (d : BoundaryMap R r) where
  bcFactorization : BcFactorization d
  cap : KernelClass (alg (slotAlgebra R r)) (pointedMatch R r)
  barModule : KernelClass (pointedMatch R r) atObjectUnit
  match_cap : (capView cap).kernelClass = (capRead s e).kernelClass
  match_barModule : (pointedMatch R r).basepointInclusion.kernel ≫ᶜ barModule = (barModuleRead β).kernelClass
  project (k : KernelClass (pointedMatch R r) (pointedMatch R r)) (h : k.Projector) :
    ∃ (intermediateKernel : KernelClass atObjectUnit (alg bcFactorization.intermediateTarget)),
      (rightCapModule β).kernelClass ≫ᶜ bcFactorization.toBoundary.asPointedFunctor.rightAdjoint ≪ᶜ intermediateKernel ∧
      intermediateKernel ≫ᶜ bcFactorization.fromSlotAlgebra.asPointedFunctor.rightAdjoint = oppositeRight (cap ≫ᶜ k ≫ᶜ barModule)

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Function

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.compose

lemma CategoryTheory.BigradedDG.Morita.Pointed.atObject_basepointInclusion_endR {I : Type}
    {A : Morita.IndexedCategory I} {i} (p : Morita.PointedRightModule A i) :
    (Morita.atEndRight p).kernelClass = p.kernelClass ≫ᶜ
      (atObject A i).basepointInclusion.rightAdjoint :=
  (PointedFunctor.rightAdjoint_restrict (A.inclusionFunctor (fun _ : Unit => i)) () p).symm

namespace CategoryTheory.BigradedDG.Morita.PolynomialLocalization

variable {I L : Type} {A : IndexedCategory I} {D : Set (PolynomialRing L)}

private lemma denoms (t : PolynomialLocalization A D) (i : I) :
    (A.inclusion (fun _ : Unit => i)).MatchesDenominators
      (constantFamilies (A := A.endAlgebra i) (t.eval i '' D)) ((fun p j => t.eval j p) '' D) := by
  rintro ⟨⟩
  let f := fun _ : Unit => i
  have coin (x) : (A.inclusion f).onEnd () x = x := A.inclusion_apply f x
  apply Set.Subset.antisymm
  · rintro _ ⟨s, ⟨p, m, e⟩, rfl⟩
    exact ⟨_, ⟨p, m, rfl⟩, e.trans (coin _).symm⟩
  · rintro _ ⟨s, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨fun _ => t.eval i p, ⟨p, m, rfl⟩, coin _⟩

lemma localizes_end_right (b : FractionCalculus) (t : PolynomialLocalization A D) (i : I) :
    (atObject A i).basepointInclusion.rightAdjoint ≫ᶜ ((t.endMap i).pointed ()).kernel =
      (t.map.pointed i).kernel ≫ᶜ (atObject t.target i).basepointInclusion.rightAdjoint := by
  have e := (t.map.pointed i).onBasepointEnd_basepointInclusion.symm
  rw [PointedFunctor.onBasepointEnd_pointedFunctor,
      AlgebraMorphismClass.asPointedFunctor_ofMorphism] at e
  exact (b.bimoduleFractions (t.endMap_isLocalization i)).baseChangeR
    (b.bimoduleFractions t.isLocalization) (t.denoms i) e

lemma restrictEnd_extend (b : FractionCalculus) (t : PolynomialLocalization A D) {i : I}
    (z : PointedRightModule A i) :
    (atEndRight (z.comp (t.map.pointedAt i))).kernelClass =
      (atEndRight z).kernelClass ≫ᶜ ((t.endMap i).pointed ()).kernel := by
  rw [atObject_basepointInclusion_endR, atObject_basepointInclusion_endR, KernelClass.comp_eq,
      KernelClass.assoc, KernelClass.assoc,
    t.localizes_end_right b]
  rfl

end CategoryTheory.BigradedDG.Morita.PolynomialLocalization

namespace Geometry.ExoticSphere.Charge.ExteriorAction
open Skein.EnhancedSewing Decomposition AnnularWords Sweep Incidence Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

lemma quasiFunctorClass_hoEval_comm (x y : ArrowDiagram Morita.DGAlgebra) (d : DerivedHom x y) :
    DerivedBimodule.quasiFunctorClass (ho x.run) ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 d) =
      DerivedBimodule.quasiFunctorClass (hoEval 0 d) ≫ₜ DerivedBimodule.quasiFunctorClass
        (ho y.run) := by
  rw [←DerivedBimodule.quasiFunctorClass_comp, ←DerivedBimodule.quasiFunctorClass_comp,
      ArrowDiagram.commHo]

def BcCancellation : Prop :=
  ∀ {x y z : ArrowDiagram Morita.DGAlgebra} (f : DerivedHom x y) (g : DerivedHom y z),
    DerivedBimodule.ArrowBaseChange f → DerivedBimodule.ArrowBaseChange (f ≫ g) →
    OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.BaseChange (DerivedBimodule.quasiFunctorClass (ho y.run)) (DerivedBimodule.quasiFunctorClass
        (hoEval 0 g))
      (DerivedBimodule.quasiFunctorClass (hoEval 1 g)) (DerivedBimodule.quasiFunctorClass
          (ho z.run))

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {R : PhasedCategories} {m : Models} {w : Slot → TorusCollar m r.positiveBoundary}
variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()}
variable {F : CollarData H rail pin P}
variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {d : BoundaryMap R r} {v : SlotEmbedding m P}

attribute [local irreducible] DerivedBimodule.quasiFunctorClass Morita.AlgebraMorphismClass.comp

namespace BcFactorization
variable (p : BcFactorization d)

private lemma vertexIso : (DerivedBimodule.quasiFunctorClass (hoEval 0 p.toTarget)).IsIso :=
  letI := p.iso
  DerivedBimodule.quasiFunctorClass_iso _

def fromL : Morita.AlgebraMorphismClass d.vertex p.intermediateTarget :=
  p.vertexIso.inv ≫ₜ DerivedBimodule.quasiFunctorClass (ho p.intermediate.run)

def fromT : Morita.AlgebraMorphismClass d.slots p.intermediateTarget :=
  DerivedBimodule.quasiFunctorClass (hoEval 1 p.fromSource)

lemma routeT : p.fromT ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 p.toTarget) = d.fromT := by
  rw [fromT, ← DerivedBimodule.quasiFunctorClass_comp, ← HoAction.comp, p.route]
  rfl

lemma approach :
    p.fromT ≫ₜ p.toBoundary = d.fromT ≫ₜ d.isoZ.inv := by
  rw [toBoundary, ← assoc, routeT]

lemma interchange :
    d.toL ≫ₜ p.fromL = d.toT ≫ₜ p.fromT := by
  have x :
      d.toL = DerivedBimodule.quasiFunctorClass (hoEval 0 p.fromSource) ≫ₜ
        DerivedBimodule.quasiFunctorClass (hoEval 0 p.toTarget) := by
    rw [← DerivedBimodule.quasiFunctorClass_comp, ← HoAction.comp, p.route]
    rfl
  rw [x, fromL, assoc, ← assoc (DerivedBimodule.quasiFunctorClass (hoEval 0 p.toTarget)),
    p.vertexIso.left, Morita.AlgebraMorphismClass.id_comp]
  exact (quasiFunctorClass_hoEval_comm _ _ p.fromSource).symm

end BcFactorization

attribute [local irreducible] rawSlot localizePositive

variable (b : LocalizedSquare N v d) (p : BcFactorization d)

def BcFactorization.through (p : BcFactorization d)
    (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ) :
    Morita.AlgebraMorphismClass p.intermediateTarget N.algebra :=
  p.toBoundary ≫ₜ localizePositive N

lemma LocalizedSquare.through_eq :
    DerivedBimodule.quasiFunctorClass (hoEval 1 (p.toTarget ≫ b.localization)) ≫ₜ b.iso.inv =
      p.through N := by
  have e :
      DerivedBimodule.quasiFunctorClass (hoEval 1 b.localization) ≫ₜ b.iso.inv =
        d.isoZ.inv ≫ₜ localizePositive N := by
    apply d.isoZ.cancel_left
    rw [← assoc, b.compat, assoc, b.iso.left, Morita.AlgebraMorphismClass.comp_id,
      ← assoc, d.isoZ.left, Morita.AlgebraMorphismClass.id_comp]
  rw [HoAction.comp, DerivedBimodule.quasiFunctorClass_comp, assoc, e, ← assoc]
  rfl

def LocalizedSquare.den : Set (Morita.AlgebraCohomology p.intermediateTarget) :=
  p.fromL.algebraMap '' (b.seamEvaluation '' denominatorsL)

lemma LocalizedSquare.is_localization (s : BcCancellation) (a : Morita.FractionCalculus) :
    Morita.AlgebraMorphismClass.Localizes (b.den p) (p.through N) := by
  have g :
      Morita.AlgebraMorphismClass.Localizes (b.seamEvaluation '' denominatorsL) (DerivedBimodule.quasiFunctorClass
          (hoEval 0 b.localization)) := by
    have e : (DerivedBimodule.representative (hoEval 0 b.localization)).algebraClass = _ :=
      DerivedBimodule.Represents.representative _
    rw [← e]
    exact (a.bimoduleFractions b.loc).localizesAlgebraClass
  have c := s p.fromSource (p.toTarget ≫ b.localization) p.bc
    (by rw [← Category.assoc, p.route]; exact b.bc)
  have bc := (c.pre p.vertexIso.inv_isIso).post b.iso.inv_isIso
  have left :
      p.vertexIso.inv ≫ₜ DerivedBimodule.quasiFunctorClass
        (hoEval 0 (p.toTarget ≫ b.localization)) =
      DerivedBimodule.quasiFunctorClass (hoEval 0 b.localization) := by
    rw [HoAction.comp, DerivedBimodule.quasiFunctorClass_comp, ← assoc, p.vertexIso.right, Morita.AlgebraMorphismClass.id_comp]
  rw [left, b.through_eq] at bc
  unfold den
  refine g.promote ?_ bc
  rw [← left, ← b.through_eq, BcFactorization.fromL, assoc, assoc,
    ← assoc (DerivedBimodule.quasiFunctorClass (ho p.intermediate.run)), quasiFunctorClass_hoEval_comm, assoc]

open MvPolynomial (rename X)

lemma LocalizedSquare.denominators_image :
    rename (fun e : Port => e.2.val) '' denominatorsL = Charge.Collar.denominators Set.univ := by
  let f := fun e : Port => e.2.val
  let s := ⋃ i, rename (Sigma.mk i) '' seamDenominators i
  have e :
      rename f '' s = ⋃ i ∈ (Set.univ : Set Incidence.Seam),
        rename Subtype.val '' seamDenominators i := by
    unfold s
    rw [Set.image_iUnion]
    refine Set.iUnion_congr (fun i => ?_)
    simp only [Set.mem_univ, Set.iUnion_true, Set.image_image]
    exact Set.image_congr (fun x _ => MvPolynomial.rename_rename _ _ x)
  unfold Charge.Collar.denominators
  rw [← e, ← MonoidHom.map_mclosure]
  rfl

lemma LocalizedSquare.den_eq :
    b.den p = p.fromT.algebraMap '' (b.slotEvaluation '' Charge.Collar.denominators Set.univ) := by
  have e : p.fromL.algebraMap.comp b.seamEvaluation =
      (p.fromT.algebraMap.comp b.slotEvaluation).comp (rename (fun e : Port => e.2.val)) := by
    apply MvPolynomial.algHom_ext
    intro x
    obtain ⟨y, h, g⟩ := b.leg x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.comp_apply,
      ← h, ← g, ← comp_algebraMap, ← comp_algebraMap, p.interchange]
  calc
    _ = p.fromT.algebraMap '' (b.slotEvaluation '' (rename (fun e : Port => e.2.val) '' denominatorsL)) := by
      simp only [den, Set.image_image]
      exact Set.image_congr (fun x _ => DFunLike.congr_fun e x)
    _ = _ := by rw [denominators_image]

include b in
lemma LocalizedSquare.tau_toBoundary (s : Slot) :
    (d.slotRaw v s ≫ₜ p.fromT ≫ₜ p.toBoundary).onCohomology = (rawSlot R w s).onCohomology := by
  apply DFunLike.ext; intro x
  rw [p.approach, ← assoc, comp_onCohomology, b.root s,
    ← comp_onCohomology, assoc, d.isoZ.left, Morita.AlgebraMorphismClass.comp_id]

lemma LocalizedSquare.image_denominators :
    p.toBoundary.algebraMap '' (b.den p) = N.rawEvaluation '' Charge.Collar.denominators Set.univ := by
  have e :
      p.toBoundary.algebraMap.comp (p.fromT.algebraMap.comp b.slotEvaluation) =
        N.rawEvaluation := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ←comp_algebraMap]
    change (p.fromT ≫ₜ p.toBoundary).onCohomology (b.slotEvaluation (X s)).val =
      (N.rawEvaluation (X s)).val
    rw [← b.slotCompatibility, ← comp_onCohomology, b.tau_toBoundary]
    unfold rawSlot
    exact (N.weight s).symm
  rw [den_eq]
  simp only [Set.image_image]
  exact Set.image_congr (fun x _ => DFunLike.congr_fun e x)

attribute [local irreducible] BcFactorization.through BcFactorization.toBoundary

include b in
lemma LocalizedSquare.commutes_slot (s : Slot) :
    ((v.τ R s).algebraClass ≫ₜ p.fromSlotAlgebra ≫ₜ p.through N).onCohomology =
      ((F.annular.slot.endMap emptyTangle).algebraClass ≫ₜ
          (N.slot s).algebraClass).onCohomology := by
  have e : (F.annular.slot.endMap emptyTangle).algebraClass ≫ₜ (N.slot s).algebraClass =
      rawSlot R w s ≫ₜ localizePositive N := by
    unfold rawSlot localizePositive
    rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq]
    exact N.commutes s
  rw [e, BcFactorization.fromSlotAlgebra, BcFactorization.through, assoc d.viaT, ← assoc,
    ← assoc (DerivedBimodule.quasiFunctorClass _), ← assoc]
  change ((d.slotRaw v s ≫ₜ p.fromT ≫ₜ p.toBoundary) ≫ₜ localizePositive N).onCohomology = _
  apply DFunLike.ext; intro x
  rw [comp_onCohomology, b.tau_toBoundary, comp_onCohomology]

attribute [local irreducible] LocalizedSquare.den BcFactorization.fromSlotAlgebra

include b in
lemma LocalizedSquare.rightCapModule (s : BcCancellation) (a : Morita.FractionCalculus)
    (c : KernelClass atObjectUnit (alg (positiveAlgebra R r))) :
    (c ≫ᶜ p.toBoundary.asPointedFunctor.rightAdjoint) ≫ᶜ (p.through N).asPointedFunctor.kernel =
      c ≫ᶜ (localizePositive N).asPointedFunctor.kernel := by
  have h : Localizes (p.toBoundary.algebraMap '' (b.den p)) (localizePositive N) := by
    rw [image_denominators, localizePositive]
    exact (a.bimoduleFractions (N.full.endMap_isLocalization
          (emptyThinWire R rail w))).localizesAlgebraClass
  apply (b.is_localization p s a).localizesR_iff.mp
  rw [BcFactorization.through, asPointedFunctor_comp, PointedFunctor.rightAdjoint_compose]
  rw [← KernelClass.assoc (c ≫ᶜ _)]
  exact (h.localizesR_iff.mpr rfl).restrict _

end Geometry.ExoticSphere.Charge.ExteriorAction

end

end OAI
