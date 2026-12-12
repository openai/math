import OAI.Geometry.ExoticSphere.EasternComparison.ChamberGluing
import OAI.Geometry.ExoticSphere.EasternComparison.CompositionOfMarks

/-!
Data for restricted gluing and the factorization they induce on a paired diagram.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open Skein.EnhancedSewing Decomposition AnnularWords Sweep Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : BarDecomposition P}
  {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R e}
  (β : Width.PageLocalization s e σ)
variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V} {ε : V → ℤ}
  {X W Y : PointedAction A v}
  {H : MarkedPairing ε X W} {G : MarkedPairing ε W Y} {Z : MarkedPairing ε X Y}

abbrev negativeCategory (R : PhasedCategories) (r : HeightSplitting) :=
  atObject (R.C r.negativeBoundary) emptyTangle

structure GluingData
    (m : PointedFunctor (pointedMatch R r) W.pointedCategory)
    (t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory)
    (z : PointedFunctor (negativeCategory R r) Z.targetPointed)
    (H : MarkedPairing ε X W) (G : MarkedPairing ε W Y) where
  adjoint_comp : m.rightAdjoint ≫ᶜ m.kernel = KernelClass.unit _
  segal : W.moduleDiagram.Segal
  host : RepresentedKernel H
  guest : RepresentedKernel G
  composite : RepresentedKernel Z
  comp_eq : (KernelGluing.composition segal X Y).CompatibleComposition host guest composite
  w : PointedFunctor (chamberCategory R (seamChamber r)) X.pointedCategory.op
  left :
    ((chamberGluing s.sewing.gluing R (s.polygonGluing r).left).kernel ≫ᶜ (BarModule β).kernelClass).split =
      w.kernel ≫ᶜ (m.kernel ≫ᶜ host.kernel.bimoduleClass).transpose
  right :
    ((chamberGluing s.sewing.gluing R (s.polygonGluing r).right).kernel ≫ᶜ (Charge.ExteriorAction.Cap s e).kernelClass).split =
      (reverseChamber R (matchChamber r)).kernel ≫ᶜ (t.kernel ≫ᶜ guest.kernel.bimoduleClass ≫ᶜ m.rightAdjoint).transpose
  realizesGluedMark : (westModule β).kernelClass = z.kernel ≫ᶜ composite.moduleClass

variable {β}

/-- Unit sweep and geometry. -/
structure RestrictedGluing
    (m : PointedFunctor (pointedMatch R r) W.pointedCategory)
    (t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory)
    (z : PointedFunctor (negativeCategory R r) Z.targetPointed)
    (H : MarkedPairing ε X W) (G : MarkedPairing ε W Y)
    {D : Morita.DGAlgebra} (port : DerivedHom (slotAlgebra R r) D) (stand :
        DerivedHom D (negativeAlgebra R r)) where
  H' : H.RestrictedPairing
  G' : G.RestrictedPairing
  Z' : Z.RestrictedPairing
  host : Comparison H H'
  guest : Comparison G G'
  composite : Comparison Z Z'
  u : KernelClass W.pointedCategory H'.targetPointed
  p : KernelClass Y.pointedCategory Z'.targetPointed
  realizesHost : H'.RepresentsComparison u
  realizesComposite : Z'.RepresentsComparison p
  liftsProjectors : ProjectorLift.LiftsProjectors (m.kernel ≫ᶜ u)

  factoringKernel : KernelClass (alg D) Z'.targetPointed
  factorization : (pointedAlgebraMap port).kernel ≫ᶜ factoringKernel =
    (chamberCategory R (slotChamber r)).basepointInclusion.kernel ≫ᶜ t.kernel ≫ᶜ p
  factors_through : (pointedAlgebraMap stand).kernel ≫ᶜ (negativeCategory R r).basepointInclusion.kernel ≫ᶜ z.kernel =
    factoringKernel ≫ᶜ composite.pointedMap.kernel

def RestrictedGluing.compatibleFactorization {m : PointedFunctor (pointedMatch R r)
      W.pointedCategory}
    {t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory}
    {z : PointedFunctor (negativeCategory R r) Z.targetPointed}
    {D : Morita.DGAlgebra} {port : DerivedHom (slotAlgebra R r) D} {stand :
        DerivedHom D (negativeAlgebra R r)}
    (g : RestrictedGluing (Z := Z) m t z H G port stand)
    (h : GluingData (Z := Z) β m t z H G) :
    CompatibleFactorization β port stand where
  guest := (chamberCategory R (slotChamber r)).basepointInclusion.kernel ≫ᶜ t.kernel ≫ᶜ h.guest.kernel.bimoduleClass ≫ᶜ m.rightAdjoint
  host := (m.kernel ≫ᶜ h.host.kernel.bimoduleClass) ≫ᶜ X.pointedCategory.basepointEvaluation
  match_host := host_reads β _ _ h.left
  match_guest := guest_reads _ h.right
  project k hk := by
    obtain ⟨d, l, a⟩ :=
      ComposeKernel.compositeKernel_eq g.host g.guest g.composite restrictionProperties
      (KernelGluing.compositionCompatible h.segal _ _) m.kernel m.rightAdjoint h.adjoint_comp g.u g.realizesHost g.p g.realizesComposite h.comp_eq g.liftsProjectors k hk
    refine ⟨g.factoringKernel ≫ᶜ d, ?_, ?_⟩

    · rw [← evaluationL, h.realizesGluedMark, ← KernelClass.assoc _ z.kernel, ← KernelClass.assoc,
        g.factors_through, KernelClass.assoc]
      exact l.prepend _
    · rw [← KernelClass.assoc, g.factorization]
      simp only [KernelClass.assoc, a]

end EasternComparison

end

end OAI.Geometry.ExoticSphere
