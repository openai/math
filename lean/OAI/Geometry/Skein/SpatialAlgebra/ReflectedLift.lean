import OAI.CategoryTheory.DG.CommaComparison
import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.DG.SplitFactorization
import OAI.Geometry.Skein.SpatialAlgebra.DiskDensity

/-!
Extension from disks produces a lift compatible with reflection.
-/

/-! Discharge of `HasReflectedLift`. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle

def smallSignaturesCrosswalk (h : PhaseMode) :
    (smallSignaturesRemake h).LiftedRestriction (smallSignaturesRemake .bare) (dimPull h) where
  map := ((ForgetfulDomain.all (smallPalette h)).syntaxMap (smallSignatures h)).totalMap
  preservesSlots := ((ForgetfulDomain.all (smallPalette h)).syntaxMap (smallSignatures h)).strictOnSlots.preservesSlots
  square := Iso.refl _

attribute [local instance] DGCat.relativeDK sifted_tensor

namespace EquivariantLift
open OAI.CategoryTheory.DG.DGCat

lemma small_globalDiagram (h : PhaseMode) : LocallySmall.{0} (GlobalDiagram h) :=
  ⟨fun _ _ => small_of_injective (restrictSignatures (smallSignatures h)).map_injective⟩

lemma colimits_globalDiagram (h : PhaseMode) : HasColimitsOfSize.{0, 0} (GlobalDiagram h) :=
  (smallSignaturesRemake h).colimits DGCat

@[implicit_reducible]
def track_globalDiagram (h : PhaseMode) : HasCofFactorization (GlobalDiagram h) :=
  (smallSignaturesRemake h).track

attribute [local instance] small_globalDiagram colimits_globalDiagram track_globalDiagram

lemma ripe_globalDiagram (h : PhaseMode) : CofCategory (GlobalDiagram h) :=
  (smallSignaturesRemake h).cofCategory (C := DGCat)

lemma derives (h : PhaseMode) : Homotopical (reflect h).R :=
  opInvolution.homotopical_diagramInvolution _ (fun _ _ _ f => (dk_opp_iff _).mpr f)

lemma extendConstant (h : PhaseMode) : (reflect h).Preserves (trivialFib (GlobalDiagram h)) :=
  (smallSignaturesRemake h).preserves_trivialFib opInvolution (reversal h)
    (fun _ _ _ => (trivialFib_opp _).mpr) (tight_minus _)

lemma dimThin (h : PhaseMode) : trivialFib _ ≤ (trivialFib _).inverseImage (dimPull h) :=
  fun _ _ _ w => ((smallSignaturesRemake h).trivialFib_iff (C := DGCat) _).mpr
    (SplitDiagram.matchingTrivialFib_pull (((smallSignaturesRemake _).trivialFib_iff
            (C := DGCat) _).mp w) (tight_dim h))

variable (s : DensityExtension .lifted) (b : StableUnderReflection)

def splice : CommaTo.Comparison (dimPull .lifted) where
  homotopical := fun _ _ _ w _ => w _
  leftProperty := GeneratedLocal
  rightProperty := GeneratedLocal
  invariant_left := fun _ _ _ w => generatedLocal_iff w
  invariant_right := fun _ _ _ w => generatedLocal_iff w
  weak := (equivs _).inverseImage (restrictSignatures (diskSignatures .lifted))
  weak_le := fun _ _ _ w _ => w _
  comparison := s.replacement
  resolution := s.extensionFunctor
  η := s.η
  μ := s.reach
  weakEq_η x := s.we_eta x.localOnDisks
  weakEq_μ := s.we_reach
  resolves x := s.generatedLocal (b.localOnDisks_dim x)
  μ_R x := s.diskEquivalence_reach (b.localOnDisks_dim x)
  η_R x := s.we_eta (b.localOnDisks_dim x)
  resolution_inverts := s.we_map

open scoped OAI.CategoryTheory.DG.CommaTo

lemma zigzagEquivalence : ZigzagEquivalence (splice s b).proj := by
  have h := ((smallSignaturesRemake .bare).cellular_trivial_projectiveCof (C := DGCat)).push
  let x := smallSignaturesCrosswalk .lifted
  apply (splice s b).zigzagEquivalence_proj x.adj (SplitDiagram.projectiveCof _ _ ⊓ equivs _)
    inf_le_right
  intro X q
  have p : SplitDiagram.projectiveCof _ _ (s.η.app ((dimPull .lifted).obj X)) :=
    ((smallSignaturesRemake .lifted).underlyingCof_restrict _).mp (s.puffy_eta _)
  exact ⟨x.projectiveCof_splitExtension p, x.trivial_splitExtension p
      (s.we_eta (b.localOnDisks_dim q))⟩

variable {s b} {X : CommaTo (dimPull .lifted)}

def pair (x : (splice s b).Compatible X) : PhasePair where
  globalDiagram := fun | .bare => X.right | .lifted => X.left
  isLocal := by
    intro h
    cases h
    · exact (show GeneratedLocal _ from x.right).isLocal
    · exact (show GeneratedLocal _ from x.left).isLocal
  forgetPhase := X.hom

lemma diskGenerated (x : (splice s b).Compatible X) : (pair x).DiskGenerated where
  full := by
    intro h; cases h
    · exact (show GeneratedLocal _ from x.right).generated
    · exact (show GeneratedLocal _ from x.left).generated
  forgetDiskEquivalence := (forgetDiskEquivalence_iff_diskEquivalence _).mpr x.weak

def reflected (x : (splice s b).Compatible X)
    (v : (CommaTo.involution (dimBetween .lifted)).Equivariant X) : (pair x).Reflection where
  mirror := fun
    | .bare => CommaTo.fixedRight v
    | .lifted => CommaTo.fixedLeft v
  symmetry := CommaTo.fixedKeeps v

end EquivariantLift

open EquivariantLift
attribute [local instance] small_globalDiagram colimits_globalDiagram track_globalDiagram
  ripe_globalDiagram

theorem hasReflectedLift : HasReflectedLift := by
  intro s b L z l
  obtain ⟨X, x, v, a, e⟩ :=
    (splice s b).fixed (dimBetween .lifted) (smallSignaturesCrosswalk .lifted).adj
    (dimThin _) (zigzagEquivalence s b)
    (derives _) (derives _) (EquivariantLift.extendConstant _) (EquivariantLift.extendConstant _)
    (fun y => b.reflectGeneratedLocal y) (fun y => b.reflectGeneratedLocal y)
    (fun _ _ _ y => b.reflectDiskEquivalence y) L z l
  exact ⟨pair x, reflected x v, diskGenerated x, a, e⟩

end

end OAI.Geometry.Skein.SpatialAlgebra
