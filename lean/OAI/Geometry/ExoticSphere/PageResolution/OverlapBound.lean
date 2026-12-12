import OAI.CategoryTheory.BigradedDG.Morita.KernelExtension
import OAI.Geometry.ExoticSphere.Excision.StackingIntervals
import OAI.Geometry.ExoticSphere.PageResolution.PantsGenerators

/-!
The comparison over two overlapping slabs gives an upper bound on morphism degrees.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageResolution.SlabSeparation
open Excision.ChamberOverlap Skein.VacuumPlacement Manifold.Collars.InteriorCuts
  Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.Pointed Pages.PlanarCurves
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {b : CylinderOps} (e : GeneratingFamily R b)

private abbrev pants := slabCategory R .bare (page 2)

private abbrev generators : PointedCategory :=
  (pants (R := R)).fullSubcategory (I := {x // e.member x}) Subtype.val ⟨emptyTangle, e.vac⟩

private def inclusion : PointedFunctor (generators e) (pants (R := R)) :=
  (pants (R := R)).fullInclusion _ _ rfl

private def pairedInclusion := (inclusion e).tensor (inclusion e)

private abbrev pairedGenerators := (generators e).tensor (generators e)

private lemma mor : (pairedInclusion e).IsMoritaEquivalence := by
  have k : (inclusion e).IsMoritaEquivalence :=
    (pants (R := R)).morita_fullInclusion _ _ _ e.generates
  exact k.tensor k

private lemma sends (x : pairedGenerators e) :
    (pairedInclusion e).Represents x (x.1.val, x.2.val) :=
  PointedFunctor.represents_tensor ((pants (R := R)).represents_fullInclusion ..)
    ((pants (R := R)).represents_fullInclusion ..)

private lemma sends_stack (x : pairedGenerators e) :
    ∃ y, e.member y ∧ (pairedInclusion e ≫ᵥ Excision.ChamberOverlap.stack R .bare
        (page 2)).Represents x y :=
  ⟨_, e.stack x.1.prop x.2.prop,
    PointedFunctor.represents_compose (sends e x) (stack_sends ..)⟩

private lemma sends_aft {p : Manifold.Collars.OrientedEmbedding (page 2) (page 2)}
    (s : Function.Surjective p.f) (x : pairedGenerators e) :
    ∃ y, e.member y ∧ (pairedInclusion e ≫ᵥ reversedStack R .bare p).Represents x y :=
  ⟨_, e.stack x.2.prop (e.place p s x.1.prop),
    PointedFunctor.represents_compose (sends e x) (PointedFunctor.represents_compose
        (sends_cross ..)
      (PointedFunctor.represents_compose (PointedFunctor.represents_tensor
            (PointedFunctor.represents_unit ..)
        (pushforward_sends ..)) (stack_sends ..)))⟩

private lemma positiveVertical {x y : pantsWire} (a : e.member x) (b : e.member y) :
    Morita.HasUpperBound (Morita.cohomSupport ((pants (R := R)).A.homComplex x y)) 0 := by
  rintro d ⟨u, g, n⟩
  exact e.low a b u g n

private lemma positiveVertical_pairedGenerators (x y : pairedGenerators e) :
    Morita.HasUpperBound (Morita.cohomSupport ((pairedGenerators e).A.homComplex x y)) 0 :=
  KernelClass.upperBound_tensor (positiveVertical e x.1.prop y.1.prop)
    (positiveVertical e x.2.prop y.2.prop)

private lemma positiveVertical_cross {p : Manifold.Collars.OrientedEmbedding (page 2) (page 2)}
    (s : Function.Surjective p.f) {x z : pantsWire}
    (a : e.member x) (b : e.member z) :
    Morita.HasUpperBound
      (((reversedStack R .bare p).rightAdjoint ≫ᶜ (Excision.ChamberOverlap.stack R .bare
              (page 2)).kernel).spectrum z x)
      0 := by
  rw [← KernelClass.unit_compose (Excision.ChamberOverlap.stack R .bare (page 2)).kernel,
      ← (mor e).rightAdjoint_kernel, KernelClass.assoc, ← KernelClass.assoc (reversedStack R .bare p).rightAdjoint,
      ← PointedFunctor.rightAdjoint_compose, ← PointedFunctor.kernel_compose]
  apply KernelClass.upperBound_zero
  · intro i
    obtain ⟨y, h, t⟩ := sends_aft e s i
    rw [KernelClass.spectrum_rightAdjoint t]
    exact positiveVertical e h b
  · intro i
    obtain ⟨y, h, t⟩ := sends_stack e i
    rw [t.spectrum]
    exact positiveVertical e a h
  · exact positiveVertical_pairedGenerators e

theorem crisp (D : CategoryAction R .bare) (wet : OverlapLaws R .bare)
    (Y : Manifold.Collars.CollaredPiece 2) (l : CylinderCover (page 2) Y.inside)
    {x z : pantsWire} (a : e.member x) (b : e.member z)
    {d} (u : (R.emptyBoundaryCategory .bare Y).bundled.cohomology
      ((R.emptyBoundaryOps.one .bare (Pages.PlanarCurves.slab 2) Y l.um).obj x)
      ((R.emptyBoundaryOps.one .bare (Pages.PlanarCurves.slab 2) Y l.zm).obj z))
    (g : Morita.Homogeneous d u) (n : u ≠ 0) : d.1 ≤ 0 := by
  have k := positiveVertical_cross e l.deckSurjective a b
  rw [← stacking_comparison D wet Y l,
      KernelClass.spectrum_compose_rightAdjoint (pushforward_sends _ _ _ _ _ x),
      (pushforward_sends _ _ _ _ _ z).spectrum] at k
  exact k d ⟨u, g, n⟩

end PageResolution.SlabSeparation

end

end OAI.Geometry.ExoticSphere
