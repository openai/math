module

public import OAI.DifferentialTopology.Handles.RealizeSlides
public import OAI.DifferentialTopology.Handles.IndexDecomposition

/-! A handle slide yields algebraically dual sphere families. Finger moves give disk fillings in their common exterior. The Whitney move gives geometric cancellation and hence a homeomorphism to the four-sphere. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def HandleSlidePrinciple :=
  ∀ {M Y : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
    [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y] [Nonempty Y]
    {I : Type} [Finite I] [DecidableEq I]
    {s : Trace M Y},
  HasDimension M 4 → SphereExtensionProperty M 1 → ClosedUnderSlides (J := I) s

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I : Type} [Finite I] [DecidableEq I]
 {D : I → M → twoSphere} {l p : FramedTwoSpheres I M}

abbrev CommonExterior (l p : FramedTwoSpheres I M) := openExterior l ∩ openExterior p
abbrev FillsExteriorLoops (l p : FramedTwoSpheres I M) :=
    SphereExtensionProperty ↥(CommonExterior l p) 2

def FingerMovePrinciple :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : FramedTwoSpheres I M} {D},
   AlgebraicallyDual l p D → SphereExtensionProperty M 1 →
   SphereExtensionProperty ↥(openExterior l) 2 → SphereExtensionProperty ↥(openExterior p) 2 →
   ∃ e : M ≃ₜ M, IsAmbientIsotopyEnd e univ ∧
      AlgebraicallyDual l (mapAttachingFamily e p) D ∧ FillsExteriorLoops l (mapAttachingFamily e p)

def WhitneyMovePrinciple :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : FramedTwoSpheres I M} {D : I → M → twoSphere},
   AlgebraicallyDual l p D → SphereExtensionProperty M 1 → FillsExteriorLoops l p → Nonempty (Orientation M planePair) →
   (∃ f : M → euclidean 4, DiffeoOn f (openExterior l)) →
   ∃ (k : M ≃ₜ M),∃ x y,GeometricCancellation (p:=2) (q:=2) l p k x y

variable {u : Trace X Y}

def MiddlePairPresentation (u : Trace X Y) (spring : Prop) :=
  ∃ M : CompactLevel, SphereExtensionProperty M 1 ∧ SphereExtensionProperty M 2 ∧
  ∃ (I : Type) (_ : Finite I) (_ : DecidableEq I) (l p : FramedTwoSpheres I M) (D : I → M → twoSphere)
     (s : Trace M X) (t : Trace M Y),
     AlgebraicallyDual l p D ∧
     SphereExtensionProperty ↥(openExterior l) 2 ∧ SphereExtensionProperty ↥(openExterior p) 2 ∧
     RealizesAttachingSpheres s l ∧ RealizesAttachingSpheres t p ∧ u = s.reverse •• t ∧
     (spring → FillsExteriorLoops l p)

abbrev AlgebraicallyDualPresentation (u : Trace X Y) := MiddlePairPresentation u False
abbrev PresentationWithExteriorFillings (u : Trace X Y) := MiddlePairPresentation u True

omit [DecidableEq I] in
lemma SphereTrace.sphereExtension_lower_exterior [Nonempty Y] (a : SphereTrace u)
    {s : Trace M X} (t : RealizesAttachingSpheres s l) [Nonempty M] :
   SphereExtensionProperty ↥(openExterior l) 2 :=
 let ⟨_, _, b, _⟩ := t
 let ⟨_, h⟩ := a.parametrizesSource
 b.sphereExtension_exterior a.sourceDim ((fill_euclideanSphere (by decide)).of_homeomorph h.toHomeomorph)

omit [DecidableEq I] in
lemma SphereTrace.sphereExtension_upper_exterior [Nonempty Y] (a : SphereTrace u)
    {s : Trace M Y} (t : RealizesAttachingSpheres s p) [Nonempty M] :
    SphereExtensionProperty ↥(openExterior p) 2 :=
 let ⟨_, _, b, _⟩ := t
 b.sphereExtension_exterior a.targetDim a.targetDisks

lemma exists_algebraically_dual_presentation [Nonempty Y] (m : HandleSlidePrinciple)
    (a : SphereTrace u) : AlgebraicallyDualPresentation u := by
 classical
 have : Nonempty X :=
    a.parametrizesSource.elim fun f _ => (unitEuclideanSphere_ne (by decide)).map f
 obtain ⟨M, e, k, r, I, J, _, _, l, q, _, _, _, _, b, d, v⟩ := a.handlePresentation
 have t : RealizesAttachingSpheres b.trace.withCylinder l := ⟨_, _, b, rfl⟩
 have j : RealizesAttachingSpheres d.trace.withCylinder q := ⟨_, _, d, rfl⟩
 obtain ⟨_, _, h, p⟩ := ClosedUnderSlides.exists_framedDualData t j k
     (by rw [←v]; exact a.traceExtendsSpheres) (a.sphereExtension_lower_exterior t) (a.sphereExtension_upper_exterior j) (m e k) (m e k)
 obtain ⟨_, f, y⟩ := h.exists_algebraicallyDual p e
 exact ⟨M, k, r, I, _, _, l, _, _, _, _, f, a.sphereExtension_lower_exterior t, a.sphereExtension_upper_exterior y, t, y, v, nofun⟩

lemma exists_presentation_with_exterior_fillings [Nonempty Y] (d : FingerMovePrinciple)
    (a : SphereTrace u) (p : AlgebraicallyDualPresentation u) :
    PresentationWithExteriorFillings u := by
 obtain ⟨M, e, j, I, _, _, l, r, D, s, t, h, w, v, q, y, k, _⟩ := p
 by_cases n : Nonempty I
 · obtain ⟨g, c, f, z⟩ := d h e w v
   have t := y.transport_isotopy c
   exact ⟨M, e, j, I, _, _, l, _, _, s, _, f, w, a.sphereExtension_upper_exterior t, q, t, k, fun _ => z⟩
 have := not_nonempty_iff.mp n
 refine ⟨M, e, j, I, _, _, l, _, _, s, _, h, w, v, q, y, k, fun _ => ?_⟩
 unfold FillsExteriorLoops
 have : CommonExterior l r = openExterior l := by simp [CommonExterior, openExterior, coreImages]
 rwa [this]

lemma PresentationWithExteriorFillings.homeomorphic_sphere [Nonempty Y] (w : WhitneyMovePrinciple)
   (a : SphereTrace u) (p : PresentationWithExteriorFillings u) :
   Nonempty (Y ≃ₜ unitEuclideanSphere 5) := by
 obtain ⟨M, e, _, I, _, _, l, r, D, s, t, h, _, _, ⟨_, _, b, _⟩, ⟨_, _, d, _⟩, _, f⟩ := p
 obtain ⟨_, n⟩ := a.parametrizesSource
 suffices v : Nonempty (X ≃ₜ Y) from v.map fun j => (n.toHomeomorph.trans j).symm
 by_cases k : Nonempty I
 · obtain ⟨_, _, _, z⟩ := w h e (f trivial) (b.exists_productOrientation h.dimension n) (b.exists_exterior_chart n)
   exact ⟨(z.cancels_top b d).choose⟩
 have := not_nonempty_iff.mp k
 obtain ⟨v, _⟩ := b.homeomorph_of_empty_index
 obtain ⟨w, _⟩ := d.homeomorph_of_empty_index
 exact ⟨v.symm.trans w⟩

lemma sphere_recognition_of_handle_moves (m : HandleSlidePrinciple) (d : FingerMovePrinciple)
    (w : WhitneyMovePrinciple) :
    SphereRecognition := by
 intro _ _ _ _ _ _ _ _ _ _ a
 exact PresentationWithExteriorFillings.homeomorphic_sphere w a (exists_presentation_with_exterior_fillings d a (exists_algebraically_dual_presentation m a))

end DifferentialTopology.Handles

end

end

end OAI
