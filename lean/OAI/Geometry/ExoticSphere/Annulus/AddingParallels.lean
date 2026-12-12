import OAI.Geometry.ExoticSphere.Annulus.VacuumSummand
import OAI.Geometry.Skein.SolidTorus.EmbeddedTori

/-!
Adding an oppositely signed pair in a tube preserves the weight and makes the original object a
retract when compactly supported second cohomology has no two-torsion.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.VacuumSummand
open Set Function
open Decomposition Skein.EnhancedSewing AnnularWords
open Skein.FramedCurve Skein.SolidTorus MixedDiagrams
open Skein.PhasedTangle hiding Fiber LocalPhases

def Split {F : Skein.TangleOperad} (g : MixedEvaluation F) : Prop :=
  ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {u}
    (P : EmbeddedSolidTorus M.inside),
    NoTwoTorsion M.inside.X →
    ∀ x ∈ g.val i u P.framedLink,
      ∃ y ∈ g.val i u (P.act pairFrame), Nonempty ((F.category i).Retract x y)

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {S : PhasedCategories}
  (F : Skein.TangleOperad.PerfectAction H S) (g : MixedEvaluation F.action)

private abbrev liftedVacuum := Skein.TangleOperad.Color.empty .lifted AnnularDomain

private lemma realizes_retract (w : PhasedTangle (nil .lifted AnnularDomain))
    (a : Ribbon (Inner AnnularDomain)) (fits : a.CompatibleFrame w.tangle.w) :
    (F.action.forgetPhase liftedVacuum).obj (F.action.objectOfBasedTangle w) ∈
      g.val AnnularUnit 0 a := by
  have t := g.val_actual liftedVacuum (decoratedTangle w) rfl fits
  rw [g.wt_nil] at t
  exact g.val_erase t

theorem split {b : CylinderOps} (k : AnnularModelAt S b models .lifted)
    (funnel : TransportGeneration g) (free : NoTwoTorsion AnnularDomain.inside.X) : Split g := by
  have step : (Ribbon.empty _ |>.place cylinderEquiv).AdmitsFraming 0 := by
    rw [Ribbon.place_empty]
    exact Ribbon.accept_empty
  suffices h : ∀ x ∈ g.val AnnularUnit 0 ((Ribbon.empty _).place cylinderEquiv),
      ∃ y ∈ g.val AnnularUnit 0 (pairFrame.place cylinderEquiv), Nonempty ((F.action.category AnnularUnit).Retract x y) by
    intro _ _ _ _ P n x hx
    exact funnel.retract step h P n x (by rw [EmbeddedSolidTorus.act_empty]; exact hx)
  intro x hx
  rw [Ribbon.place_empty] at hx
  obtain ⟨w, fw, ⟨r⟩⟩ := exists_pairFrame_vacuumRetract k
  let w' :=
    (S.emptyBoundaryOps.one .lifted VertexCharge.diskBundle.withoutBoundary AnnularDomain
        cylinderEquiv).obj w
  obtain ⟨r'⟩ := place_retract (N := AnnularDomain) S cylinderEquiv w r
  have fv : (pairFrame.place cylinderEquiv).CompatibleFrame w'.tangle.w := by
    unfold w'
    rw [(carry_place S cylinderEquiv w).eq]
    exact fw.place _
  have pv := realizes_retract F g w' _ fv
  have pe := realizes_retract F g emptyTangle _ Ribbon.compatibleFrame_empty
  obtain ⟨d, ⟨dc⟩⟩ := g.val_bare free pe hx
  let r₀ :
      (F.action.category liftedVacuum).Retract (F.action.objectOfBasedTangle emptyTangle)
        (F.action.objectOfBasedTangle w') :=
    r'.map (H.hull (S.emptyBoundaryCategory .lifted AnnularDomain)).inclusionFunctor
  let r₁ := r₀.map (F.action.forgetPhase liftedVacuum)
  let c :=
    (F.action.shift AnnularUnit).iso (writheShift d) ((F.action.forgetPhase liftedVacuum).obj
        (F.action.objectOfBasedTangle w'))
  exact ⟨_, g.val_shift pv c, ⟨r₁.shift dc c⟩⟩

end Annulus.ParallelCores.VacuumSummand

end

end OAI.Geometry.ExoticSphere
