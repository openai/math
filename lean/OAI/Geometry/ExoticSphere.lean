import OAI.CategoryTheory.BigradedDG.KoszulTest
import OAI.CategoryTheory.BigradedDG.Morita.TensorTorsion
import OAI.CategoryTheory.BigradedDG.PositivePart
import OAI.CategoryTheory.BigradedDG.RestrictionSquare
import OAI.CategoryTheory.BigradedDG.SupportInduction
import OAI.CategoryTheory.BigradedDG.TestedCofibers
import OAI.Geometry.ExoticSphere.BallEvaluation
import OAI.Geometry.ExoticSphere.Charge.MatchedCap
import OAI.Geometry.ExoticSphere.Charge.PolygonDetector
import OAI.Geometry.ExoticSphere.Jet.HandleEstimates
import OAI.Geometry.ExoticSphere.Pages.CableBound
import OAI.Geometry.ExoticSphere.Pages.StackCrossings
import OAI.Geometry.ExoticSphere.Recognition
import OAI.Geometry.ExoticSphere.Restoration.Square
import OAI.Geometry.ExoticSphere.Sweep.LeadingTerm
import OAI.Geometry.ExoticSphere.Western.Checkerboard
import OAI.Geometry.ExoticSphere.Western.FreeCollars
import OAI.Geometry.ExoticSphere.Western.Gluing
import OAI.Geometry.ExoticSphere.Western.HighSwitch
import OAI.Geometry.ExoticSphere.Western.LowSwitch
import OAI.Geometry.ExoticSphere.Western.OmittedAlgebra
import OAI.Geometry.ExoticSphere.Western.TestBound
import OAI.Geometry.ExoticSphere.Width.CapAction
import OAI.Geometry.ExoticSphere.Width.Channels
import OAI.Geometry.ExoticSphere.Width.Cubic
import OAI.Geometry.ExoticSphere.Width.PairingRestriction

namespace OAI.Geometry.ExoticSphere

section

open OAI.CategoryTheory.BigradedDG Detection

private theorem marked_ne_of_separates {I : Type} {A : Morita.IndexedCategory I} {i : I}
    {s : MarkedPairing A i} (cut : Cutting.CutMap s) (detect : s.Separates 4) :
    ClosedSkein.marked ≠ (4 : ℂ) • ClosedSkein.vacuum := by
  intro h
  apply detect
  rw [← cut.map_vacuum, ← cut.map_marked, h, map_smul, sub_self]

attribute [local irreducible] SewnEvaluation.eastModule SewnEvaluation.westModule
  Morita.Bimodule.comp MarkedPairing.Separates Traces.EastRelation Traces.WestRelation
  Morita.PointedBimodule.CofiberBound

set_option maxRecDepth 2000 in
/-- The class of the marked torus pair differs from four times the vacuum class. -/
theorem marked_ne_four_smul_vacuum : ClosedSkein.marked ≠ (4 : ℂ) • ClosedSkein.vacuum := by
  -- Carry the two classes and the trace relations through width and charge localization.
  let cut := Excision.BoundaryComparison.ordinaryComparison.cutWithRelations
    Excision.sewingEvaluations Excision.easternProductCharts Excision.westernProductCharts
  let traces := Excision.BoundaryComparison.ordinaryComparison.traceMovies.traces
    Excision.cylinderAction.eval_phasedFilm
  let west := Excision.sewingEvaluations.westModule Excision.westernProductCharts
  let width := Width.jointCapChange.transport traces west
    Sweep.sweep_graph_descent Sweep.leadingCoeff_bijective (Sweep.sweep_slides _)
    (Width.torus_chart_channels _) Width.polygonOperators Width.jointCapAction
    Width.matched_cubic_pole_free koszul_support_test supportInduction
  let charge := Charge.matchedCap.normalize Charge.vertex_charge_blocks
    Charge.chargeSewing_vacuum.1 adjointKernels localizedCorner blockSplitting supportInduction
    traces west
  let pairing := Charge.matchedCap.tracePairing adjointKernels traces west
  let transport := (width.trans charge).trans
    (pairing.extendTransport adjointKernels Restoration.finalLocalizations.full.map)

  -- The handle and cable estimates preserve the eastern vacuum.
  let cable := Pages.cableDecomposition.localizedBound Pages.cableAction layerDetectors
    normalized_bar_bound (Pages.checkerboardPages .three).property (Pages.simple_lines .three)
    (Pages.stack_bound .three) (Pages.cuffBinding_bound .three) Pages.cableBaseChange
    Pages.localized_cable_bound
  have polygon := PolygonVacuum.torsionBound_of_handle_and_cable
    Charge.polygonDetector Charge.polygonAction moduleLocalization has_derived_counits
    tensor_cofiber_bound tensor_denominator_bound Jet.handleEstimates.handleCoefficientData
    Jet.slotComparison.slotEstimate.comparison_strict Jet.slotComparison.slotEstimate_mark
    Jet.handleEstimates.cofiberBound cable
  have charged := polygon.survives_jetDenominators Charge.matchedCap.decomposition
    Charge.chargeSewing.full.localizedEvaluation Charge.chargeSewing.full.slot_eq_eval_X
  have east_nonzero := charged.survives_localization moduleLocalization
    Restoration.finalLocalizations.full.isLocalization

  -- A cofiber bound gives injectivity when tensoring with the western vacuum.
  have bounds (k) := Western.Cap.PageBounds.bound_all_pages (Western.disjoint_curve_bound k)
    ((Western.throughLinkDiagrams k).bound_single_pages (Western.low_switch_bound k)
      (Western.initial_high_switch_bound k) (Western.high_switch_bound k))
    (Western.checkerboard_degree_bound k (Pages.checkerboardPages .four).2
      (Pages.simple_lines .four) (Pages.stack_bound .four) (Western.checkerboard_resolution k))
  have closure := Western.width_zero_bound.closure upper_bound_test Sweep.leadingCoeff_bijective
    Western.omission_channels (fun L =>
      Sweep.corner_nilpotentPositiveModes upper_bound_test Sweep.sweep_graph_descent
        (Sweep.sweep_slides _) L.rightModule (Western.Cap.localizedAction adjointKernels
          Charge.chargeSewing))
  have test := Western.linkComparison.2.support_criterion (bounds .B) (bounds .C)
    Western.test_bound upper_bound_test Western.omitted_algebra_nonpositive closure
  have cofiber_bound := (test.restricted_cofiber_bound restrictionSquare
    (Pages.cuffBinding_bound .four) Western.westernGluing).bound_after_restoration
    Restoration.finalLocalizations

  -- Restore the omitted factor and apply the unit at slot ten.
  have axis := AxisComparison.strictComparisons_of_exceptionalBound has_derived_counits
    tensor_cofiber_bound Jet.axisExtension Jet.saddleFiltration Jet.exceptional_layer_bound
  have strict_omitted := Restoration.restorationSquare_omitted.strict tensor_cofiber_bound axis
  have strict_full := Restoration.restorationSquare_full.strict has_derived_counits
    testedCofibers tensor_cofiber_bound axis Jet.two_reflections
  have unit := Restoration.traceFactors.isUnit_slot_sub_scalar Restoration.finalLocalizations 10 4
  have detect := Restoration.OmittedFactor.detect_of_trace_involution
    (w := pairing.extend adjointKernels Restoration.finalLocalizations.full.map)
    positiveProjection adjointKernels moduleLocalization has_derived_counits
    strict_omitted strict_full Restoration.positiveInvolutions cofiber_bound east_nonzero
    (transport.east cut.east) (transport.west cut.west) 4 unit
  exact marked_ne_of_separates cut.toCutMap (transport.send.reflects_separation detect)

end

open scoped _root_.Manifold ContDiff Cap
open OAI.Topology.PuncturedSphere (Sphere₄)

/-- The capped manifold with its Euclidean atlas admits no diffeomorphism to the sphere. -/
theorem isEmpty_diffeomorph_sphere : IsEmpty (CappedManifold ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere₄) :=
  ⟨fun f => marked_ne_four_smul_vacuum (BallEvaluation.Sphere.marked_eq_four_smul_vacuum f)⟩

/-- There exists a smooth four-manifold homeomorphic but not diffeomorphic to the sphere. -/
theorem exists_homeomorph_isEmpty_diffeomorph_sphere_four :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
      (_ : IsManifold (𝓡 4) ∞ M) (_ : M ≃ₜ Sphere₄),
      IsEmpty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere₄) := by
  obtain ⟨e⟩ := Recognition.nonempty_homeomorph_sphere
  exact ⟨CappedManifold, _, _, inferInstance, e, isEmpty_diffeomorph_sphere⟩

end OAI.Geometry.ExoticSphere
