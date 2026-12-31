module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import OAI.Geometry.PlaneColoring.Seven
public import OAI.Geometry.PlaneColoring.MeasurableProper
import OAI.Geometry.PlaneColoring.Transfer.StationaryLabelField
import OAI.Geometry.PlaneColoring.StationaryLawObstruction

/-!
# The chromatic number of the Euclidean plane

A proper six-coloring gives a stationary law on covers by
`Transfer.hasLaw_of_properColoring`. The obstruction `Cover.not_hasLaw`
rules out such a law. Together with `properColoring_seven`, this proves
`planeChromaticNumber_eq_seven` for arbitrary colorings of the plane.

`chromaticNumber_unitDistanceGraph` expresses the result using
Mathlib’s `SimpleGraph.chromaticNumber`.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring

open Problem160

/-- There is no proper six-coloring, with no regularity assumptions on the color classes. -/
theorem not_properColoring_six : ¬ ProperColoring 6 :=
  fun h => Cover.not_hasLaw (Transfer.hasLaw_of_properColoring h)

/-- Seven colors are necessary and sufficient to distinguish all pairs at distance one. -/
theorem planeChromaticNumber_eq_seven : planeChromaticNumber = 7 := by
  unfold planeChromaticNumber
  refine (Nat.sInf_upward_closed_eq_succ_iff ?_ 6).2
    ⟨properColoring_seven, not_properColoring_six⟩
  rintro m n h ⟨c, hc⟩
  exact ⟨Fin.castLE h ∘ c, fun x y hd => (Fin.castLE_injective h).ne (hc x y hd)⟩

/-- In Mathlib's graph formulation, the plane's unit-distance graph has chromatic number seven. -/
theorem chromaticNumber_unitDistanceGraph :
    (SimpleGraph.fromRel (fun x y : Plane => dist x y = 1)).chromaticNumber = 7 := by
  let G := SimpleGraph.fromRel (fun x y : Plane => dist x y = 1)
  have adj (x y : Plane) : G.Adj x y ↔ dist x y = 1 := by
    simp only [G, SimpleGraph.fromRel_adj, dist_comm y x, or_self]
    exact and_iff_right_of_imp fun hd he => by simp [he] at hd
  have colorable (n : ℕ) : G.Colorable n ↔ ProperColoring n := by
    constructor
    · rintro ⟨c⟩
      exact ⟨c, fun x y h => c.valid ((adj x y).2 h)⟩
    · rintro ⟨c, hc⟩
      exact ⟨SimpleGraph.Coloring.mk c fun h => hc _ _ ((adj ..).1 h)⟩
  exact (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 6)).2
    ⟨(colorable 7).2 properColoring_seven, (colorable 6).not.mpr not_properColoring_six⟩

theorem exists_monochromatic_unit_pair (c : Plane → Fin 6) :
    ∃ x y, dist x y = 1 ∧ c x = c y := by
  by_contra! h
  exact not_properColoring_six ⟨c, h⟩

open _root_.MeasureTheory

theorem measure_monochromaticUnitPairs_pos (c : Plane → Fin 6) :
    0 < unitPairMeasure (monochromaticUnitPairs c) :=
  pos_iff_ne_zero.mpr fun h =>
    not_properColoring_six (properColoring_of_measure_monochromaticUnitPairs_eq_zero h)

/-- For a Lebesgue-measurable coloring, the monochromatic pairs also have positive
measure in the completed product of area and normalized arc length. -/
theorem completed_measure_monochromatic_pairs_pos (c : Plane → Fin 6)
    (hc : NullMeasurable c volume) :
    let μ := volume.prod circleArcMeasure
    let E : Set (Plane × UnitCircle) := {p | c p.1 = c (p.1 + p.2)}
    NullMeasurableSet E μ ∧ 0 < μ.completion E := by
  intro μ E
  have hE : E = Prod.map id Subtype.val ⁻¹' monochromaticUnitPairs c := by
    ext p
    exact ⟨fun h => ⟨mem_sphere_zero_iff_norm.mp p.2.property, h⟩, And.right⟩
  have hμ := (MeasurePreserving.id (volume : Measure Plane)).prod
    measurePreserving_val_circleArcMeasure
  have hs := nullMeasurableSet_monochromaticUnitPairs hc.aemeasurable
  rw [hE]
  refine ⟨hs.preimage hμ.quasiMeasurePreserving, ?_⟩
  rw [μ.completion_apply, hμ.measure_preimage hs]
  exact measure_monochromaticUnitPairs_pos c

end OAI.Geometry.PlaneColoring
