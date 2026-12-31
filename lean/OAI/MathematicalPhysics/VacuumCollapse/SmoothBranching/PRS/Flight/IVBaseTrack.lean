module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic

/-!
Changing the distinguished chamber in tests for full flights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

set_option autoImplicit false

variable (g : Cyl.Fabric) (b : Bool)

public lemma shrink_face : shrink b (face true g) = shrink (!b) g := by
  cases b <;> simp [shrink]

public lemma home_face : home (face true g) b = home g (!b) := by
  unfold home
  simp only [shrink_face]

public lemma sheet_face : sheet (face true g) b = sheet g (!b) := by
  unfold sheet
  simp only [shrink_face]

public lemma seat_face : seat (face true g) b = seat g (!b) := by
  unfold seat pass acrossSky
  simp only [shrink_face, home_face]

public lemma away_face : away (face true g) b = away g (!b) := by
  unfold away
  simp only [shrink_face, seat_face]

public lemma awayLabel_face : awayLabel (face true g) b = awayLabel g (!b) := by
  unfold awayLabel
  simp only [sheet_face, shrink_face, seat_face]

private lemma track_face_of {x : V 3} (h : Track g (!b) x) : Track (face true g) b x where
  rail := by rw [sheet_face, shrink_face]; exact h.rail
  lens := by simpa only [seat_face, awayLens, away_face] using h.lens
  rank := by simpa only [awayRank, awayLabel_face] using h.rank

public lemma track_face (x : V 3) : Track (face true g) b x ↔ Track g (!b) x := by
  refine ⟨fun h => ?_, track_face_of g b⟩
  rw [← face_face true g]
  exact track_face_of _ _ (by simpa)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight
