module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Swing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Cap swing geometry: intermediate tests

Internal seam between path/patch construction and long swing geometry.
Work with launch at time zero and with CSS fields frozen at slice zero.
`Run` packages consequences of the path for an exiting ray, in particular
exact zero energy. `Testing` packages consequences along a perturbed
sequence of such runs, in particular a terminal horizontal vector, if
warranted by a non-fast test on the base. `Target` is the cap geometry
needed before the final patch bookkeeping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingGeom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl Ray Filter

abbrev both : Side → Horizon := fun _ => sphereH

section
variable (g : Pair) (h : Side → Horizon) (z : Phase 3)

abbrev band (s : Side) (t : ℝ) := through g s 0 t z

abbrev tail := band g z .outer

/-- Fast contact plane transported along this exit. -/
abbrev fan (s : Side) (t : ℝ) := fastAt g h 0 z s t

/-- Velocity is in that plane; zero energy. -/
structure Run : Prop where
  exits : Exits g 0 z
  energy {s t} (ht : Window g s 0 t z) :
    H (g s) 0 0 (band g z s t) = 0
  unit {s t} (ht : Window g s 0 t z) :
    H (g s) 0 0 (dir (band g z s t)) = 0
  time {s t} (ht : Window g s 0 t z) :
    rhs (g s) 0 0 (band g z s t) ∈ fan g h z s t

/-- Test for a mode that should survive the terminal leg (not outer fast). -/
def Lives :=
  ∃ w ∈ fan g h z .outer (birth g 0 z),
    w ∉ fast .outer (g .outer) (h .outer) (birth g 0 z)
      (tail g z (birth g 0 z))

/-- A mode candidate at this slice. The vector lives at unit
momentum; for the projection test only its position is needed. -/
structure Mode (t : ℝ) (w : Phase 3) : Prop where
  position : ∃ p, (w.1, p) ∈ fan g h z .outer t
  contact : taut (dir (tail g z t)) w = 0
  energy : fderiv ℝ (H (g .outer) 0 0) (dir (tail g z t)) w = 0

end

/-- Perturbed exits. If `Lives` at limit geometry, the perturbed exit
seen at any unlimited positive time has a mode limiting to a nonzero
horizontal vector (i.e., here, tangent to the cap lift). -/
structure Testing (g₀ : Pair) (z₀ : Phase 3)
    (g : ℋ Pair) (h : ℋ (Side → Horizon)) (z : ℋ (Phase 3)) : Prop where
  runs : Ev (Run g h z)
  start : Cv (birth g 0 z) (birth g₀ 0 z₀)
  finite {t : ℋ ℝ} {t₀ : ℝ} : Ev (birth g 0 z ≤ t) → Cv t t₀ →
    Cv (tail g z t) (tail g₀ z₀ t₀)
  align {t : ℋ ℝ} : Follows t atTop →
    ∃ θ ∈ shell 3, Cv (dir (tail g z t)) (horLift .outer sphereH 0 θ)
  mode : Lives g₀ both z₀ →
    ∀ {t : ℋ ℝ}, Follows t atTop →
    ∀ {θ}, θ ∈ shell 3 →
    Cv (dir (tail g z t)) (horLift .outer sphereH 0 θ) →
    ∃ (w : ℋ (Phase 3)), Ev (Mode g h z t w) ∧
      ∃ w₀ : Phase 3, w₀.1 ≠ 0 ∧ Cv w w₀ ∧
        ∃ v, w₀ = fderiv ℝ (horLift .outer sphereH 0) θ v

/-- The reference ray stays strictly on pre-crossing side at every finite
outer time. Its rank (projection of the fan) is everywhere ≥1 and eventually
full. On perturbed rays we can actually get to the far side, retaining
late full rank up to that point. -/
structure Target (g₀ : Pair) (z₀ : Phase 3) (north target drift : X 3) : Prop where
  target_shell : target ∈ shell 3
  drift_shell : drift ∈ shell 3
  tangent : target ⬝ᵥ drift = 0
  gap (t : ℝ) : birth g₀ 0 z₀ ≤ t → 0 < gapOut g₀ both 0 z₀ t
  rank (s : Side) (t : ℝ) :
    Window g₀ s 0 t z₀ → Projects 1 (fan g₀ both z₀ s t)
  full : ∀ᶠ t in atTop, Projects 2 (fan g₀ both z₀ .outer t)
  late {g : ℋ Pair} {h : ℋ (Side → Horizon)} {z : ℋ (Phase 3)}
      {pole : ℋ (ℝ → Phase 3)} {μ : ℋ ℝ} :
    SwingInput g₀ north target drift g h pole μ → Testing g₀ z₀ g h z →
    ∃ endX : ℋ ℝ, Follows endX atTop ∧ Ev (gapOut g h 0 z endX < 0) ∧
      ∀ {t : ℋ ℝ}, Follows t atTop → Ev (t ≤ endX) →
        Ev (Projects 2 (fan g h z .outer t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingGeom
