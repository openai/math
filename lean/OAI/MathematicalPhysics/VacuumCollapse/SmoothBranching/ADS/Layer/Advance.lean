module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base

/-!
# Advancing through reflection

ADg–ADi and final propagation in ADl. Pulse on the window,
through rays and null sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ADS.Tangent

variable [Request] [Design] [Scene] [Clocks]

/-- Through rays and through a cut of the sheet. -/
structure Rays (k : ℕ) (p : Pol) (b : Hy (cyl → cyl)) (w : Window)
    (B : Hy Rep) (P : Hy Passage) : Prop where
  past : p = .past → ∀ c C : ℝ, (∀ θ : sph 2, c ≤ w.hi θ.1) →
    Ev (Ray.Shine P.W P.K (Ray.seam (2 * r0) m) (Ray.cap c C)
        (Ray.strip (b ∘ cylRev) (offset p B b) m (c + 1)) ∧
      Ray.OnSeam (2 * r0) m (Ray.cap c C) P.E)
  future : p = .future → ∀ (d : sph 2 → ℝ) (d' : Hy (sph 2 → ℝ)),
    (∀ θ : sph 2, d θ < w.hi θ.1) → Ray.CutTends (k + 10) d' d → ∀ j : ℕ,
    Ev (∃ last : sph 2 → ℝ, Cd (sph 2) line k last ∧
      ClockClose k (tol j) (moving m (offset p B b) last) d ∧
      Ray.Land P.W P.K k (Ray.seam (2 * r0) m) d' b last ∧
      Ray.OnCut (2 * r0) m d' P.E)

/-- From a window, the leg solution on its strip, and an adjusted
marking we can make a final piece with the report of its wall
waveform. If going into the past, the late-departing markers
(as used here from an interval of bounded retarded times) land
in a predictable strip of the wall. Toward the future the incoming
cut of a null sheet yields a final sheet, and the moving last cut
is controlled through k derivatives.

We can build the piece to the requested order, or build it smooth
with estimates through the requested order (controlled by `smooth`). -/
class API : Prop where
  run (smooth : Bool) (k : ℕ) (p : Pol) {T : Hy ℝ} {B g : Hy Rep} {b : Hy (cyl → cyl)}
      {w : Window}
      (hk : 30 ≤ k) (hB : Ahead B) (hb : Adjusted T b) (hg : LegEnd smooth (cost k) w B g) :
    ∃ P : Hy Passage, Report smooth k p b w B g P ∧ Rays k p b w B P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
