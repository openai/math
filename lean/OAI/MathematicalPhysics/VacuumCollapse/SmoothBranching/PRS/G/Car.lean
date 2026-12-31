module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Steps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Ripple

/-!
# Agreement and variation through the closed caps

See the plugging step (`Deck`) for the
input variation. We retain convergence of difference quotients
after lowering the slices, through the closed conformal wings,
at every point other than a possible singularity at the origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Car

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology

variable {X : Type}

/-- Further properties for a car with variations. Each side agrees
across all labels through the seam off zero, as germs (`bottom`).
The static agreement through the wedge is uniform (`edge`). -/
structure Adjust [TopologicalSpace X] (a : Car X) (r : Raw X) (T : ℝ) : Prop where
  prepared : Cabinet.Prepared a r
  local_zero : ∀ᶠ p in 𝓝 (0 : V 4), 0 ≤ p 0 → ∀ b x, p ∈ (a.cap b x).K
  ripple (b : Bool) {ι} (s : Ripple ι) [s.l.NeBot] {h} : s.Start r T h →
    ∃ v, ∀ z ∈ (a.cap b (r.label s.root)).area a.R, z ≠ 0 →
      ∀ᶠ y in 𝓝 z, s.Shake (a.cap b ∘ r.label) v y
  bottom (b) (i j : Pair) (y : V 3) : y ≠ 0 →
    ∀ᶠ p in 𝓝 (CapWing.base a.R y),
      let c := (a.cap b (r.label i)).c
      let d := (a.cap b (r.label j)).c
      c.g p = d.g p ∧ c.Ω p = d.Ω p
  edge (b) (z : V 4) : z ∈ CapWing.wedge a.R → ∀ᶠ p in 𝓝 z, ∀ x,
    let c := (a.cap b x).c
    let d := Quiet.edge 1 a.R
    c.g p = d.g p ∧ c.Ω p = d.Ω p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Car
