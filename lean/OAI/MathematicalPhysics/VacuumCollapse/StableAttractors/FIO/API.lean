module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup.Solution

-- internal

/-!
# Sharp bounds and microlocal right inversion for seam FIOs
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Chart
variable (C : Chart)

theorem synth_apply (A : C.Cols E F) (v : C.Tile → E) (y : Y) :
    C.synth A v y = ∑ t ∈ C.tiles, A t y (v t) := rfl

/-- Solution coefficients vanish on inactive tiles. -/
theorem solve_zero [CompleteSpace F] (A : C.Cols E F) (b : C.Tile → F →L[ℂ] E) (u : Y → F)
    (t : C.Tile) (ht : t ∉ C.tiles) : C.solve A b u t = 0 := /-impl-/
  solve_zero_aux A b u t ht

end Chart

namespace Setup
variable {P : Setup}

/-- Related phase-space point unique modulo close movement. -/
theorem Good.rel_unique (h : P.Good) {t : ℋ P.C.Tile} {z z' : ℋ Phase}
    (hz : P.Rel t z) (hz' : P.Rel t z') : P.Close z z' := /-impl-/
  h.rel_unique_aux hz hz'

variable {A : ℋ (P.C.Cols E F)} {v : ℋ (P.C.Tile → E)}

theorem Wave.synth_field (hA : P.Wave A) (h : P.Good) (hv : P.K.Modt (P.C.size v)) :
    P.Field (P.C.synth A v) := /-impl-/
  hA.synth_field_aux h hv

variable [FiniteDimensional ℂ F]

/-- Every synthesis hit must come from a significant coefficient on a related tile. -/
theorem Wave.rel_of_synth_hit (hA : P.Wave A) (h : P.Good) (hv : P.K.Modt (P.C.size v))
    {z : ℋ Phase} (hz : P.Hit (P.C.synth A v) z) :
    ∃ t : ℋ P.C.Tile, Ev (t ∈ P.C.tiles) ∧ ¬ P.K.Negl (v t) ∧ P.Rel t z := /-impl-/
  hA.synth_hit h hv hz

variable {r : ℋ (P.C.Tile → E →L[ℂ] F)} {c : ℝ} {L : ℋ ℝ}

/-- Sharp wave synthesis norm bound. Up to power-small error, cost
only a bound `L` for the principal matrices. -/
theorem Principal.synth_bound (hA : P.Principal A r c) (h : P.Good)
    (hn : Ev (0 ≤ L)) (hr : Ev (∀ t ∈ P.C.tiles, ‖r t‖ ≤ L)) :
    Ev (∀ v, Ltwo (P.C.synth A v) ≤ (L + P.K.val ^ (-c / 2)) * P.C.size v) := /-impl-/
  (hA.bound h hn hr).mono (fun h => h.synth)

/-- Right inversion for full fields using tile-wise principal right inverses
of cost `L`. Gives sharp norm bound, negligible error to all orders,
microlocal control of coefficients. -/
theorem Principal.solve [CompleteSpace F]
    (hA : P.Principal A r c) (h : P.Good) {b : ℋ (P.C.Tile → F →L[ℂ] E)}
    (hn : Ev (0 ≤ L)) (hL : P.K.Bd 0 L)
    (hb : Ev (∀ t ∈ P.C.tiles, ‖b t‖ ≤ L ∧ ∀ f, r t (b t f) = f))
    {u : ℋ (Y → F)} (hu : P.Field u) (hf : P.Full u) :
    P.Solution A u (P.C.solve A b u) L (c / 8) := /-impl-/
  (hA.inverse h hn hL hb).solution hu hf

end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO
