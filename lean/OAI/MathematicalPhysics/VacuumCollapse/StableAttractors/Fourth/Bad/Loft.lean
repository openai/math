module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Core

/-!
# Quantitative macro templates for optical corridors

ESector.3, EBad.5. Each loft gives wide room along a ruling segment
in which to fit narrower corridors as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set ER Axial Rough
open Ep (K H)

/-- A chart following a macroscopic line, with the quantitative data needed
to fit corridors of arbitrarily small inverse-subpower transverse and longitudinal
widths.

`μ` specifies offset and centering. `A` is a low-order-bound constant, small enough in
terms of total time for corridor estimates. `L` is used for subpower geometry
(chart extents etc.) not affecting that budget. -/
structure Loft where
  B : Box
  r : Radius
  μ : X 4
  A : ℝ
  L : ℝ
  deriving Inhabited

namespace Loft

/-- Center in chart coordinates at clock time `u`. -/
def port (d : Loft) (u : ℝ) : X 4 :=
  Function.update d.μ 1 (u - d.μ 1)

/-- Test-points: 1/L-neighborhood of center along line. -/
def tests (d : Loft) (l : Ruling) (T : X 4 → ℝ) (s e : ℝ) : Set (X 4) :=
  {x | ∃ t ∈ Icc s e, dist x (d.port (T (l.pt t))) ≤ d.L⁻¹}

variable [Epoch]

/-- Power tolerance for tracking error. -/
def tolerance [Cur] : ℝ :=
  H.val ^ (-Epoch.tiny 200_000_000)

/-- Scale used to price macro corridors. -/
def price [Cur] : ℝ :=
  H.val ^ Epoch.big 500_000

structure At [Cur] (ps : List Probe) (T : X 4 → ℝ) (d : Loft) (x : X 4) : Prop where
  mem : x ∈ d.B.dom
  clock : T (d.B.y x) = x 1 + d.μ 1
  jac : ‖d.B.J x‖ ≤ d.L
  inv : ‖(d.B.J x).inv‖ ≤ d.L
  frame : ‖d.B.frame x‖ ≤ d.L
  screen (i : Fin 2) : |d.B.D x (screen i)| ≤ tolerance
  low : LowAt ps d.B d.r d.A x

structure Valid [Cur] (ps : List Probe) (N : ℕ)
    (g : TenF) (a : X 4 → Aux ℝ) (l : Ruling) (T : X 4 → ℝ) (s e : ℝ) (d : Loft) : Prop where
  box : d.B.Valid
  metric : d.B.g = g
  aux : d.B.a = a
  A : 2 ≤ d.A
  L : 2 ≤ d.L
  time : d.A ^ N * (4 + (T (l.pt e) - T (l.pt s))) ≤ Real.log H.val
  continuous : ContinuousOn (T ∘ l.pt) (Icc s e)
  mono : MonotoneOn (T ∘ l.pt) (Icc s e)
  track : ∀ t ∈ Icc s e, dist (d.B.y (d.port (T (l.pt t)))) (l.pt t) ≤ tolerance
  at_point : ∀ x ∈ d.tests l T s e, At ps T d x

/-- Usable template: covers the clock segment, tracks well, has low-order
bounds and time budget (`Valid`); moreover L (hence inverse width) is
subpower, and we have rough estimates at all fixed orders. -/
structure Good (ps : List Probe) (N : ℕ)
    (g : ℋ TenF) (a : ℋ (X 4 → Aux ℝ)) (l : ℋ Ruling) (T : ℋ (X 4 → ℝ))
    (s e : ℋ ℝ) (d : ℋ Loft) : Prop where
  valid : Ev (Valid ps N g a l T s e d)
  subpower : K.Bd 0 d.L
  coarse (w : List (Fin 4)) : Ev (∀ x ∈ d.tests l T s e,
    CoarseAt d.B x w (price ^ (w.length + 1)))

end Loft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
