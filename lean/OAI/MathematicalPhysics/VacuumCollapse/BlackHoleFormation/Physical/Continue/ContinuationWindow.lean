module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Local continuation interface

Start with a chart-window `w` across a null hypersurface, with a
vacuum fill `g`. We get a new window with *two* vacuum fills sitting
over the first, isometric on the pre side. One fill does not even
locally occur in either the second fill or a given competitor.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Continue

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set
open scoped Matrix Matrix.Norms.Elementwise

structure Window where
  W : Set (V 4)
  d : V 4 → ℝ

abbrev Metric := V 4 → Mat 4 4

namespace Window
variable (w : Window)

def pre := {x ∈ w.W | w.d x < 0}
def edge := {x ∈ w.W | w.d x = 0}
def normal (g : Metric) (x : V 4) :=
  -((g x)⁻¹ *ᵥ fun i => pd i w.d x)

structure Filled (j : ℕ) (g : Metric) : Prop where
  openW : IsOpen w.W
  regD (x) : x ∈ w.W → ContDiffAt ℝ 30 w.d x
  reg (x) : x ∈ w.W → ContDiffAt ℝ j g x
  sliced (x) : x ∈ w.W → Sliced (g x)
  ric (x) : x ∈ w.W → Coord.ricci g x = 0
  null (x) : x ∈ w.edge →
    bil (g x) (w.normal g x) (w.normal g x) = 0 ∧ 0 < w.normal g x 0

structure Over (g : Metric) (v : Window) (h : Metric) (φ : V 4 → V 4) : Prop where
  cont : ContinuousOn φ w.W
  exits : MapsTo φ w.edge v.edge
  iso : (Lor.ofSlice g).IsoEmb (Lor.ofSlice h) 2 w.pre v.pre φ

variable {w} {j : ℕ} {g : Metric}

lemma Filled.open_pre (h : w.Filled j g) : IsOpen w.pre :=
  isOpen_iff_mem_nhds.mpr fun x hx => Filter.inter_mem (h.openW.mem_nhds hx.1)
    ((h.regD x hx.1).continuousAt (Iio_mem_nhds hx.2))

lemma Filled.deriv_ne (h : w.Filled j g) {x} (hx : x ∈ w.edge) :
    fderiv ℝ w.d x ≠ 0 := by
  intro e
  have z : (fun i => pd i w.d x) = 0 := by funext; simp [pd, e]
  simpa [normal, z] using (h.null x hx).2

end Window

/-- Local occurrence of a chart at x in the spacetime. -/
def Occurs {N : Mfd 4} (g : Metric) (x : V 4) (h : Lor N) (U : Set N) : Prop :=
  ∃ V, x ∈ V ∧ ∃ f, (Lor.ofSlice g).LocalIso h 2 V U f

class WindowAPI : Prop where
  pair {j : ℕ} {v : Window} {g} {N : Mfd 4} {h : Lor N} :
    200 ≤ j → v.Filled (j + 5) g → v.edge.Nonempty → h.Regular 3 univ →
    ∃ w : Window, ∃ φ g₁ g₂ x, x ∈ w.edge ∧
      w.Filled j g₁ ∧ w.Filled j g₂ ∧
      w.Over g₁ v g φ ∧ w.Over g₂ v g φ ∧
      ¬ Occurs g₁ x h univ ∧ ¬ Occurs g₁ x (Lor.ofSlice g₂) w.W

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Continue
