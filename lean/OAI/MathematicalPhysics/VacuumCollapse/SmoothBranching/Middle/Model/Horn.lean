module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Interface for the Wide upgrade when data are model AF

The `Composer` constructs a comparison profile adequate to recover the
strong scri weights for model-AF members of a Wide launch. Cf. CLK W5.

* `Bass`: scaled data estimates; `Tune` gives these on Wide model-AF data.
* `Signal`: comparison in DN coordinates. Contains in particular a proxy,
  a single ambient metric which matches the comparison to the target order
  and preserves the very-high-order bounds required by the Wide proof.
* `Unison`: estimate for static scaling, convenient in grafting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Far.Model
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

abbrev Param := ℝ × ℝ
abbrev Map4 := V 4 → V 4

/-- Wide and strong blow-up weights for comparison (`Tracks`). -/
def w1 (R : ℝ) := √R
def w3 (R : ℝ) := R * √R

/-- Euclidean plus linear model data on scale `R`. -/
def baseline (m : ℝ) (B : V 3 → Mat 3 3) (R : ℝ) : Data :=
  Data.euclidean + R⁻¹ • (Plane.data m B - Data.euclidean)

/-- A model-AF datum, including the estimates of interest.
`j` is the high derivative count needed on emerging from the profile
builder. The much more accurate comparisons, with weight `w3` on errors,
can have far fewer derivatives. -/
structure Bass where
  j : ℕ
  d : Data
  m : ℝ
  B : V 3 → Mat 3 3
  hj : 5000 ≤ j
  tt : Plane.TT 5000 B
  vac : d.SmoothVac
  high {x : V 3} (hx : x ≠ 0) :
    Tracks (j + 200) atTop w1 (fun _ => Data.euclidean) (fun R => d.zoom R) x
  low {x : V 3} (hx : x ≠ 0) :
    Tracks 980 atTop w3 (baseline m B) (fun R => d.zoom R) x

class Tune : Prop where
  ready {d : Data} {j : ℕ} (hj : 5000 ≤ j)
    (hw : Wide (j + 500) d) (hm : d.ModelAF) : ∃ b : Bass, b.d = d ∧ b.j = j

def tube (G : ℝ) : Set (V 4) := coneSlab 1 (G / 32)

/-- Ramp-coordinate metric in the comparison. -/
def target (F : Form) (r : ℝ → Map4) (R : ℝ) : Met :=
  Coord.pullback (r R) (Far.phys (F (par R)))

/-- Comparison for a particular gate value G. `r R` : mixed ramp. -/
structure Reprise (j : ℕ) (d : Data) (F : Form) (G : ℝ)
    (r : ℝ → Map4) (proxy : Met) : Prop where
  ramp_map {x} : x ∈ tube G → TendsCAt 300 atTop r (ramp 0 G) x
  ramp_trace (R : ℝ) (z : V 3) : r R (tx 1 z) = tx G z
  met {x} : x ∈ tube G → TendsCAt 300 atTop (target F r) (rampMet 0 G) x
  gauge {x} : x ∈ tube G → ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x,
    Far.DN (F (par p.1) (r p.1 p.2)) (r p.1 p.2)
  ricci {x} : x ∈ tube G →
    Tracks 298 atTop w3 0 (fun R => Coord.ricci (target F r R)) x
  trace {z : V 3} : z ≠ 0 →
    Tracks 298 atTop w3 (fun R => Coord.sliceData (target F r R) 0) (fun R => d.zoom R) z
  symmetry {x} : x ∈ tube G → ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x,
    (scale p.1 proxy p.2).IsSymm
  high {x} : x ∈ tube G →
    Tracks j atTop w1 (fun _ => rampMet 0 G) (fun R => scale R proxy) x
  low {x} : x ∈ tube G → Tracks 250 atTop w3 (target F r) (fun R => scale R proxy) x

structure Signal (j : ℕ) (d : Data) (F : Form) : Prop extends Regular F where
  tends {x : V 4} : sp x ≠ 0 → x 0 ∈ Ioo 0 1 →
    TendsCAt 300 atTop (fun R => F (par R)) (Static.h 0) x
  reprise {G : ℝ} : G ∈ Ioo 0 1 → ∃ r proxy, Reprise j d F G r proxy

class Composer : Prop where
  song (b : Bass) : ∃ F, Signal b.j b.d F

class Unison : Prop where
  high {m G : ℝ} (hm : 0 < m) (hG : G ∈ Ioo 0 1)
    {x} (hx : x ∈ tube G) (j : ℕ) :
    Tracks j atTop w1 (fun _ => rampMet 0 G) (fun R => scale R (rampMet m G)) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
