module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Track driver

An internal tracking problem capturing the variable-scale issues of Ak3.

* `Drive`: A path of temporal metrics and null graphs. All periodic in time.
  Starts at a pin (saddle-node), then strict bunching.
* `Run`: Actual metrics (eventually in a sequence) obtained by rolling
  slowly along the drive. Start near zero but positive path parameter.
* `Solver`: Tracking by actual null graphs, with C^k convergence.
  Pace picked from the drive alone.

The proof uses Aj's gauge at zero and the graph transform (`Graph.HJ`).
See the solver implementation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Path parameter. -/
abbrev Knob := unitInterval

/-- Ambient angle. -/
abbrev Ang := V 3
abbrev Q := ℝ × Ang

/-- Temporal metric. -/
abbrev MetricFn := V 4 → Mat 4 4

def shell : Set Q := {q | rad q.2 = 1}
def bounds : Set ℝ := Ioo 0.136 0.183

structure Drive where
  /-- Target derivative order. -/
  k : ℕ
  P : ℝ
  g : Knob → MetricFn
  r : Knob → Q → ℝ
  /-- Pole parameters at the pin. -/
  src : Ang
  sink : Ang
  χ : ℝ
  /-- Splitting coefficient. -/
  c : ℝ

namespace Drive

variable (d : Drive)

def Γ (u : Knob) : RadGraph := ⟨d.r u⟩

def scene : Scene := ⟨d.P, d.g 0, d.Γ 0, d.src, d.sink, d.χ⟩

def b (u : Knob) (q : Q) := angular (d.g u) ((d.Γ u).jet q)
def B (u) := HJ.Ambient.B (d.b u)
def a (u : Knob) (q : Q) := alpha (d.g u) ((d.Γ u).jet q)

structure OK : Prop where
  order : 2 ≤ d.k
  pin : d.scene.Local d.k
  metric (u) : Function.Periodic (d.g u) (tx d.P 0)
  sliced (u p) : Sliced (d.g u p)
  sheet (u) : Function.Periodic (d.r u) (d.P, 0)
  range (u) : MapsTo (d.r u) shell bounds
  g_tends (u p) : TendsCAt (d.k + 10 : ℕ) (𝓝 u) d.g (d.g u) p
  r_tends (u q) : TendsCAt (d.k + 10 : ℕ) (𝓝 u) d.r (d.r u) q
  null (u) (q : Q) : rad q.2 = 1 → speed (d.g u) ((d.Γ u).jet q) = 0
  c_pos : 0 < d.c
  split : Tendsto (fun u => (d.r 0 (0, d.src) - d.r u (0, d.src)) / Real.sqrt u)
    (𝓝[>] 0) (𝓝 d.c)
  slow (p) : TendsCAt 3 (𝓝[>] 0) (fun u : Knob => (Real.sqrt u)⁻¹ • (d.g u - d.g 0)) 0 p
  strict (u : Knob) : 0 < u → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ s t x, T ≤ t - s →
    rad x = 1 → ∀ j ≤ d.k + 4,
      gain (d.B u) (d.a u) s t x * ‖NS.jacStep (d.B u) t s x‖ ^ j < ε

end Drive

/-- Sequence index j, epoch n (`n*P` through `(n+1)*P`). Start at parameter
δ, slowly roll according to u. -/
structure Run where
  δ : ℕ → Knob
  u : ℕ → ℤ → Knob
  g : ℕ → MetricFn

/-- Time translation on E metrics. -/
def slide (t : ℝ) (g : MetricFn) (p : V 4) := g (p + tx t 0)

/-- Intermediate scale between u and √u. -/
def mid (u : Knob) : ℝ := Real.sqrt u * Real.sqrt (Real.sqrt u)

namespace Run

variable (r : Run)

structure OK (d : Drive) (pace : Knob → ℝ) : Prop where
  δ_pos (j) : 0 < r.δ j
  δ_lim : Tendsto r.δ atTop (𝓝[>] 0)
  lower (j n) : r.δ j ≤ r.u j n
  slow (j n) : dist (r.u j n) (r.u j (n + 1)) ≤ pace (r.δ j)
  early : ∀ N : ℤ, ∀ᶠ j in atTop, ∀ n ≤ N, r.u j n = r.δ j
  core (j p) : p 0 ≤ 1 → r.g j p = d.g 0 p
  cd (j) : ContDiff ℝ (d.k + 6 : ℕ) (r.g j)
  sliced (j p) : Sliced (r.g j p)
  /-- Comparing at an arbitrary epoch with the frozen drive metric, the error
  is o(mid); even o(δ) further out. -/
  err {ι : Type} (l : Ultrafilter ι) (J : ι → ℕ) (N : ι → ℤ) (z : Knob → ℝ) :
    Tendsto J l atTop → (z = mid ∨ z = (↑) ∧ Tendsto N l atTop) → ∀ p,
      TendsCAt (d.k + 4 : ℕ) l
        (fun i => (z (r.δ (J i)))⁻¹ • (slide (N i * d.P) (r.g (J i)) - d.g (r.u (J i) (N i)))) 0 p

structure At (d : Drive) (j : ℕ) (H : RadGraph) : Prop where
  range : MapsTo H.r shell bounds
  reg : H.Reg d.k univ
  null (q : Q) : rad q.2 = 1 → speed (r.g j) (H.jet q) = 0
  core (q : Q) : rad q.2 = 1 → q.1 ≤ 0 → H.r q = d.r 0 q

structure Solution (d : Drive) (H : ℕ → RadGraph) : Prop where
  late : ∀ᶠ j in atTop, r.At d j (H j)
  /-- Comparing after arbitrary epoch shifts, track the sheet of the limiting
  drive position on the sphere, including derivatives. -/
  track {ι : Type} (l : Ultrafilter ι) (J : ι → ℕ) (N : ι → ℤ) (u : Knob) :
    Tendsto J l atTop → Tendsto (fun i => r.u (J i) (N i)) l (𝓝 u) →
      TendsCOn d.k l (fun i q => (H (J i)).r (q.1 + N i * d.P, angle q.2))
        (d.r u ∘ Aj.proj) shell

end Run

class Solver : Prop where
  solve (d : Drive) : d.OK → ∃ pace : Knob → ℝ, (∀ x, 0 < pace x) ∧
    ∀ r : Run, r.OK d pace → ∃ H, r.Solution d H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
