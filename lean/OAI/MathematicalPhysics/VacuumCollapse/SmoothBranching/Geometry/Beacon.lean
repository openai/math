module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Guides via one-period relays

Xa1.2, Xa1.3. Signals in the E annulus between beacon points marked on
period seams. We only need to mark these points, not the timelike lines
joining them. The signal condition towards the stop can be handled
separately (by the local flash test); it is not included in `Pilot`.

See also Id3; don't confuse with `World.Signal.Beacon`, a different
communication test, between I and E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Bichar World
open scoped Topology

/-- One-period timelike relay (in the closed annulus, i.e. the shell
between rim and stop). -/
def Hand (P : ℝ) (g : Met) (x y : V 3) : Prop :=
  (Lor.ofSlice g).Chron {p | sp p ∈ annulus} (tx 0 x) (tx P y)

/-- Mark for a beacon/guide at time zero: it admits the one-period relay
to itself. -/
def Pilot (P : ℝ) (g : Met) (x : V 3) : Prop :=
  Hand P g x x

/-- For a split upper ray, we can find pilot marks simply by displacing
the ray slightly in the favorable direction on the seam. (Covector raises
to the **past**, so add a small **positive** multiple of the spatial
momentum.) -/
def buoy (e : Phase) (ε : ℝ) : V 3 := e.1 + ε • e.2

/-- A mark coming from an entire vertical timelike line. Used at the
anchor. -/
structure Vertical (g : Met) (x : V 3) : Prop where
  mem : x ∈ annulus
  time (t : ℝ) : (Lor.ofSlice g).time (tx t x) (tx 1 0)

/-- Signals at the anchor (Xa1.2, Xc5).

* Exclude sufficiently ancient causal arrivals in pre-graph bands.
* Reach all of each post-graph band by timelike signals from the guide.

Here the graph is defined by vanishing of a gap, positive towards
the stop. -/
structure Clearance (g : Met) (gap : V 4 → ℝ) (x : V 3) : Prop where
  vertical : Vertical g x
  bands (ε : ℝ) (hε : 0 < ε) : ∃ D > 0,
    ∀ q : V 4, sp q ∈ annulus →
      (gap q ≤ -ε →
        ∀ p : V 4, (Lor.ofSlice g).Causal {p | sp p ∈ annulus} p q → q 0 - p 0 < D) ∧
      (ε ≤ gap q →
        (Lor.ofSlice g).Chron {p | sp p ∈ annulus} (tx (q 0 - D) x) q)

variable {P : ℝ} {g : Met} {x y : V 3}

theorem Hand.chron (h : Hand P g x y) :
    (Lor.ofSlice g).Chron {p | sp p ∈ annulus} (tx 0 x) (tx P y) := h

theorem Hand.left (h : Hand P g x y) : x ∈ annulus :=
  sp_tx 0 x ▸ (show sp (tx 0 x) ∈ annulus from h.chron.left_mem)

theorem Hand.right (h : Hand P g x y) : y ∈ annulus :=
  sp_tx P y ▸ (show sp (tx P y) ∈ annulus from h.chron.right_mem)

theorem Pilot.hand (h : Pilot P g x) : Hand P g x x := h

theorem Pilot.mem (h : Pilot P g x) : x ∈ annulus := h.hand.left

theorem Vertical.chron [Lor.PathTheory] (h : Vertical g x) {s t : ℝ} (hlt : s < t) :
    (Lor.ofSlice g).Chron {p | sp p ∈ annulus} (tx s x) (tx t x) := by
  apply Lor.Chron.of_deriv (q := fun t => tx t x) hlt
  · exact fun _ _ => (txCLE 3).contDiff.contDiffAt.comp _
      (contDiffAt_id.prodMk contDiffAt_const)
  · intro u _
    change sp (tx u x) ∈ annulus
    rw [sp_tx]
    exact h.mem
  · intro u _
    have hd : HasDerivAt (fun t => tx t x) (tx 1 0) u :=
      (txCLE 3).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))
    rw [hd.deriv]
    exact h.time u

theorem Vertical.pilot [Lor.PathTheory] (h : Vertical g x) (hP : 0 < P) : Pilot P g x :=
  h.chron hP

theorem buoy_zero (e : Phase) : buoy e 0 = e.1 := by rw [buoy, zero_smul, add_zero]

theorem tendsto_buoy {ι : Type*} {l : Filter ι} {e : ι → Phase} {e₀ : Phase}
    {ε : ι → ℝ} {ε₀ : ℝ} (he : Tendsto e l (𝓝 e₀)) (hε : Tendsto ε l (𝓝 ε₀)) :
    Tendsto (fun i => buoy (e i) (ε i)) l (𝓝 (buoy e₀ ε₀)) :=
  he.fst_nhds.add (hε.smul he.snd_nhds)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
