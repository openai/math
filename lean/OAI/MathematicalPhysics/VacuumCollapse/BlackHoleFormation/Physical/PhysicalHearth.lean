module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelLower

/-!
# Early manifold assembly

Geometry of placing the old slabs, central chambers and pulse into a
single finite-order auxiliary spacetime. Everything in this file is for
fixed physical inputs; in a parameter family it is important that the
panel→fold transition can be chosen depending only on the *old*
input (not the pulse).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
noncomputable section

open SmoothBranching
open Set Filter SmoothBranching.Glue SmoothBranching.World SmoothBranching.ADS SmoothBranching.World.Panel Pulse.Old
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Old input, at three length scales.

* The chamber is already in actual physical units.
* Old slab lengths are multiplied by `M` when placing them.
* Kerr/Pulse coordinates use a unit length `R = M / ε` times actual unit.
-/
structure Hearth where
  r : NP.Rig
  c : Star.Core
  b : Slab
  f : Fields
  M : ℝ
  ε : ℝ

namespace Hearth
variable (a : Hearth)

def R := a.M / a.ε

/-- Chamber trimmed exactly through its horizon (both fields are
still available on a margin). -/
def trim : Trim := ⟨a.c.h.toRadGraph⟩

def room : Set (V 4) := Panel.core a.trim.ann

/-- The two slabs' surface labels. -/
def launch := {x | a.r.σ x ∈ a.b.past.K}
def fold := {x | tx 0 x ∈ a.b.late.K}

def fire : Lor (flat 4) := fabric a.c.gi a.c.repaired

def pastRaw : Lor (flat 4) := Lor.ofSlice a.f.g

def oldΩ (z : V 4) := a.f.Ω z / a.M

def pastG : Lor (flat 4) :=
  Lor.ofSlice (fun z => (a.oldΩ z)⁻¹ ^ 2 • a.f.g z)

def futureG : Lor (flat 4) := Lor.ofSlice (fun z => a.M ^ 2 • a.f.G z)

/-- Past physics needed from the quiet-side construction, in its own
units. Vacuum on an open physical-side margin; no hypothesis in the
other half of the double cone near zero. -/
structure PastOK (r : NP.Rig) (K : Set (V 4)) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) : Prop where
  rig : r.Good
  margin : ∀ z ∈ K, ∀ᶠ y in 𝓝 z,
    ContDiffAt ℝ ∞ g y ∧ Sliced (g y) ∧ ContDiffAt ℝ ∞ Ω y ∧
    (y ∈ NP.scri → Ω y = 0 ∧ (y ≠ 0 → fderiv ℝ Ω y ≠ 0)) ∧
    (y ∈ NP.inside → 0 < Ω y ∧ Coord.ricci (fun p => (Ω p)⁻¹ ^ 2 • g p) y = 0)
  temporal : ∀ z ∈ K, r.F z = 0 →
    (Cone.ofSlice (g z)).temporal (fun i => -pd i r.F z)
  flat : g 0 = eta 4
  critical : fderiv ℝ Ω 0 = 0
  hessian : ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4, pd i (pd j Ω) 0 = c * eta 4 i j

/-- Chamber data required at low regularity. -/
structure Fuel (c : Star.Core) : Prop where
  payload : Payload 0 40 c.gi c.repaired ⟨c.h.toRadGraph⟩ c.d c.fold
  labels : Panel.labels (Trim.ann ⟨c.h.toRadGraph⟩) = {x | c.sec x ≤ rad x}

structure Valid : Prop where
  mass : 0 < a.M
  eps : 0 < a.ε
  shape : Slab.Shape 42 a.b a.r a.c.sec
  matchAP : Match 42 a.ε a.b a.f
  joins : Joins a.b a.f a.r a.c a.M
  past : PastOK a.r a.b.past.K a.f.g a.f.Ω
  fuel : Fuel a.c

end Hearth

/-- The three embeddings placing old pieces in a tab. -/
structure Seat (X : Tab) where
  past : OpenPartialHomeomorph (V 4) X.N
  panel : OpenPartialHomeomorph (V 4) X.N
  future : OpenPartialHomeomorph (V 4) X.N

namespace Seat
variable {X : Tab} (s : Seat X) (a : Hearth)

def dawn := s.past '' a.b.past.K

def chamber := s.panel '' a.room

def upstairs := s.future '' a.b.late.K

def K := (s.dawn a ∪ s.chamber a) ∪ s.upstairs a

/-- Fold seam as seen from below. -/
def mark (x : V 3) : X.N :=
  if radClock x ≤ 1 / 4 then s.panel (Panel.mark x)
  else s.past (a.r.σ x)

structure OK : Prop where
  source_past : a.b.past.K ⊆ s.past.source
  source_panel : a.room ⊆ s.panel.source
  source_future : a.b.late.K ⊆ s.future.source
  closed_chamber : IsClosed (s.chamber a)
  chart_past : IsChart X.N 41 s.past.symm
  chart_panel : IsChart X.N 41 s.panel.symm
  chart_future : IsChart X.N 41 s.future.symm
  side_past : ∀ z ∈ s.past.source,
    (z ∈ NP.inside → 0 < X.Ω (s.past z)) ∧ (z ∈ NP.scri → X.Ω (s.past z) = 0)
  local_side : ∀ z ∈ a.b.past.K, z ≠ 0 → ∀ᶠ y in 𝓝 z,
    (0 ≤ X.Ω (s.past y) ↔ y ∈ NP.cone)
  cone_past : ∀ z ∈ a.b.past.K, ∃ r : ℝ, 0 < r ∧
    (X.h.inChart s.past.symm).cone z = (a.pastRaw.cone z).scale r
  iso_past : a.pastG.IsoEmb X.g 40 (s.past.source ∩ NP.inside) univ s.past
  positive_panel : ∀ z ∈ s.panel.source, 0 < X.Ω (s.panel z)
  positive_future : ∀ z ∈ s.future.source, 0 < X.Ω (s.future z)
  iso_panel : a.fire.IsoEmb X.g 40 s.panel.source univ s.panel
  iso_future : a.futureG.IsoEmb X.g 40 s.future.source univ s.future

  seam_launch : ∀ x ∈ baseDisk, s.past ∘ a.r.σ =ᶠ[𝓝 x] s.panel ∘ tx 0
  inter_launch : s.dawn a ∩ s.chamber a = (s.past ∘ a.r.σ) '' baseDisk
  seam_fold : ∀ x ∈ a.fold, s.mark a =ᶠ[𝓝 x] s.future ∘ tx 0
  inter_fold : (s.dawn a ∪ s.chamber a) ∩ s.upstairs a = s.mark a '' a.fold

/-- Fixed transition germ to upstairs at the rounded seam. -/
def Joint (j : V 4 → V 4) : Prop :=
  ∀ x ∈ a.fold, x ∈ baseDisk →
    s.future.symm ∘ s.panel =ᶠ[𝓝 (Panel.mark x)] j

end Seat

/-- A receiving piece in the same (AP) coords around the old cut.
Formula for the defining function fixes the desired conformal gauge
on both sides of the cut. Metric matching required only physically.
`K` is the entire core to carry along (may extend far beyond this chart).

The ambient receiving tab only has to satisfy its regularity/vacuum
conditions on an open margin; `K` is closed there.
-/
structure Hearth.Receiver (a : Hearth) (Y : Tab)
    (K : Set Y.N) (pp : OpenPartialHomeomorph (V 4) Y.N) : Prop where
  margin : ∃ U, Y.Ok 0 40 U ∧ Y.h.Regular 1 U ∧ K ⊆ U ∧ closure K ∩ U ⊆ K
  source : a.b.cut ⊆ pp.source
  maps : MapsTo pp a.b.cut K
  chart : IsChart Y.N 41 pp.symm
  omega : ∀ p ∈ a.b.cut, ∀ᶠ q in 𝓝 p, Y.Ω (pp q) = W q / a.R
  after_cut : ∀ p ∈ a.b.cut, ∀ᶠ q in 𝓝 p, pp q ∈ K → a.b.v ≤ q 0
  metric : ∀ p ∈ a.b.cut, ∀ᶠ q in 𝓝 p,
    0 ≤ W q → (Y.h.inChart pp.symm).mat q = a.f.a q
  inward : ∀ p ∈ a.b.cut, (Y.h.inChart pp.symm).causal p (inward p)

/-- The final placement also realizes both transitions at the AP seam. -/
structure Seat.Meets {X : Tab} (s : Seat X) (a : Hearth)
    (K : Set X.N) (pp : OpenPartialHomeomorph (V 4) X.N) : Prop where
  inter : s.K a ∩ K = pp '' a.b.cut
  lo : ∀ p ∈ a.b.lo, s.past ∘ a.b.past.χ =ᶠ[𝓝 p] pp
  hi : ∀ p ∈ a.b.hi, s.future ∘ a.b.late.χ =ᶠ[𝓝 p] pp

namespace Hearth

def Works (a : Hearth) (j : V 4 → V 4) : Prop :=
  ∀ {Y K pp}, a.Receiver Y K pp →
    ∃ (X : Tab) (e : OpenPartialHomeomorph Y.N X.N) (s : Seat X),
      X.Ok 0 40 univ ∧ X.h.Regular 1 univ ∧ Y.Patch X 40 K e ∧
      s.OK a ∧ s.Meets a (e '' K) (pp.trans e) ∧ s.Joint a j

open Classical in
/-- Deterministic choice shared across different receivers. -/
def joint (a : Hearth) : V 4 → V 4 :=
  if h : ∃ j, a.Works j then h.choose else id

class API : Prop where
  works {a : Hearth} (ha : a.Valid) : a.Works a.joint

export API (works)
end Hearth

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
