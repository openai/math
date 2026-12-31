module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVTaylorDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Obstruction API

For B:

Given a spectral station in the expanding chamber in vacuum, in gauge,
with a spectral frame with return identity above a negative cut:
geometric classification of periodic modes and of extension through
second order (period any multiple).

For distinguishing branches:

The two spectral stations have a common period, cut, and spectral dimension
(no requirement on eigenvalue multiplicities, Jordan blocks, etc.). They
need not be close to each other. Vacuum in the expanding chamber,
constraint zero. Suppose that, over n periods, twisted vacuum packets
of the first can be transferred to the second and this transfer reflects
pure-gauge variations. Then we have a linear intertwiner between the two
powered spectral actions.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section

local notation "G" => Ten ℝ
local notation "X" => V 4

variable {d : ℕ}

/-- Vacuum variations, linear in `x`, undergoing the shift S in time L. -/
structure Packet (outside : Set (V 3)) (L : ℝ) (u : Ground G)
    (S : V d → V d) (r : ℕ) (H : V d →ₗ[ℝ] Ground G) : Prop where
  supported (x) : Supported outside r (H x)
  shifts (x) : advance L (H x) = H (S x)
  vacuum (x) : dWeft .e u (H x) = 0

/-- Hypothesis for a packet on u. -/
def Transfers (outside : Set (V 3)) (L : ℝ) (u v : Ground G)
    (S : V d → V d) (H : V d →ₗ[ℝ] Ground G) : Prop :=
  ∃ K, Packet outside L v S 256 K ∧
    ∃ pushBack : Ground X →ₗ[ℝ] Ground X,
      (∀ w, advance L (pushBack w) = pushBack (advance L w)) ∧
      ∀ x w, Supported outside 128 w → K x = pureGauge v w →
        Supported outside 64 (pushBack w) ∧ H x = pureGauge u (pushBack w)

end

open Stabilization.East

/-- A spectral hypothesis at the cut, in backward-orbit formulation.

* At the high levels (32 to r+1): precompactness of endpoints of bounded
  past histories with defect tending to zero (at some rate slightly below
  the cut).
* Gap (at 32): whole-line homogeneous history bounded with weight at cut
  must be zero.
* For measuring below 32: bounded projection to past, exponential estimate
  on complement, stated on regular data.

In particular, for B it suffices to have a finite block with return
identity, plus exponentially stable complement with strictly better
rate than the cut. -/
structure Cut {I : Type} [Fintype I] (x : Return I) (r : ℝ) : Prop where
  compact {t} : 32 ≤ t → t ≤ r + 1 →
    ∃ μ < x.rate, Green.CompactPast (x.X t) (x.X t) x.A μ
  gap : x.gap
  low {t} : 1 ≤ t → t ≤ 32 → ∃ C, x.Low t C

abbrev auxiliary (γ : ℕ) (P α : ℝ) (s : Setup) (u : Ground (Ten ℝ)) (a : Aux) :=
  { aux γ P s u a with β := α }

/-- Geometry and reduction equipment, using torus extensions. -/
structure Geometry (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : Ground (Ten ℝ)) :
    Prop where
  low : 600000 ≤ k
  one : 1 ≤ P
  no_alloc : s.na = 0
  setup : s.RightE k P
  rim : OutflowE (met u) {0.130}
  profile : Profile k u
  periodic : Function.Periodic u P
  ready : Ready γ univ u

/-- Station conditions. Geometry and reduction equipment, using torus
extensions. Spectral cuts with rates per unit time (we include the
corresponding statements for all powers). Coordinates `R` on the past
spectral subspace; auxiliary systems have past subspace zero.

These suffice for the deformation conclusions; e.g. there are no
microlocal, horizon, parameter-dependence or even second-chamber
hypotheses. -/
structure Spectral (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : Ground (Ten ℝ))
    (α β : ℝ) {d : ℕ} (R : Reader d) : Prop extends Geometry γ P k s u where
  rate : α ≤ β
  neg : α < 0
  powers (L : ℝ) (h : ∃ m : ℕ, 0 < m ∧ L = m * P) :
    Cut (ret γ L β s u) (k - 20) ∧
      ∀ a, let y := auxiliary γ L α s u a; Cut y (k - 20) ∧ y.past = ⊥
  reads : (ret γ P β s u).Reads R

/-- General form of the periodic deformations conclusion in B.
Q is given by projected quadratic kick (with the Taylor factor 1/2). -/
def SpectralB : Prop :=
  ∀ {γ P k s u α β d} {R : Reader d}, Spectral γ P k s u α β R →
    (∀ z, sp z ∈ core → weft .e u z = 0) →
    (s.expand 0).C u = 0 →
    β < 0 → (ret γ P β s u).action R = 1 →
    ∀ {top : ℝ}, 15 ≤ top → top + 600 ≤ k →
      ∃ Q : V d →L[ℝ] V d →L[ℝ] V d,
        (let x := ret γ P β s u
         ∀ v w, Q v w = x.get R (x.kick
           ((-(1/2) : ℝ) • (s.expand 0).d2F u (x.mode R v) (x.mode R w)))) ∧
        Property P (shop.inner 0) (s.expand 0) u ((ret γ P β s u).emb R) Q top

class API : Prop where
  spectral {θ γ P k s u β d} {R : Reader d} (h : Frame θ γ P k s u β R) :
    Spectral γ P k s u (-4) β R
  property : SpectralB

  intertwine {θ γ P k s u β d} {R : Reader d} {θ' γ' k' s' u'} {R' : Reader d}
      (h : Frame θ γ P k s u β R)
      (hv : ∀ z, sp z ∈ core → weft .e u z = 0)
      (hc : (s.expand 0).C u = 0)
      (h' : Frame θ' γ' P k' s' u' β R')
      (hv' : ∀ z, sp z ∈ core → weft .e u' z = 0)
      (hc' : (s'.expand 0).C u' = 0)
      {n : ℕ} (hn : 0 < n)
      (ht : ∀ H, Packet (shop.inner 0) (n * P) u ((ret γ P β s u).action R ^ n) 256 H →
        Transfers (shop.inner 0) (n * P) u u' ((ret γ P β s u).action R ^ n) H) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ x,
      L (((ret γ P β s u).action R ^ n) x) = ((ret γ' P β s' u').action R' ^ n) (L x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
