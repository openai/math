module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI

/-!
# Listening up to the deadline

Receiver worldlines used for first-light statistics (*The measurements*
in the manuscript). The clock can be proper time, Bondi time, etc.
We ask for the **first arrival on the pre side**, using causal paths in
the region with conformal boundary.

For the assertion for interior observers we allow any freely falling
receiver (even in other affine units than proper time), specified by
a future timelike geodesic segment in the physical metric, up to and
including a crossing of the horizon. We test for the first arrival
on this segment before the crossing. This is a tail question:
for sufficiently late emissions the first arrivals are on the
interior of the segment just before the crossing; moreover an
arrival even earlier in the observer's history could be continued
along the receiver to the *left* endpoint, contradicting first
arrival on the segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set

variable {N : Mfd 4}

namespace Obs

/-- Data describing a receiver. `pt` is the worldline, `vel` its
velocity per unit *clock*, `clock` an increasing function of the
line parameter. `window` is the interval for first-arrival testing.
`stop` is its (excluded) right endpoint: the deadline, or horizon crossing.
No assumptions encoded here; in theorems we use concrete listeners. -/
structure Listener (N : Mfd 4) where
  pt : ℝ → N
  vel : ℝ → V 4
  clock : ℝ → ℝ
  window : Set ℝ
  stop : ℝ

namespace Listener

variable (L : Listener N) (h : Lor N) (B : Set N) (x : N)

def heard : Set ℝ := {u ∈ L.window | h.Causal B x (L.pt u)}

def first : ℝ := sInf (L.heard h B x)

/-- First-arrival event (including receiver velocity there). -/
def event : Tangent N := ⟨L.pt (L.first h B x), L.vel (L.first h B x)⟩

/-- Remaining time on reception. -/
def gap : ℝ := L.clock L.stop - L.clock (L.first h B x)

end Listener

/-- Freely falling timelike observer until affine time zero (allowed any
clock origin at the start, set to zero at the end). -/
structure Observer (g : Lor N) (M : Set N) (γ : ℝ → Tangent N) (a : ℝ) : Prop where
  neg : a < 0
  geo : g.GeoOn γ (Icc a 0)
  mem : ∀ t ∈ Ico a 0, (γ t).base ∈ M
  time : ∀ t ∈ Icc a 0, g.Time (γ t)

/-- Such an observer as a listener. In particular if γ is
proper-time parametrized, we measure in proper time. -/
def ride (γ : ℝ → Tangent N) (a : ℝ) : Listener N where
  pt t := (γ t).base
  vel t := (γ t).vec
  clock := id
  window := Ico a 0
  stop := 0

/-- Freely falling receivers crossing the horizon at angular label θ.
The label is assigned by matching horizon-generator endpoint with
angular listener deadline. -/
def watch (g : Lor N) (M : Set N) (c : Cylinder N) (sky : sph 2 → Listener N)
    (θ : sph 2) : Set (Listener N) :=
  {L | ∃ γ a, Observer g M γ a ∧
    (∃ t φ, t < 1 ∧ (γ 0).base = c.e (t, φ) ∧ c.e (1, φ) = (sky θ).pt (sky θ).stop) ∧
    L = ride γ a}

end Obs

namespace Sky

variable (F : Sky N) (h : Lor N) (B : Set N) (x : N) (θ : sph 2)

/-- Angular receiver at null infinity. -/
def listen : Obs.Listener N where
  pt u := F.e (u, θ)
  vel u := (F.lapse (u, θ))⁻¹ • F.generator (u, θ)
  clock u := F.bondi (u, θ)
  window := Iio (F.cut B θ)
  stop := F.cut B θ

lemma listen_heard : (F.listen B θ).heard h B x = F.receptions h B x θ := rfl
lemma listen_first : (F.listen B θ).first h B x = F.first h B x θ := rfl
lemma listen_gap : (F.listen B θ).gap h B x = F.gap h B x θ := rfl

end Sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
