module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Deform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Hit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Repeat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Persistence of darkness (Hj1)

En route to passing both PBH tests, the key object is a persistent dark
field. Here we give the specification to be used for the beat calculations
and rigidity argument.

For the receive test, we also need remote (past) endpoint control:
in absence of a packet there (`Seal`) and with vertical nonstationarity
(`Sweeps`), mixed data test negligibly against the beat phase. See
`Beat.Fades`.

And we collect contracts for some related parts of the proof (Hj5).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Stab.Port.Beat

variable {e : Cal.Env} {n : ℕ}

namespace Scope

variable (b : Scope e n)

abbrev slots : ℝ → Frame.Slot e.θ.a :=
  fun t => (b.τ.slots t).frame

def label (z : Sky) : Phase :=
  Frame.label b.g b.τ.rates b.slots z.t z.phase

def landmark (t : ℝ) (l : Phase) : V 4 :=
  tx t (Frame.ofLabel b.g b.τ.rates b.slots t l).1

/-- Cut at elapsed time r (<0); require vertical tests from there all
the way to −∞, including a vertical test in the limiting frame. -/
structure Sweeps (ψ : V 4 → ℝ) (z : Sky) (r : ℝ) : Prop where
  sm : Sm ψ z.1
  finite (s : ℝ) : s ≤ r →
    VerticalTest (fun t => ψ (flow b.g (-s) t).1) (flow b.g s z)
  limit : ∃ v : V 3, fderiv ℝ (ψ ∘ b.landmark z.t) (b.label z) (0,v) ≠ 0

/-- Low jets of the metric variations are negligible at the remote samples,
at any elapsed time ≤r and uniformly (at nearby rays). -/
def Seal (g : Hy (Grid Met)) (z : Sky) (r : ℝ) : Prop :=
  ∀ y : Hy Sky, Near (𝓝 z) y → ∀ s : Hy ℝ, Ev (s ≤ r) →
    Grid.Quiet 2 g (flow b.g s y).1

variable [Tracks]

def shade (side : Side) (v : V n) : Shade :=
  match side with
  | .receive => ⟨b.g, b.hRecv v, b.yRecv v⟩
  | .send => ⟨b.g, b.hSend v, b.ySend v⟩

end Scope

structure Continued (b : Scope e n) (side : Side) (a : Shade)
    (g : Hy (Grid Met)) (γ : Hy (Grid Shade)) : Prop where
  base : Ev (Grid.base γ = a)
  metric : Ev (metrics γ = g)
  fine {z} : z ∈ b.region side → Fine γ z
  black {z} : z ∈ b.region side → z ∈ b.eligible → Black γ z
  exterior : side = .send → ∀ z ∈ b.send, z.1 ∉ b.closedInside →
    Nearby z (fun t => ∀ i j, (γ i j).y =ᵈ[t] 0)
  fades : side = .receive → ∀ z ∈ b.recv, ∀ r, r < 0 →
    b.Seal g z r → ∀ ψ, b.Sweeps ψ z r → Fades b.g γ z r ψ

variable [Tracks] [Stage]

/-- A persistent dark field. -/
structure Day (b : Scope e n) (side : Side) (a : Shade) : Prop where
  ok : b.OK
  g : a.g = b.g
  vacuum {x} : x ∈ b.area side → a.Vacuum x
  good {z} : z ∈ b.region side → a.Good z
  clear {z} : z ∈ b.region side → a.Clear z
  dark {z} : z ∈ b.region side → z ∈ b.eligible → a.Dark z
  exterior : side = .send → ∀ z ∈ b.send, z.1 ∉ b.closedInside → a.y =ᵈ[z] 0
  exterior_w : side = .send → ∀ x ∈ b.heart, ∀ᶠ t in 𝓝 x,
    t ∉ b.closedInside → a.w =ᵈ[t] 0
  continueGrid {m : ℕ} {σ : Hy (Grid (Show e.θ))} :
    0 < m → Rendered e false (b.s.rep m) → Deform e (b.s.rep m) σ →
    ∃ γ : Hy (Grid Shade), Continued b side a (siteGrid σ) γ

/-! ## Contracts -/

/-- Forward vacuum identity. -/
class WardReceiveAPI : Prop where
  vacuum {e : Cal.Env} {n : ℕ} {b : Scope e n} : b.OK →
    ∀ v x, x ∈ b.inside → (b.shade .receive v).Vacuum x
  constraint {e : Cal.Env} {n : ℕ} {b : Scope e n} : b.OK →
    ∀ v t, EqOn (b.τ.scene.dC b.τ.u (b.mode v).u t) 0 Ha.ki

/-- Adjoint vacuum identity. Requires the receive test to pass already. -/
class WardSendAPI : Prop where
  vacuum {e : Cal.Env} {n : ℕ} {b : Scope e n} : b.OK → b.Listen →
    ∀ v x, x ∈ b.heart → (b.shade .send v).Vacuum x

/-- Persistence. -/
class DayAPI : Prop where
  shade {e : Cal.Env} {n : ℕ} {b : Scope e n} {side} : b.Best side →
    ∀ v, b.Dark side v → Day b side (b.shade side v)
  nudge {e : Cal.Env} {n : ℕ} {b : Scope e n} {σ : Hy (Show e.θ)} :
    b.Best .receive → Nudge e b.s σ →
    Ev (∃ c : Scope e n, c.s = σ ∧ c.Best .receive)

/-- Obtain the first PBH test. -/
class EarnAPI : Prop where
  earn {e : Cal.Env} {n : ℕ} {b : Scope e n} : b.Best .receive →
    ∃ c : Scope e n, c.OK ∧ c.Listen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
