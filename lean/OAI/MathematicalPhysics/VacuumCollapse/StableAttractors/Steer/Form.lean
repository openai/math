module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Formal jet problem

All fields here are in laboratory coordinates. We read spatial
jets after pullback by the **fixed** alignment. Slots couple to
ordinary laboratory jets in Eulerian variables.

Steering, V H4. We ask to prescribe the reduced force to all orders
and frame residual simultaneously, for `1 ≤ ‖z‖`. To facilitate
the Jordan construction we also prescribe a non-characteristic
subset of the gauge jets.

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

open Aug ER

variable {c : Source.Config} (p : Play c)

/-- Smooth representative of background laboratory metric up to moderate order. -/
structure Model (g : TenF) : Prop where
  periodic : Cyl.Periodic g p.L
  smooth : ∀ t, CAt ⊤ g (p.ray t)
  jets : ∀ (w : List (Fin 4)), w.length ≤ c.W / 10 →
    ∀ t, pds w g (p.ray t) = pds w p.g (p.ray t)

/-- Free linear wave with these smooth coefficients. -/
def wave (g : TenF) (h : Tensor ℂ) (x : X 4) :=
  pds [0, 0] h x - (p.par.base.eWave g x).acc h x

abbrev GaugeField := X 4 → Fin 4 → ℂ

/-- Linearized gauge constraint. -/
def lorenz (g : TenF) (h : Tensor ℂ) : GaugeField := fun x i =>
  ⟨p.par.base.linC g (fun y a => (h y a).re) x i,
   p.par.base.linC g (fun y a => (h y a).im) x i⟩

/-- Slot velocity response in Eulerian variables (complexified). -/
def velocity (x : Run c ℂ) (t : ℝ) : Desk c ℂ :=
  (Desk.ofReal (p.linVelocity 0 x.re t)) + Complex.I • Desk.ofReal (p.linVelocity 0 x.im t)

/-- Fields and slots smooth and satisfying a twist everywhere. -/
structure Twisted (L : ℝ) (z : ℂ) (x : Run c ℂ) : Prop where
  metric : SmoothTw (X.cons L 0) z x.g
  slots : SmoothTw L z x.slots

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial jet after fixed alignment. -/
def read (k : Key) (f : X 4 → E) : ℝ → E :=
  jet Cyl.focus k (f ∘ p.phi)

/-- Steering modulo flat errors in the wave. -/
def Steerable : Prop :=
  ∀ {g : TenF}, Model p g → ∀ {z : ℂ}, 1 ≤ ‖z‖ →
  ∀ {f : Run c ℂ}, Twisted p.L z f →
  ∃ x : Run c ℂ, Twisted p.L z x ∧
    (∀ w t, pds w (wave p g x.g) (p.ray t) = pds w f.g (p.ray t)) ∧
    (∀ t, HasDerivAt x.slots (velocity p x t + f.slots t) t)

/-- Stronger steering for the Jordan construction. The targets for jets
are arbitrary smooth twisted coefficient functions, and we also prescribe
the Lorenz jets with at most one derivative in the first angular variable. -/
def Strong : Prop :=
  ∀ {g : TenF}, Model p g → ∀ {z : ℂ}, 1 ≤ ‖z‖ →
  ∀ {f : Key → ℝ → Ten ℂ} {b : ℝ → Desk c ℂ} {h : Key → ℝ → Fin 4 → ℂ},
    (∀ k, SmoothTw p.L z (f k)) → SmoothTw p.L z b → (∀ k, SmoothTw p.L z (h k)) →
    ∃ x : Run c ℂ, Twisted p.L z x ∧
      (∀ k, read p k (wave p g x.g) = f k) ∧
      (∀ t, HasDerivAt x.slots (velocity p x t + b t) t) ∧
      (∀ (k : Key), k.a ≤ 1 → read p k (lorenz p g x.g) = h k)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
