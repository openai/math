module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionAsCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Para-wave seam operator for [V, G1]

Here we work directly with the endpoint equation, and allow a correcting
term determined by the initial trace, rather than considering the time
L² graph operator.

`Seam` develops the API and proves transfer results: high
invertibility, rough right inverse, density of packets in the kernel.
Its inputs here (`Decay`, `NoDefect`, `FluxReg`) use **free**
para-wave evolution only. See also `Echo`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Wave Torus Filter Set
open scoped Topology Matrix.Norms.Elementwise ContDiff

variable {ι : Type} [Fintype ι]

/-- Fixed choice of period `L`, spatial domain `d`, para-wave prescription `(c, b)`. -/
structure Drum where
  L : ℝ
  d : Set (X 3)
  c : ConeCover 3
  b : ℕ

namespace Drum

variable (D : Drum)

def mode : Mode := .para D.c D.b

/-- Compatibility with wave coefficients `a` (periodic, hyperbolic, outflow). -/
structure Valid (a : LinearEq ι) : Prop where
  pos : 0 < D.L
  cover : D.c.Valid D.d
  sampling : D.mode.Local D.d
  smooth : COn 100 a univ
  good (x : X 4) : (a.wp x).Good
  per (t : ℝ) : Per (slice a t)
  period : Function.Periodic a (X.cons D.L 0)
  outflow : Outflow a.wp (Icc 0 D.L) (fun _ => D.d)

/-- Decay of level-`s` ray transport on rays staying in the domain. -/
def Decay [DecidableEq ι] (a : LinearEq ι) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e z,
    RayStays a.wp (closure (cell D.d)) 0 (n * D.L) e z →
      ‖weightedTransport a e s 0 (n * D.L) z‖ ≤ ε

/-- Smoothly time-periodic velocity forcing operator: bounded from energy level up
to arbitrarily high levels. Respects conjugation on Fourier data. -/
structure Correction (N : State ι → ℝ → State ι) : Prop where
  accel (x t) : (N x t).1 = 0
  bar (x : State ι) : (Y ι).Has 1 x → ∀ t, N ((Y ι).bar x) t = (Y ι).bar (N x t)
  period (x) : Function.Periodic (N x) D.L
  smooth (r s : ℝ) : 1 ≤ r →
    ∃ B : ℝ → (Y ι).Space r →L[ℂ] (Y ι).Space s, ContDiff ℝ ∞ B ∧
      ∀ t x, (B t x).val = N x.val t

def proj : State ι → State ι := Boundary.out.proj D.c D.d

/-- Outflow projection on Sobolev slice data. Identifies data which agree
in the domain; the range of `P` models data on that domain. -/
def P (ι : Type) [Fintype ι] (s : ℝ) : (Y ι).Space s →L[ℂ] (Y ι).Space s :=
  (Y ι).asCLM s (Y ι) s D.proj

/-- Free return map (unprojected): propagate the homogeneous para-wave one period. -/
def U (a : LinearEq ι) (s : ℝ) : (Y ι).Space s →L[ℂ] (Y ι).Space s :=
  (Y ι).asCLM s (Y ι) s (a.U D.mode D.L 0)

/-- Seam mismatch: identity minus the compression by `P` of the corrected return map,
i.e. propagation with forcing `-N` of initial data. -/
def A (a : LinearEq ι) (N : State ι → ℝ → State ι)
    (s : ℝ) : (Y ι).Space s →L[ℂ] (Y ι).Space s :=
  (Y ι).asCLM s (Y ι) s fun x =>
    x - D.proj (a.run D.mode 0 (D.proj x) (-N (D.proj x)) D.L)

/-- Defect estimate at terminal slice. -/
def NoDefect (b : ℋ (LinearEq ι)) (s : ℝ) : Prop :=
  ∀ w : ℋ ((Y ι).Space s →L[ℂ] ℂ), Ev (‖w‖ = 1) →
    Ev (w.comp (D.P ι s) = w) → (∀ x, Cv (w x) 0) →
    Cv (w - w.comp (D.U b s)) 0 → False

/-- Adjoint regularity for a solution with zero asymptotic flux. -/
def FluxReg (a : LinearEq ι) {r s : ℝ} (hrs : r ≤ s)
    {α : Type*} (J : α → ℕ → (Y ι).Space s) : Prop :=
  ∀ w : (Y ι).Space s →L[ℂ] ℂ, w.comp (D.P ι s) = w →
    (∃ v : (Y ι).Space r →L[ℂ] ℂ, w - w.comp (D.U a s) = v.comp ((Y ι).incl hrs)) →
    (∀ p, Tendsto (fun n => w (J p n)) atTop (𝓝 0)) →
    ∃ v : (Y ι).Space r →L[ℂ] ℂ, w = v.comp ((Y ι).incl hrs)

end Drum

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
