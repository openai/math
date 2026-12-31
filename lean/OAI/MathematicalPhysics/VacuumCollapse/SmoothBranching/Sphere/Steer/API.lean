module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage.Matched
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Steering theorem

SB Xb3, Ab. Construct station families up to the cap just past radius 0.2.
This combines

* rank for the two horizon responses;
* solving linearized Euler equations;
* nonlinear retraction preserving the prescribed amplitude jets;
* horizon persistence and exact pole tuning on I.

All statements are germs along the indicated parameter set; in particular
the allowable amplitudes can depend on the setting. See `Steer.Base` for
parameters, specification, and sense of accuracy on the E end.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Secondary
variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Geometry Render Damping

variable {δ ε : ℝ} {n : ℕ}

/-- Base horizon for chamber I. -/
def roundI : Sheet := Sheet.sphere 0.1 1

structure Excellent (W : Stage.Show δ ε n) : Prop where
  matched (a) : (W.stage a 0).Matched
  gentle (a) : Gentle n (W.stage a 0).g
  reg (a) : GasReg (cut 0.206) 1 (W.stage a 0).seed
  css (a) : roundI.CSS (gi (W.stage a 0).g)
  wind (a) : roundI.wind (gi (W.stage a 0).g) = 0
  strict (a j) : roundI.Strict (gi (W.stage a 0).g) (-1) j
  exact (a) : ∀ᶠ z in 𝓝 (a, (0 : ℝ)), ExactSeed (cut 0.206) (W.stage z.1 z.2).seed

structure GFamily (Ω : Type) where
  station : GPar Ω → Seed
  sheet : GPar Ω → Sheet
  drift : ℝ → ℝ
  reading : GReadout Ω

/-- I nonaffinity mark at the north pole. -/
def mark (W : Stage.Show δ ε n) (F : GFamily Ω) (p : GPar Ω) :=
  (W.stage p.1 0).shot.κ + p.2.2 ^ 2 * F.drift p.1

/-- I angular mark at the north pole. -/
def rates (p : GPar Ω) : V 2 :=
  fun i => p.2.2 ^ 2 * (if i = 0 then 1 + splitD p.2.1 else 1 - splitD p.2.1)

/-- Properties on an open parameter neighborhood. -/
structure At (k : ℕ) (W : Stage.Show δ ε n) (F : GFamily Ω) (p : GPar Ω) : Prop where
  station : SeedAt 1 k F.station p
  sheet : ∀ s x, rad x = 1 →
    ContDiffAt ℝ k (fun z => (F.sheet z.1).state z.2) (p, s, x)
  exact : ExactSeed (cut 0.206) (F.station p)
  css : (F.sheet p).CSS (gi (F.station p).1)
  base : p.2.2 = 0 → F.station p = (W.stage p.1 0).seed
  round : p.2.2 = 0 → F.sheet p = roundI
  sphere : blend p.2.1 = 0 → F.station p = (W.stage p.1 (-(p.2.2 ^ 4))).seed
  star : blend p.2.1 = 1 → p.2.2 ≠ 0 →
    (F.sheet p).Star (gi (F.station p).1) (mark W F p) (rates p)
      (mark W F p + p.2.2 ^ 2 * shiftE p.2.1) (p.2.2 ^ 2)

structure Steered (k : ℕ) (W : Stage.Show δ ε n) (D : GDesign Ω) (η : ℝ → ℝ)
    (F : GFamily Ω) : Prop where
  drift : ContDiff ℝ k F.drift
  reading : ReadingOK k (fun a => meterE (W.stage a 0))
    (fun p => ge (F.station p).1) D η F.reading
  eventually : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 (a, w, 0), At k W F p

abbrev Family := GFamily (V 4)

class API : Prop where
  steer (k : ℕ) : ∀ᶠ n in atTop, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ {δ : ℝ}
      (W : Stage.Show δ ε n), Excellent W →
      ∀ {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] [FiniteDimensional ℝ Ω],
      ∀ {D : GDesign Ω}, Spec (n-2) D →
      ∀ {η : ℝ → ℝ}, Continuous η → (∀ a, 0 < η a) →
      ∃ F, Steered k W D η F

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
