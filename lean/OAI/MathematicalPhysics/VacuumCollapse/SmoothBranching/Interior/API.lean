module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Exact interior launch in the shrinking chamber (Vu)

Here we specify the conclusion used after constructing and stabilizing the
prototype. It concerns *actual*, not germ, evolutions.

* Launches are possible at every late cycle seam.
* Smooth metric data may be arbitrary within a very small tolerance of a
  sufficiently high **finite** order. No compatibility conditions in this API.
* We produce smooth fields, solving the local reduced Einstein equation subject
  to a feedback condition. Namely, the possible extra source vanishes provided
  the constraint has vanished through a strictly earlier time. The local settings
  themselves may have changed (they can incorporate some actuator outputs).
* To get physical vacuum one has still to start on the constraints and propagate;
  that is not the responsibility of this API.
* Comparison bounds are in normalized variables. The drift may accumulate.
  Control of low comparison orders is uniform in the perturbation and launch.
  There is also polynomial control of each high derivative for each launch.
* We include a small cosmological constant and a fixed-launch continuity
  property, useful also for the reflecting boundary problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open PDE

local notation "X" => V 4
local notation "Y" => V 3
local notation "M" => Mat 4 4
local notation "P" => BaseStation.P

/-- Accuracy parameters. The scale `h` is sampled at cycle seams. -/
class Scene where
  h : ℕ → ℝ
  j0 : ℕ
  q : ℕ

open Scene

def inputDisk : Set Y := {x | rad x < 0.1306}
def disk : Set Y := {x | rad x < 0.1304}

/-- Data for a normalized field and its time derivative, and cosmological constant
for the physical field. -/
structure Request where
  d : Y → M
  e : Y → M
  lam : ℝ

/-- Perturbation tolerance at launch index n. -/
structure Ready [BaseStation] [BiSeries] [Scene] (n : ℕ) (r : Request) : Prop where
  d_smooth : ContDiffOn ℝ ∞ r.d inputDisk
  e_smooth : ContDiffOn ℝ ∞ r.e inputDisk
  d_symm : ∀ x ∈ inputDisk, (r.d x).IsSymm
  e_symm : ∀ x ∈ inputDisk, (r.e x).IsSymm
  d_close : ∀ x ∈ inputDisk,
    jnorm j0 (r.d - fun y => BiSeries.i n (tx 0 y)) x ≤ h n ^ q
  e_close : ∀ x ∈ inputDisk,
    jnorm j0 (r.e - fun y => pd 0 (BiSeries.i n) (tx 0 y)) x ≤ h n ^ q
  lam_small : |r.lam| ≤ h n ^ q

structure Solution where
  u : X → M
  c : ℝ → ℝ
  S : X → Ein.Settings

def Solution.phys (s : Solution) : X → M := contracting s.c s.u

class Service where
  margin : ℝ
  α : ℝ
  run : ℕ → Request → Solution

open Service

def tube [Service] : Set X := {x | -margin < x 0 ∧ sp x ∈ disk}

/-- Times for comparison estimates in cycle k, relative to the launch. -/
def times [BaseStation] [Service] (k : ℕ) : Set ℝ :=
  if k = 0 then Ioc (-margin) P else Icc (k * P) ((k+1 : ℕ) * P)

def cycle [BaseStation] [Service] (k : ℕ) : Set X :=
  {x | x 0 ∈ times k ∧ sp x ∈ disk}

structure Exact [BiGauge] [Service] (r : Request) (s : Solution) : Prop where
  smooth : ContDiffOn ℝ ∞ s.u tube
  symm : ∀ x ∈ tube, (s.u x).IsSymm
  c_smooth : ContDiff ℝ ∞ s.c
  S_smooth : ContDiffOn ℝ ∞ s.S tube
  c_zero : ∀ t < margin, s.c t = 0
  S_eq : ∀ x ∈ tube, x 0 < margin ∨ 0.124 ≤ rad (sp x) → s.S x = BiGauge.i x
  data : ∀ x ∈ disk, s.u (tx 0 x) = r.d x
  velocity : ∀ x ∈ disk, pd 0 s.u (tx 0 x) = r.e x
  equation : ∀ x ∈ tube, (0.124 ≤ rad (sp x) ∨
      (∀ y ∈ tube, y 0 ∈ Ioo 0 (x 0 - margin) →
        rad (sp y) ≤ 0.1303 → Ein.C s.S s.phys y = 0)) →
    Ein.F s.S s.phys x + (2 * r.lam) • s.phys x = 0

/-- Service contract. Deep estimates are exposed even for bad requests and early
launches, to avoid repeated cases on finite initial segments (a default can run
the prototype itself). -/
class API [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [Service] : Prop where
  margin_pos : 0 < margin
  margin_lt : margin < P
  alpha_pos : 0 < α
  exact : ∀ᶠ n in atTop, ∀ r, Ready n r → Exact r (run n r)
  drift : ∀ n r, ContDiff ℝ ∞ (run n r).c ∧ ∀ t < margin, (run n r).c t = 0

  drift_small (j : ℕ) : ∃ N : ℕ, ∀ n k, N ≤ n+k → ∀ r t, t ∈ times k →
    jnorm j (deriv (run n r).c) t ≤ h (n+k) ^ α
  close : ∃ N : ℕ, ∀ n k, N ≤ n+k → ∀ r x, x ∈ cycle k →
    ContDiffAt ℝ ∞ (run n r).u x ∧
    jnorm (Merger.reserve Target.r) ((run n r).u - BiSeries.i n) x ≤ h (n+k) ^ α
  high : ∀ (n : ℕ) (r : Request) (j : ℕ), ∃ D : ℕ, ∀ᶠ k in atTop, ∀ x ∈ cycle k,
    jnorm j ((run n r).u - BiSeries.i n) x ≤ (h (n+k) ^ D)⁻¹
  continuity : ∀ᶠ n in atTop, ∀ {ι : Type} (l : Filter ι) (r : ι → Request) (r₀ : Request),
    Ready n r₀ → (∀ᶠ i in l, Ready n (r i)) →
    Tendsto (fun i => (r i).lam) l (𝓝 r₀.lam) →
    (∀ x ∈ inputDisk, Tendsto (fun i => (r i).d x) l (𝓝 (r₀.d x))) →
    (∀ x ∈ inputDisk, Tendsto (fun i => (r i).e x) l (𝓝 (r₀.e x))) →
    (∀ x ∈ tube, TendsCAt (Merger.reserve Target.r) l
      (fun i => (run n (r i)).u) (run n r₀).u x) ∧
    ∀ t, TendsCAt (Merger.reserve Target.r) l
      (fun i => (run n (r i)).c) (run n r₀).c t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
