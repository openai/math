module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Turns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleMean
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Feedback for WKB profiles (Hl)

`sample` approximates the sensors on a modulated field `r.eval`.
We evaluate X and other linear channels on the slow field; for C channels
take the angle average of the constraint of the modulated field before
reading. `env` uses these signals instead of the actual readings.

This gives a smooth operator through zero wavelength parameter. Laws for
the shrinking chamber, including uniform estimates for all jets and
accuracy to all orders under nonstationarity assumptions.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next Set Filter
open scoped Topology ContDiff Real Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "R" => Reduced.Param

section
variable (s : Scene) (p : ℝ) (r dr : Rep)

namespace Sample

/-- First jet of the modulated field, as a function of spacetime and angle. -/
def mod1 (z : Pad) : Jet1 G :=
  (r.g z.1 + p • r.amp z,
    fun i => pd i r.g z.1 + p • dSpace i r.amp z + pd i r.φ z.1 • dTheta r.amp z)

def dmod1 (z : Pad) : Jet1 G :=
  (dr.g z.1 + p • dr.amp z,
    fun i => pd i dr.g z.1 + p • dSpace i dr.amp z +
      (pd i dr.φ z.1 • dTheta r.amp z + pd i r.φ z.1 • dTheta dr.amp z))

def constraint (z : Pad) : Vec ℝ :=
  Reduced.C (s.envBase.uncurry z.1, mod1 p r z)

def dconstraint (z : Pad) : Vec ℝ :=
  fderiv ℝ Reduced.C (s.envBase.uncurry z.1, mod1 p r z) (0, dmod1 p r dr z)

def hoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Pad → E) (x : Sp) : E :=
  circleMean fun t => f (x, t)

end Sample

open Sample

/-- Signals for profiles. -/
def sample : Signals ℝ :=
  let u := Ground.curry r.g
  (s.setup.readX u, s.setup.readC (Ground.curry (hoop (constraint s p r))),
    s.output u, s.readScale u - s.paint.bias)

/-- Variation at fixed wavelength. -/
def dsample : Signals ℝ :=
  let du := Ground.curry dr.g
  (s.setup.readX du, s.setup.readC (Ground.curry (hoop (dconstraint s p r dr))),
    s.setup.readA du, s.readScale du)

def env : Sp → R :=
  (s.envBase + s.act (sample s p r)).uncurry

def denv : Sp → R :=
  (s.act (dsample s p r dr)).uncurry

end

namespace Sample

abbrev Panel := Sp → R

def actual (s : Scene) (u : TenField) : Panel :=
  (s.env (Ground.curry u)).uncurry

def dactual (s : Scene) (u du : TenField) : Panel :=
  (s.denv (Ground.curry u) (Ground.curry du)).uncurry

structure OK (s : Scene) (P : ℝ) : Prop where
  right : s.setup.RightI ⊤ P
  shrink : s = s.setup.shrink

/-! ### Exact laws -/

structure Reg (s : Scene) (r : Rep) : Prop where
  g : ∀ x ∈ s.setup.sensors, ContDiffAt ℝ 2 r.g x
  φ : ∀ x ∈ s.setup.sensors, ContDiffAt ℝ 2 r.φ x
  amp : ∀ x ∈ s.setup.sensors, ∀ t, ContDiffAt ℝ 2 r.amp (x, t)

structure Proper (s : Scene) (p : ℝ) (r : Rep) : Prop extends Reg s r where
  good : ∀ x ∈ s.setup.sensors, ∀ t, Reduced.Good (r.g x + p • r.amp (x, t))

/-- Zero amplitude as a germ at sensors. -/
def Quiet (s : Scene) (r : Rep) : Prop :=
  ∀ x ∈ s.setup.sensors, ∀ᶠ y in 𝓝 x, ∀ t, r.amp (y, t) = 0

def Round (s : Scene) (r : Rep) : Prop :=
  ∀ x ∈ s.setup.sensors, ∀ᶠ y in 𝓝 x, Function.Periodic (fun t => r.amp (y, t)) (2 * π)

def Rounds (s : Scene) (r : Rep) : Prop :=
  Round s r ∧ ∀ x ∈ s.setup.sensors, hoop r.amp x = 0

/-- Phase shift and/or local congruence. -/
def Spin (s : Scene) (c : ℝ) (r r' : Rep) : Prop :=
  ∀ x ∈ s.setup.sensors, ∀ᶠ y in 𝓝 x,
    r'.g y = r.g y ∧ r'.φ y = r.φ y ∧ ∀ t, r'.amp (y, t) = r.amp (y, t + c)

def Echo (s : Scene) (P : ℝ) (r : Rep) : Prop :=
  ∀ x ∈ s.setup.sensors, ∀ᶠ y in 𝓝 x,
    r.g (y + tx P 0) = r.g y ∧ r.φ (y + tx P 0) = r.φ y ∧
    ∀ t, r.amp (y + tx P 0, t) = r.amp (y, t)

def DEcho (s : Scene) (P : ℝ) (z : ℂ) (dr : Duo Rep) : Prop :=
  ∀ x ∈ s.setup.sensors, ∀ᶠ y in 𝓝 x,
    Turns z (fun j => (dr j).g y) (fun j => (dr j).g (y + tx P 0)) ∧
    Turns z (fun j => (dr j).φ y) (fun j => (dr j).φ (y + tx P 0)) ∧
    ∀ t, Turns z (fun j => (dr j).amp (y, t)) (fun j => (dr j).amp (y + tx P 0, t))

section
variable {Y E : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Dot (y : Y) (f : ℝ → Y → E) (df : Y → E) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry f) (0, y) ∧
    ∀ᶠ v in 𝓝 y, HasDerivAt (fun t => f t v) (df v) 0

end

structure Dots (s : Scene) (r : ℝ → Rep) (dr : Rep) : Prop where
  g : ∀ x ∈ s.setup.sensors, Dot x (fun t => (r t).g) dr.g
  φ : ∀ x ∈ s.setup.sensors, Dot x (fun t => (r t).φ) dr.φ
  amp : ∀ x ∈ s.setup.sensors, ∀ a, Dot (x, a) (fun t => (r t).amp) dr.amp

structure Exact (s : Scene) (P : ℝ) : Prop where
  zero {p r} : denv s p r 0 = 0
  smul {p r dr} (a : ℝ) :
    denv s p r (a • dr) = a • denv s p r dr
  add {p r d₁ d₂} :
    Proper s p r → Reg s d₁ → Reg s d₂ →
      denv s p r (d₁ + d₂) = denv s p r d₁ + denv s p r d₂
  quiet {p r} :
    Quiet s r → env s p r = actual s r.g
  dquiet {p r dr} :
    Quiet s r → Quiet s dr → denv s p r dr = dactual s r.g dr.g
  at_zero {r} :
    Proper s 0 r → Round s r → env s 0 r = actual s r.g
  dat_zero {r dr} :
    Proper s 0 r → Round s r → Reg s dr → Round s dr →
      denv s 0 r dr = dactual s r.g dr.g
  spin {p c r r'} :
    Proper s p r → Round s r → Spin s c r r' → env s p r' = env s p r
  dspin {p c r r' dr dr'} :
    Proper s p r → Round s r → Spin s c r r' →
    Reg s dr → Round s dr → Spin s c dr dr' →
      denv s p r' dr' = denv s p r dr
  echo {p r} :
    Proper s p r → Echo s P r → Function.Periodic (env s p r) (tx P 0)
  decho {p z r dr} :
    Proper s p r → Echo s P r → (∀ j, Reg s (dr j)) → DEcho s P z dr →
      ∀ x, Turns z (fun j => denv s p r (dr j) x) (fun j => denv s p r (dr j) (x + tx P 0))
  dots {p r dr} :
    Proper s p (r 0) → Dots s r dr →
      ∀ x, HasDerivAt (fun t => env s p (r t) x) (denv s p (r 0) dr x) 0
  off {p r x} :
    sp x ∈ cube → x ∉ s.setup.senders → env s p r =ᶠ[𝓝 x] s.envBase.uncurry
  doff {p r dr x} :
    sp x ∈ cube → x ∉ s.setup.senders → denv s p r dr =ᶠ[𝓝 x] 0

/-! ### Uniform joint estimates -/

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Near (s : Scene) (U : Hy (Set X)) (b : Budget) (w : Hy (ℝ → ℝ)) (f : Hy (X → Sp → E)) :=
  ∀ q : Hy X, Ev (q ∈ U) → ∀ x : Hy Sp, Ev (x ∈ s.setup.sensors) →
    AllJetAt b (w (x 0)) (fun y => f y.1 y.2) (q, x)

structure Nearby (s : Scene) (U : Hy (Set X)) (b : Budget) (w : Hy (ℝ → ℝ))
    (r : Hy (X → Rep)) : Prop where
  g : Near s U b w (fun q => (r q).g)
  φ : Near s U b w (fun q => (r q).φ)
  amp : ∀ q : Hy X, Ev (q ∈ U) → ∀ x : Hy Sp, Ev (x ∈ s.setup.sensors) → ∀ t : Hy ℝ,
    AllJetAt b (w (x 0)) (fun y => (r y.1).amp y.2) (q, x, t)

structure Pack (s : Scene) (U : Hy (Set X)) (p : Hy (X → ℝ))
    (r : Hy (X → Rep)) : Prop extends Nearby s U .base 1 r where
  wave : ∀ q : Hy X, Ev (q ∈ U) → AllJetAt .base 1 p q
  good : ∃ c : Set G, IsCompact c ∧ (∀ v ∈ c, Reduced.Good v) ∧
    Ev (∀ q ∈ U, ∀ x ∈ s.setup.sensors, ∀ t, (r q).g x + p q • (r q).amp (x, t) ∈ c)

structure DPack (s : Scene) (P : ℝ) (U : Hy (Set X)) (b : Budget) (A : Hy ℝ) (z : Hy ℂ)
    (dr : Hy (X → Rep)) : Prop extends Nearby s U b (fun t => A * fare P z t) dr where
  cost : rate P z ≲ 1

def Bounded (U : Hy (Set X)) (b : Budget) (w : Hy (ℝ → ℝ)) (f : Hy (X → Panel)) :=
  ∀ q : Hy X, Ev (q ∈ U) → ∀ x : Hy Sp,
    AllJetAt b (w (x 0)) (fun y => f y.1 y.2) (q, x)

structure Super (s : Scene) (P : ℝ) (U : Hy (Set X)) : Prop where
  env {p : Hy (X → ℝ)} {r : Hy (X → Rep)} :
    Pack s U p r →
      Bounded U .base 1 (fun q => env s (p q) (r q))
  denv {p : Hy (X → ℝ)} {r dr : Hy (X → Rep)} {b} {A : Hy ℝ} {z : Hy ℂ} :
    Pack s U p r → DPack s P U b A z dr →
      Bounded U b (fun t => A * fare P z t) (fun q => denv s (p q) (r q) (dr q))

/-! ### Restoration of the actual readings and leading expansions -/

def QuietAt (r : Rep) (x : Sp) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ t, r.amp (y, t) = 0

/-- Variation of `r.eval K` (at `K ≠ 0`). -/
def deval (K : ℝ) (r dr : Rep) (x : Sp) : G :=
  dr.g x + (K⁻¹ • dr.amp (x, K * r.φ x) + dr.φ x • dTheta r.amp (x, K * r.φ x))

structure Shot (s : Scene) (Ω : Scale) (U : Hy (Set X)) (r : Hy (X → Rep))
    (u : Hy (X → TenField)) : Prop extends Pack s U (fun _ => Ω.K⁻¹) r where
  rounds : Ev (∀ q ∈ U, Rounds s (r q))
  nonstat : ∀ q : Hy X, Ev (q ∈ U) → ∀ x : Hy Sp, Ev (x ∈ s.setup.sensors) →
    Ev (QuietAt (r q) x) ∨ 1 ≲ ‖grad (r q).φ x‖
  eval : Ev (∀ q ∈ U, ∀ x ∈ s.setup.sensors, u q =ᶠ[𝓝 x] (r q).eval Ω.K)

structure DShot (s : Scene) (P : ℝ) (Ω : Scale) (U : Hy (Set X))
    (r : Hy (X → Rep)) (b : Budget) (A : Hy ℝ) (z : Hy ℂ)
    (dr : Hy (X → Rep)) (du : Hy (X → TenField)) : Prop extends DPack s P U b A z dr where
  rounds : Ev (∀ q ∈ U, Rounds s (dr q))
  nonstat : ∀ q : Hy X, Ev (q ∈ U) → ∀ x : Hy Sp, Ev (x ∈ s.setup.sensors) →
    Ev (QuietAt (dr q) x) ∨ 1 ≲ ‖grad (r q).φ x‖
  eval : Ev (∀ q ∈ U, ∀ x ∈ s.setup.sensors, du q =ᶠ[𝓝 x] deval Ω.K (r q) (dr q))

/-- Hypothesis on the leading expansion at sensors. -/
structure First (s : Scene) (Ω : Scale) (U : Hy (Set X)) (r : Hy (X → Rep))
    (g c : Hy (X → TenField)) : Prop where
  base : Near s U .base 1 g
  column : Near s U .base 1 c
  leads : ∃ δ : Hy ℝ, δ ≺ Ω.σ ∧ Near s U .base (fun _ => δ) (fun q => (r q).g - g q - Ω.σ • c q)

structure DFirst (s : Scene) (P : ℝ) (Ω : Scale) (U : Hy (Set X))
    (z : Hy ℂ) (dr : Hy (X → Rep)) (d : Hy (X → TenField)) : Prop where
  column : Near s U .base (fare P z) d
  leads : ∃ δ : Hy ℝ, δ ≺ Ω.σ ∧
    Near s U .base (fun t => δ * fare P z t) (fun q => (dr q).g - Ω.σ • d q)

/-- The conclusions, in a form factoring out the base assumptions. -/
structure Wins (s : Scene) (P : ℝ) (Ω : Scale) (U : Hy (Set X))
    (r : Hy (X → Rep)) (u : Hy (X → TenField)) : Prop where
  restore : ∃ η : Hy ℝ, η ≺[Ω.poly] 1 ∧ Bounded U .base (fun _ => η)
    (fun q => actual s (u q) - env s Ω.K⁻¹ (r q))
  drestore {b} {A : Hy ℝ} {z : Hy ℂ} {dr : Hy (X → Rep)} {du : Hy (X → TenField)} :
    DShot s P Ω U r b A z dr du → b ≤ Ω.sub → Ev (0 < A) →
    ∃ η : Hy ℝ, η ≺[Ω.poly] A ∧ Bounded U .base (fun t => η * fare P z t)
      (fun q => dactual s (u q) (du q) - denv s Ω.K⁻¹ (r q) (dr q))
  first {g c : Hy (X → TenField)} :
    First s Ω U r g c →
    ∃ δ : Hy ℝ, δ ≺ Ω.σ ∧ Bounded U .base (fun _ => δ)
      (fun q => actual s (u q) - actual s (g q) - Ω.σ • dactual s (g q) (c q))
  dfirst {g c : Hy (X → TenField)}
      {z : Hy ℂ} {dr : Hy (X → Rep)} {du d : Hy (X → TenField)} :
    First s Ω U r g c → DShot s P Ω U r .base 1 z dr du → DFirst s P Ω U z dr d →
    ∃ δ : Hy ℝ, δ ≺ Ω.σ ∧ Bounded U .base (fun t => δ * fare P z t)
      (fun q => dactual s (u q) (du q) - Ω.σ • dactual s (g q) (d q))

end

class API : Prop where
  exact {s P} : OK s P → Exact s P
  super {s P} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Hy (Set X)} :
    OK s P → Super s P U
  wins {s P Ω} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {d : ℝ} {r : Hy (X → Rep)} {u : Hy (X → TenField)} :
    OK s P → Shot s Ω (Metric.ball 0 d) r u → Wins s P Ω (Metric.ball 0 d) r u

end Sample

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
