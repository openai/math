module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Test

/-!
# Continuing the Newton gliders: contract

A production of orbits in stationary toric metrics. Here the metric
is already in pp coordinates. The algorithm is real, and we control
both low-order and high-order behavior for use at different zooms.

* Baseline for continuation is a family of Newton solutions
  (`Harbor`). Near it we get gliders and Gaussian maps on **fixed**
  pitch and normal intervals.
* We send in a family of pp metrics with an auxiliary parameter,
  getting joint estimates. Nevertheless the output as a function of
  these parameters is *pointwise* in the metric being supplied.
  This lets us interpolate for stability.
* Require through some finite number of derivatives a fixed
  tolerance to the baseline, and get uniform bounds (allowing a
  fixed number of orders lost).
* For high bounds supply a width exponent for the metric. The
  smallness threshold for the low-order comparison doesn't depend on
  a requested high order. This separation is useful for producing
  smooth data for an iteration of unbounded length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

open Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

structure Harbor where
  ε : ℝ
  V : Test.XY → Test.XY → ℝ
  f : Test.Family
  /-- Compact set in the meridian. -/
  box : Set Test.XY
  /-- Half-width for parameter. -/
  b : ℝ

/-- Auxiliary parameter θ plus one real coordinate. -/
abbrev Aux := Test.XY × ℝ

abbrev AuxK [Zoom] := KV 2 × K

namespace Harbor

variable (h : Harbor)

def sheet (θ : Test.XY) : Sheet ℝ :=
  fun z => diag2 (Matrix.of (vec2 (vec2 (-2 * h.V θ z) 1) (vec2 1 0))) 1

def model : Aux → Sheet ℝ := fun a => h.sheet a.1

def p : ℝ := -h.ε * h.f.E 0

structure Safe : Prop where
  sign : h.ε = 1 ∨ h.ε = -1
  runs : h.f.Runs h.V (interior h.box)
  compact : IsCompact h.box
  mirror : ∀ z ∈ h.box, Test.reflect z ∈ h.box
  pos : 0 < h.b
  smooth (θ z) : ‖θ‖ ≤ h.b → z ∈ h.box →
    ContDiffAt ℝ ∞ (Function.uncurry h.V) (θ,z)
  reflect (θ z) : h.V θ (Test.reflect z) = h.V θ z

section
variable [Zoom]

def base : Set (KV 2) := {z | ∃ x ∈ h.box, Shadows z x}
def inner : Set (KV 2) := {z | ∃ x ∈ interior h.box, Shadows z x}
def aux : Set AuxK := {x | ∃ y : Aux, ‖y‖ ≤ h.b ∧ Shadows x y}
def zone : Set (AuxK × KV 2) := h.aux ×ˢ h.base

def target : AuxK × KV 2 → KMat 4 4 :=
  shadowExt (Function.uncurry h.model)

end

end Harbor

/-! ## Cruiser, the solution operator -/

structure Cruiser where
  run : Sheet ℝ → Roll ℝ
  /-- Tolerance for input. -/
  δ : ℝ
  /-- Half-width for parameters, pitch and normal coordinate
  in output. -/
  r : ℝ
  C : ℝ

namespace Cruiser

/-- Recovery statements at model metrics. -/
structure Recall (h : Harbor) (θ : Test.XY) (p : ℝ) (r : Roll ℝ) : Prop where
  ℓ : r.ℓ p = (h.f.path θ (-h.ε*p)).ℓ
  mean : r.mean p 0 = r.ℓ p
  vel (s) : r.vel p s 0 = r.ℓ p
  z (s) : r.z p 0 s = (h.f.path θ (-h.ε*p)).z s
  N (s) : bot2 (r.N p 0 s) = h.ε • (h.f.path θ (-h.ε*p)).normal s
  A : r.A p = (h.f.model h.V θ (-h.ε*p)).A
  B : r.B p = (h.f.model h.V θ (-h.ε*p)).B
  ξ : r.ξ p = (h.f.model h.V θ (-h.ε*p)).ξ
  ρ : r.ρ p = (h.f.model h.V θ (-h.ε*p)).ρ
  Φ : r.Φ p = h.f.phi h.V θ (-h.ε*p)

open ZoomCalc.Cart

section
variable [Zoom] (c : Cruiser) (h : Harbor)

/-- Domains for outputs. -/
def Small (a : AuxK) : Prop := size a < K.real c.r

def Window (p n : K) : Prop :=
  |p - K.real h.p| < K.real c.r ∧ |n| < K.real c.r

def strip : Set (KV 3) := {x | c.Window h (x 0) (x 1)}

def out : Set (AuxK × KV 3) :=
  {x | c.Small x} ×ˢ c.strip h

end

/-- Packed with the auxiliary parameter. -/
def log (c : Cruiser) (μ : Aux → Sheet ℝ) (f : Roll.Flag)
    (x : Aux × V 3) : ℝ := (c.run (μ x.1)).val f x.2

end Cruiser

/-! ## Input and output conditions -/

def revMat : Mat 4 4 :=
  Matrix.diagonal (vec4 (-1) (-1) 1 (-1))

structure EvenSheet (g : Sheet ℝ) : Prop where
  symm (z) : (g z).IsSymm
  rev (z) : g (Test.reflect z) = revMat * g z * revMat

section

open ZoomCalc.Cart

variable [Zoom]

def Through {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (m : ℕ) (b : K) (D : Set A) (f : A → B) : Prop :=
  ∀ x ∈ D, ∀ j : ℕ, j ≤ m →
    ∀ v : Fin j → A, (∀ i, size (v i) ≤ 1) → size (iterZ j f x v) ≤ b

/-- Acceptance test for a metric family μ. -/
structure Ticket (c : Cruiser) (h : Harbor) (m : ℕ) (w : ℝ)
    (μ : Hy (Aux → Sheet ℝ)) : Prop where
  nonneg : 0 ≤ w
  even : Ev (∀ a, EvenSheet (μ a))
  rate : RateZ (Function.uncurry μ) h.zone 0 w
  close : Through (m+100) (K.real c.δ) h.zone
    (shadowExt (Function.uncurry μ) - h.target)

/-- Conditions fulfilled on the output. The raw output at a
single parameter supplies all the readings in the orbit conditions. -/
structure Floats (c : Cruiser) (h : Harbor) (m : ℕ) (w : ℝ)
    (μ : Hy (Aux → Sheet ℝ)) : Prop where
  rate (f) : RateZ (c.log μ f) (c.out h) 0 (10^10 * w)
  low (f) : Through m (K.real c.C) (c.out h) (shadowExt (c.log μ f) : _ → K)

  periodic : Ev (∀ a : Aux, ‖a‖ < c.r →
    ∀ p n : ℝ, |p - h.p| < c.r → |n| < c.r →
      (c.run (μ a)).Loops p n (2*Real.pi) ∧
      (c.run (μ a)).Reversible p n)
  works {a : AuxK} {ar : Hy Aux} :
    c.Small a → Reads a ar →
    ∀ (r : Roll K) (g : Sheet K),
    (∀ f, ModelsOn (r.val f) ((c.run (μ ar)).val f) (c.strip h)) →
    ModelsOn g (μ ar) h.inner →
    ∀ p n, c.Window h p n →
    (∀ s, r.z p n s ∈ h.inner) ∧
    r.Orbit (K.real h.ε) g p ∧
    r.Normal g p n ∧
    r.Profile (K.real h.ε) g p

end

structure Serviceable (c : Cruiser) (h : Harbor) (m : ℕ) : Prop where
  δ_pos : 0 < c.δ
  r_pos : 0 < c.r
  small : c.r < h.b
  recall : ∀ᶠ x in 𝓝 ((0 : Test.XY), h.p),
    Cruiser.Recall h x.1 x.2 (c.run (h.sheet x.1))
  floats [Zoom] {w μ} : Ticket c h m w μ → Floats c h m w μ

class Theory : Prop where
  sail (h : Harbor) (m : ℕ) :
    h.Safe → ∃ c, Serviceable c h m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor
