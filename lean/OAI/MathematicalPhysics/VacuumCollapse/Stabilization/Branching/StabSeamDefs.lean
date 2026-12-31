module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Seam: plays and spectral data

Core definitions. Compare Hc (linear columns), Hf (second, genuine return
map and spectral calculation). The low-level ingredients from slab theory
are here abstracted as `Tracks`; in particular we use *actual solutions* to
define linear operators, with arbitrary algebraic extension. No choice of
paralinearization parameters enters the definition of the seam.

* `FlowOn`, `Flows`: solution (slab, global).
* `Plays`: global solution with mid-level state at zero.
* `Loop`, `Wind`: periodic/twisted plays for a single tape page.
* `A`, `kick`: one period's evolution.
* `Circle`: availability of page controls for resolving a state fault.
* `Separated`, `Un`, `Stable`: dichotomy data.
* `ret`, `green`, `response`, `unst`: whole-line solution operators.

`Loop`, `Wind` are used with **additional** hypotheses (admissible tapes, etc.).
In particular, `slice` need not read off the state correctly for bad input data.
-/

set_option autoImplicit false

public section

noncomputable section

section
namespace Turf
open SmoothBranching SmoothBranching.Turf

/-- Level defining the splitting. We shall have estimates on the projection
on somewhat smoother data. -/
@[expose] def floor (θ : Turf) : ℝ := θ.S + 30

@[expose] def mid (θ : Turf) : ℝ := θ.S + 50

@[expose] def high (θ : Turf) : ℝ := θ.S + 80

end Turf
end

namespace Stab
open SmoothBranching SmoothBranching.Stab

/-- Ingredients from the slab theory. -/
class Tracks where
  /-- Spatial level `j` (remainder field), level `j-1` (velocity), and slots. -/
  stGauge (θ : Turf) (j : ℝ) : Gauge (State θ)
  /-- Slab solutions with (or without) feedback. -/
  flowSpace {θ : Turf} (τ : Take θ) (feedback : Bool) (T : Set ℝ) : Submodule ℝ (Song θ)
  /-- Slice the solution into remainder-field Cauchy data and slots. -/
  slice {θ : Turf} (τ : Take θ) (t : ℝ) : Song θ →ₗ[ℝ] State θ

export Tracks (stGauge)

namespace Take

export Tracks (flowSpace slice)

variable [Tracks] {θ : Turf}

@[expose] def FlowOn (τ : Take θ) (feedback : Bool) (T : Set ℝ) (s : Song θ) : Prop :=
  s ∈ τ.flowSpace feedback T

abbrev Flows (τ : Take θ) : Song θ → Prop := τ.FlowOn true Set.univ

@[expose] def Plays (τ : Take θ) (s : Song θ) : Prop :=
  τ.Flows s ∧ (stGauge θ θ.mid).mem (τ.slice 0 s)

@[expose] def Loop (τ : Take θ) (p : Page) (s : Song θ) : Prop :=
  s.drive = Drive.loop p ∧ Song.shift τ.P 1 s = s ∧ τ.Plays s

@[expose] def Wind (τ : Take θ) (z : ℂ) (p : Cx Page) (s : Cx (Song θ)) : Prop :=
  Cx.map Song.drive s = Drive.wind z p ∧
  Cx.map (Song.shift τ.P 1) s = z • s ∧
  ∀ w, τ.Plays (s w)

/-! ## Return map -/

private def stepMap (τ : Take θ) : State θ × Drive →ₗ[ℝ] State θ :=
  Green.factorOn (τ.FlowOn true (Set.Icc 0 τ.P)) ((τ.slice 0).prod Song.drive)
    (τ.slice τ.P)

/-- Time-period map on seam data. -/
def A (τ : Take θ) : Module.End ℝ (State θ) :=
  (stepMap τ).comp (LinearMap.inl ..)

/-- Contribution of inputs to next seam. -/
def kick (τ : Take θ) : Drive →ₗ[ℝ] State θ :=
  (stepMap τ).comp (LinearMap.inr ..)

theorem step_eq {τ : Take θ}
    (hu : ∀ s, τ.FlowOn true (Set.Icc 0 τ.P) s → τ.slice 0 s = 0 →
      s.drive = 0 → τ.slice τ.P s = 0)
    {s : Song θ} (hs : τ.FlowOn true (Set.Icc 0 τ.P) s) :
    τ.slice τ.P s = τ.A (τ.slice 0 s) + τ.kick s.drive := by
  symm
  change stepMap τ (_, 0) + stepMap τ (0, _) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact Green.factorOn_apply (τ.flowSpace true (Set.Icc 0 τ.P)) ((τ.slice 0).prod Song.drive)
    (τ.slice τ.P) (fun s h e => hu s h (congrArg Prod.fst e) (congrArg Prod.snd e)) hs

/-- Residual to be zero at a successful twist. -/
@[expose] def fault (τ : Take θ) (z : ℂ) (x : Cx (State θ)) (d : Cx Drive) : Cx (State θ) :=
  z • x - (Cx.map τ.A x + Cx.map τ.kick d)

/-- Ability to hit arbitrary (high regularity) state faults. -/
@[expose] def Controls (τ : Take θ) (z : ℂ) (allowed : Cx Page → Prop) : Prop :=
  ∀ y, (stGauge θ θ.high).cx.mem y →
    ∃ x p, (stGauge θ θ.mid).cx.mem x ∧ allowed p ∧
      τ.fault z x (Drive.wind z p) = y

/-- Control on the entire unit circle with built-in tapes. -/
@[expose] def Circle (τ : Take θ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → τ.Controls z (fun p => ∀ w, Page.Built θ (p w))

/-! ## Slow space

Rates `r` are per physical time, positive for forward growth.
-/

@[expose] def γ (τ : Take θ) : ℝ := θ.α ^ 9 * τ.rates.κ

abbrev Un (τ : Take θ) (r : ℝ) : Submodule ℝ (State θ) :=
  Green.Past (stGauge θ θ.floor) τ.A (r * τ.P)

abbrev Separated (τ : Take θ) (r : ℝ) : Prop :=
  Green.Gap (stGauge θ θ.floor) τ.A (r * τ.P)

abbrev proj (τ : Take θ) (r : ℝ) : Module.End ℝ (State θ) :=
  Green.proj (stGauge θ θ.floor) τ.A (r * τ.P)

@[expose] def Stable (τ : Take θ) : Prop :=
  τ.Un (-τ.γ) = ⊥

abbrev Frames (τ : Take θ) (r : ℝ) {n : ℕ}
    (f : Green.Frame (State θ) n) : Prop :=
  Green.Frames (stGauge θ θ.floor) τ.A (r * τ.P) f

/-! ## Solutions with prescribed growth

For these definitions, we enforce the growth condition on the states at
multiples of the period. The slab bounds recover control of the fields.

`ret` is defined with zero data in the remote past.
For `green` we impose two-sided bounds at a gap. In case of stability,
`response` will work simultaneously for a range of rates (thus we impose
only the past condition).
-/

@[expose] def slices (τ : Take θ) : Song θ →ₗ[ℝ] (ℤ → State θ) :=
  LinearMap.pi fun n => τ.slice (n * τ.P)

theorem slices_apply (τ : Take θ) (s : Song θ) (n : ℤ) :
    τ.slices s n = τ.slice (n * τ.P) s := rfl

@[simp] theorem slices_zero (τ : Take θ) (s : Song θ) :
    τ.slices s 0 = τ.slice 0 s := by
  rw [slices_apply, Int.cast_zero, zero_mul]

@[expose] def ret (τ : Take θ) : Drive →ₗ[ℝ] Song θ :=
  Green.factorOn (fun s => τ.Flows s ∧ ∃ k : ℤ, ∀ n : ℤ, n ≤ k → τ.slices s n = 0)
    Song.drive LinearMap.id

@[expose] def green (τ : Take θ) (r : ℝ) : Drive →ₗ[ℝ] Song θ :=
  Green.factorOn
    (fun s => τ.Flows s ∧ (Green.full (stGauge θ θ.floor) (r * τ.P)).mem (τ.slices s))
    Song.drive LinearMap.id

@[expose] def response (τ : Take θ) : Drive →ₗ[ℝ] Song θ :=
  Green.factorOn
    (fun s => τ.Flows s ∧ (Green.past (stGauge θ θ.floor) (-τ.γ * τ.P)).mem (τ.slices s))
    Song.drive LinearMap.id

/-- Extend slow data to an ancient homogeneous solution. -/
@[expose] def unst (τ : Take θ) (r : ℝ) : State θ →ₗ[ℝ] Song θ :=
  Green.factorOn
    (fun s => τ.Flows s ∧ s.drive = 0 ∧
      (Green.past (stGauge θ θ.floor) (r * τ.P)).mem (τ.slices s))
    (τ.slice 0) LinearMap.id

end Take

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
