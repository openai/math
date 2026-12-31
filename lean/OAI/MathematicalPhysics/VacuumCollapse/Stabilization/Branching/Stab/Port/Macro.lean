module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Repeat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# Response to smooth drives (Hi1–2, Hj)

These are the "macro" operators before studying the singular impulse
responses. We have a finite-dimensional unstable state, and plain
retarded evolutions and Green evolutions for drives with the corresponding
past condition or two-sided growth condition.

Crucially, for smooth inputs:
* Fields are smooth up to the edge away from red.
* The improper readings converge and are smooth for the designated ports.
* We have estimates for these outputs from all-orders input bounds.

Here we give a contract for the operators, with ordinary inputs, as well
as estimates with hyper-inputs at **fixed** scope. Thus in particular the
estimates do not require a smooth family of nearby stations.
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

local notation "G" => Ten ℝ

namespace Scope

variable [Tracks]
variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

/-- Local wave operator coefficients. -/
abbrev lc : V 4 → WJ.LC SymIx ℝ :=
  (b.τ.scene.lc b.τ.u).uncurry

/-- Basic outputs for a smooth drive. -/
structure Played (f : Ground G) (a : Song e.θ) : Prop where
  drive : a.drive = Drive.accel f
  plays : b.τ.Plays a
  reads : ∀ {z}, z ∈ b.recv → b.Reads a z
  field : ∀ {x}, x ∈ b.heart → Sm a.u.uncurry x
  sky : ∀ {z}, z ∈ b.recv → Sm (b.read a) z
  read_shift {z} : z ∈ b.recv → ∀ k : ℤ,
    b.read a (z.shift (k * b.P)) = b.read (Song.shift b.P k a) z
  read_dilate {z} : z ∈ b.recv → ∀ {r}, 0 < r → b.read a (z.dilate r) = r * b.read a z
  profile : Ha.Profile (↑(e.θ.S / 10 : ℕ)) a.u
  dF {x} : sp x ∈ Ha.ki → (b.τ.scene.dF b.τ.u a.u).uncurry x = f.uncurry x
  resid {x} : sp x ∈ Ha.ki → x ∉ b.τ.setup.locus →
    lapp b.lc a.u.uncurry x = f.uncurry x

structure Tame (β : Budget) (A : Hy ℝ) (a : Hy (Song e.θ)) : Prop where
  slice : b.τ.slice 0 a ≲g[β, stGauge e.θ e.θ.mid] A
  field {x} : x ∈ b.heart → ∀ {y : Hy (V 4)}, Near (𝓝 x) y → AllJetAt β A a.u.uncurry y
  sky {z} : z ∈ b.recv → ∀ {w : Hy Sky}, Near (𝓝 z) w → AllJetAt β A (b.read a) w

structure Macros : Prop where
  mode (v) : b.Played 0 (b.mode v)
  mode_slice (v) : b.τ.slice 0 (b.mode v) = b.f.emb v
  mode_shift (k : ℤ) (v) : Song.shift b.P k (b.mode v) = b.mode ((b.A ^ k) v)

  ret {f} : RetForce f → b.Played f (b.ret f)
  ret_shift {f} : RetForce f → ∀ k : ℤ,
    Song.shift b.P k (b.ret f) = b.ret (shiftForce (k * b.P) f)
  ret_zero {f s} : RetForce f → Past s f →
    ∀ t, t ≤ s → (b.ret f).u t = 0 ∧ (b.ret f).slots t = 0
  ret_read_zero {f s} : RetForce f → Past s f →
    ∀ {z}, z ∈ b.recv → z.t ≤ s → b.read (b.ret f) z = 0

  green {f} : FullForce b.r f → b.Played f (b.green f)
  green_shift {f} : FullForce b.r f → ∀ k : ℤ,
    Song.shift b.P k (b.green f) = b.green (shiftForce (k * b.P) f)

  ret_green {f} : Brief f → b.ret f - b.green f = b.mode (b.B f)
  B_shift {f} : Brief f → ∀ k : ℤ, b.B (shiftForce (k * b.P) f) = (b.A ^ k) (b.B f)
  B_future {f} : Brief f → Future 0 f → b.B f = b.f.get (b.τ.slice 0 (b.ret f))

  A_back : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ), k ≤ 0 → ∀ v,
    ‖(b.A ^ k) v‖ ≤ C * Real.exp (-b.η * (k * b.P)) * ‖v‖

  mode_bound {β} {v : Hy (V n)} : ‖v‖ ≲[β] 1 → b.Tame β 1 (b.mode v)
  ret_bound {β} {f : Hy (Ground G)} : TameRet β f → b.Tame β 1 (b.ret f)
  green_bound {β} {f : Hy (Ground G)} : TameFull β b.r f → b.Tame β 1 (b.green f)
  green_sky {β} {f : Hy (Ground G)} : TameFull β b.r f →
    ∀ (k : Hy ℤ) {z}, z ∈ b.recv → ∀ {w : Hy Sky}, Near (𝓝 z) w →
    AllJetAt β (Real.exp (b.r * (k * b.P)))
      (fun a : Sky => b.read (b.green f) (a.shift (k * b.P))) w

  B_bound {β} {f : Hy (Ground G)} : TameBrief β f → ‖b.B f‖ ≲[β] 1
  B_small {f : Hy (Ground G)} : TameBrief .base f →
    (∀ k : ℕ, ∀ x : Hy (V 4), jnorm k f.uncurry x ≺ 1) → ‖b.B f‖ ≺ 1

  /-- Quantitative corner law, for slot detection. The coefficient is moved
  by a compensating power to sample the *same* slot in the remote past. -/
  corner {z} (hz : z ∈ b.recv) (v : V n) (t₀ : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      let a := b.mode ((b.A ^ (k : ℤ)) v)
      let t := t₀ - k * b.P
      let y := z.atTime b.g t
      let c := Sky.corner (fun u => (b.τ.slots u).frame) (fun u => (a.slots u).frame) y
      |b.read a y + c| < Real.exp (t * (0.02 * e.θ.α * b.τ.rates.κ))

  rep {m : ℕ} : 0 < m → ∀ {a}, b.τ.Plays a →
    a.tape = 0 → a.rates = 0 →
    (b.τ.rep m).Plays a ∧ (b.τ.rep m).slice 0 a = b.τ.slice 0 a

end Scope

class MacroAPI [Tracks] [Stage] : Prop where
  macros {e n} {b : Scope e n} : b.OK → b.Macros

namespace Scope.OK

export MacroAPI (macros)
end Scope.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
