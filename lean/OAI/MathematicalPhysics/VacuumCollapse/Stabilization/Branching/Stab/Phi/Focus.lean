module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi

/-!
# Chamber codec

For the compact implicit mapping problem of Hc. The read map yields
canonical fields on the shrinking chamber in low regularity. For
higher regularity fields we have a write map that's a compact right
inverse. The Hilbert space stays fixed throughout.

Real, periodic fields here; twist can be added by modulation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Stab.Codec Branching.EAlg SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances

structure Focus (θ : Turf) where
  k : ℕ
  P : ℝ

variable [Radio]

namespace Focus

variable {θ : Turf} (a : Focus θ)

local notation "F" => Ground (Ten ℝ)

structure Good : Prop where
  valid : θ.Valid
  level : a.k = θ.xlo ∨ a.k = θ.xhi
  pos : 0 < a.P

def lens : Lens :=
  ⟨a.k + 10, θ.xt, a.P⟩

def read : X →ₗ[ℝ] F :=
  LinearMap.pi fun t => Ha.shopI.cut ∘ₗ LinearMap.proj t ∘ₗ a.lens.read

def write : F →ₗ[ℝ] X :=
  a.lens.write

abbrev low := Low θ a.k univ

abbrev rich := Rich θ a.k univ

def window : Gauge X where
  ball x r := a.rich (a.read x) r ∧ a.write (a.read x) = x

structure Bounds (C : ℝ) : Prop where
  pos : 0 < C
  read (x : X) : a.low (a.read x) (C * ‖x‖)
  read_tail (x : X) (n : ℕ) :
    a.low (a.read (x - Codec.proj n x)) (C * ‖x‖ / Lens.saving n)
  write {u : F} {r : ℝ} : Function.Periodic u a.P → a.rich u r → ‖a.write u‖ ≤ C * r
  write_tail {u : F} {r : ℝ} : Function.Periodic u a.P → a.rich u r →
    ∀ n, ‖a.write u - Codec.proj n (a.write u)‖ ≤ C * r / Lens.saving n

structure Facts : Prop where
  periodic (x : X) : Function.Periodic (a.read x) a.P
  canon (x : X) : Canon (a.read x)
  bounds : ∃ C, a.Bounds C
  project (m : ℕ) : ∃ C > 0, ∃ j : ℕ, ∀ n (x : X),
    Ground.Iso m univ (a.read (Codec.proj n x)) (C * ‖x‖ * (n + 1 : ℝ) ^ j)
  read_write {u : F} : Function.Periodic u a.P → a.rich.mem u → Canon u →
    a.read (a.write u) = u
  valid : a.window.Valid
  compact (r : ℝ) : IsCompact {x | a.window x r}

variable {a}

lemma window_iff {x : X} {r : ℝ} :
    a.window x r ↔ a.rich (a.read x) r ∧ a.write (a.read x) = x :=
  Iff.rfl

lemma Facts.window_write (h : a.Facts) {u : F} {r : ℝ} (hp : Function.Periodic u a.P)
    (hu : a.rich u r) (hc : Canon u) :
    a.window (a.write u) r := by
  rw [window_iff, h.read_write hp ⟨_, hu⟩ hc]
  exact ⟨hu, rfl⟩

end Focus

class FocusAPI : Prop where
  facts {θ : Turf} {a : Focus θ} : a.Good → a.Facts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi
