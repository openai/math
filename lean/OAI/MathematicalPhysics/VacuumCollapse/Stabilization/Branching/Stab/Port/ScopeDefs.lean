module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Scope conditions (Hi)

We are past rendering, before laser installation. We want **some**
scope giving both PBH tests; this is the result of the Hi–Hj construction.

For an open range of exponential rates we use one and the same frame.
The rate slack will matter in Green kernel estimates with arbitrarily
many periods of delay.

This file also gives some purely geometric consequences at a scope.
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

namespace Scope

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

/-- A zone for local equations. Includes the heart but is open. -/
def warm : Set (V 4) :=
  b.punctured ∩ {x | rad (sp x) < 0.12 ∧ Sm b.g x ∧ Sm b.τ.u.uncurry x}

/-- The wavefront escape condition does **not** require avoiding red. -/
def Escapes (z : Sky) : Prop :=
  ∃ t ≥ z.t, Through b.g {x | rad (sp x) < 0.12} z.t z.phase t ∧
    0 < b.sheet.gap (z.atTime b.g t).1

structure Window (D : Set Sky) : Prop where
  isOpen : IsOpen D
  shift {z} : z ∈ D → ∀ k : ℤ, z.shift (k * b.P) ∈ D
  dilate {z} : z ∈ D → ∀ {r}, 0 < r → z.dilate r ∈ D

local notation "shellR" => Geometry.shell 0 Geometry.Sector.R

structure Zones : Prop where
  inside_open : IsOpen b.inside
  closedInside_closed : IsClosed b.closedInside
  punctured_open : IsOpen b.punctured
  warm_open : IsOpen b.warm
  inside_heart : b.inside ⊆ b.heart
  heart_warm : b.heart ⊆ b.warm

  recv : b.Window b.recv
  recv_past {z} : z ∈ b.recv → ∀ {t}, t ≤ z.t → z.atTime b.g t ∈ b.recv
  send : b.Window b.send
  segment {z} : z ∈ b.send → z.1 ∈ b.heart → ∃ t, b.Segment z t
  segment_open {z t} : b.Segment z t → ∀ᶠ p : Sky × ℝ in 𝓝 (z, t), b.Segment p.1 p.2
  segment_send {z t} : b.Segment z t → ∀ {s}, s ∈ Icc z.t t → z.atTime b.g s ∈ b.send

  patch_open : IsOpen {x | b.Patch x}
  patch_shift {x} : b.Patch x → ∀ k : ℤ, b.Patch (x + tx (k * b.P) 0)
  patch_inside {x} : b.Patch x → x ∈ b.inside
  eligible : b.Window b.eligible
  O : b.Window b.O
  O_eligible : b.O ⊆ b.eligible
  O_dense : b.eligible ⊆ closure b.O
  O_nonempty : b.O.Nonempty
  O_recv : b.O ⊆ b.recv
  O_send : b.O ⊆ b.send
  recv_eligible {z} : z ∈ b.eligible → Cal.Incoming b.shell z.1 z.2 → z ∈ b.recv
  send_eligible {z} : z ∈ b.eligible → Cal.Outgoing b.shell z.1 z.2 → z ∈ b.send
  patch_escapes {z : Sky} : b.Patch z.1 → z.2 ≠ 0 → b.Escapes z
  patch_through {z : Sky} : b.Patch z.1 → z.2 ≠ 0 → ∀ t,
    Through b.g shellR z.t z.phase t ↔ Through b.shell.fi shellR z.t z.phase t
  patch_agree {z : Sky} : b.Patch z.1 → z.2 ≠ 0 →
    ∀ {t}, Through b.shell.fi shellR z.t z.phase t →
      z.atTime b.g t = z.atTime b.shell.fi t ∧
      (z.atTime b.g t).1 ∉ b.shell.dirty

variable [Tracks] [Stage]

structure OK : Prop where
  render : Rendered e false b.s
  fast : -6 * b.τ.γ < b.r
  slack : b.r < -b.η
  rate : 4 * b.τ.γ < b.η
  gap : b.τ.Separated b.r
  gap' : b.τ.Separated (-b.η)
  frame : b.τ.Frames b.r b.f
  frame' : b.τ.Frames (-b.η) b.f

/-- Minimize the dimension of darkness. We treat receive first;
for send we minimize only among scopes passing the receive test. -/
structure Best (side : Side) : Prop where
  ok : b.OK
  listen : side = .send → b.Listen
  min {m : ℕ} (c : Scope e m) : c.OK → (side = .send → c.Listen) →
    Module.finrank ℝ (b.darkSpace side) ≤ Module.finrank ℝ (c.darkSpace side)

theorem exists_best {e : Cal.Env} {side : Side}
    (h : ∃ (m : ℕ) (c : Scope e m), c.OK ∧ (side = .send → c.Listen)) :
    ∃ (m : ℕ) (c : Scope e m), c.Best side := by
  classical
  have ex : ∃ d, ∃ (m : ℕ) (c : Scope e m),
      c.OK ∧ (side = .send → c.Listen) ∧ Module.finrank ℝ (c.darkSpace side) = d := by
    obtain ⟨m, c, ho, hl⟩ := h
    exact ⟨_, m, c, ho, hl, rfl⟩
  obtain ⟨m, c, ho, hl, hd⟩ := Nat.find_spec ex
  refine ⟨m, c, ho, hl, fun {m'} c' ho' hl' => ?_⟩
  rw [hd]
  exact Nat.find_min' ex ⟨m', c', ho', hl', rfl⟩

end Scope

class GeometryAPI [Tracks] [Stage] : Prop where
  geom {e n} {b : Scope e n} : b.OK → b.Zones
  scope {e} {s : Show e.θ} : Rendered e false s →
    ∃ (n : ℕ) (b : Scope e n), b.OK ∧ b.s = s

namespace Scope.OK

export GeometryAPI (geom)
end Scope.OK

/-- Both PBH tests can be obtained at once. -/
class PBHAPI [Tracks] [Stage] : Prop where
  exists_pbh {e : Cal.Env} : (∃ s, Rendered e false s) →
    ∃ (n : ℕ) (b : Scope e n), b.OK ∧ b.PBH

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
