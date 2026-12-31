module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage

/-!
# The nominal linear stress operator

For the secular channel in axial reduction (ADS dann, F D8–9).
Two variations here must be distinguished:

* `libra`: before solving for oscillations;
* `force ... 0`: after solving and retaining.

In the core sector they are the same, in fact projecting to core
even after the full re-solve gives this law. The distinction matters
on the resonant rays.

This file gives the linear scale contract (including solvability
modulo the pure-wave axis tests).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Kiln
open ZoomCalc
open Place

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]
variable {b : Book} (o : Office b)

abbrev Igloo (j : ℕ) : Packet b.page → Prop := Cabin o (.wage j true)
abbrev Iceberg (j : ℕ) : Packet b.page → Prop := Packet.Met (o.hearth (.wage j true))

/-- Additional support at a choke. -/
def Snowline (j : ℕ) (f : Packet b.page) : Prop :=
  ∀ ⦃a z⦄, f a z ≠ 0 → Age.Choke o.a j z.2

/-- Oscillating metric derivative at nominal retained data; the coupled
stress derivative is `force`. -/
abbrev shake (f : Packet b.page) : Packet b.page :=
  (mold o.rig (.mac none) 0 (fun _ : Unit => f) Finset.univ).y

/-- Retained linear stress laws at a particular wage.

In the tests `lzero_*` for general data, cabin membership of both solved
derivatives is assumed (in applications follows from nonlinear cabin
preservation). -/
structure Scales (j : ℕ) : Prop where
  zero : libra o.rig 0 = 0
  add {f g} : Igloo o j f → Igloo o j g →
    libra o.rig (f + g) = libra o.rig f + libra o.rig g
  sub {f g} : Igloo o j f → Igloo o j g →
    libra o.rig (f - g) = libra o.rig f - libra o.rig g
  smul (c : KC) {f} : Igloo o j f →
    libra o.rig (c • f) = c • libra o.rig f
  price {f q} : Igloo o j f → Price q f → Price (q - b.tiny) (libra o.rig f)
  lifts {X R : Type} [Reps X R] [Tabular X] {f : X → Packet b.page} :
    (∀ x, Igloo o j (f x)) → LiftsPacket f → LiftsPacket (fun x => libra o.rig (f x))
  packetSum {X R : Type} [Reps X R] [Tabular X] {f : X → Packet b.page} :
    (∀ x, Igloo o j (f x)) → LiftsPacket f →
      libra o.rig (packetSum f) = packetSum (fun x => libra o.rig (f x))
  div_zero : divNom o.rig 0 = 0
  div_add {f g} : Igloo o j f → Igloo o j g →
    divNom o.rig (f + g) = divNom o.rig f + divNom o.rig g
  div_sub {f g} : Igloo o j f → Igloo o j g →
    divNom o.rig (f - g) = divNom o.rig f - divNom o.rig g
  div_smul (c : KC) {f} : Igloo o j f →
    divNom o.rig (c • f) = c • divNom o.rig f
  bianchi {f} : Igloo o j f → divNom o.rig (libra o.rig f) = 0
  core {f} : Igloo o j f → keep .core f = f →
    keep .core (libra o.rig f) = libra o.rig f
  snow {f} : Igloo o j f → Snowline o j f → Snowline o j (libra o.rig f)

  /-- Solve for a pure oscillating correction modulo the tests: the
  residual has no pure-mode tested readings. -/
  solve {f q} : Igloo o j f → keep .core f = f → off o f = f → Snowline o j f →
    companion f = f → center f = 0 → Price q f →
    ∃ c, Igloo o j c ∧ keep .core c = c ∧ off o c = c ∧ Snowline o j c ∧
      companion c = c ∧ center c = 0 ∧ Iceberg o j c ∧ Price (q - b.tiny) c ∧
      o.Free (libra o.rig c - f)

  /-- Linear stress is computed at the total variation, including
  the oscillation derivative. -/
  lin {f} : Igloo o j f → Iceberg o j f →
    force o.rig 0 f = libra o.rig (center f + shake o f)
  lzero_center {f} : Igloo o j f → Iceberg o j f → Igloo o j (shake o f) →
    center (force o.rig 0 f) = libra o.rig (center f)
  lzero_core {f} : Igloo o j f → Iceberg o j f →
    Igloo o j (shake o f) → Igloo o j (force o.rig 0 f) →
    keep .core (force o.rig 0 f) = libra o.rig (keep .core f)
  lzero_off {f} : Igloo o j f → Iceberg o j f → off o f = f →
    Igloo o j (shake o f) → Igloo o j (force o.rig 0 f) →
    off o (pay o (force o.rig 0 f)) = pay o (force o.rig 0 f)

  force {f} : Igloo o j f → keep .core f = f → Iceberg o j f →
    force o.rig 0 f = libra o.rig f
  off {f} : Igloo o j f → keep .core f = f → off o f = f →
    off o (libra o.rig f) = libra o.rig f
  center {f} : Igloo o j f → libra o.rig (center f) = center (libra o.rig f)
  companion {f} : Igloo o j f → libra o.rig (companion f) = companion (libra o.rig f)
  libra {f} : Igloo o j f → Igloo o j (libra o.rig f)

end Kiln
end
namespace Office
open ZoomCalc Place Kiln

/-! ## The pure-mode tests are linear -/

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {f g : Packet b.page}

theorem Free.zero : o.Free 0 := by
  intro _ _ _ _ w _ _ _
  rw [Pi.zero_apply, Clock.mode_zero, Pi.zero_apply, w.lin_tested.map_zero]
  rfl

theorem Free.add (h : o.Free f) (g' : o.Free g) : o.Free (f+g) := by
  intro a k hk hp w hw z hz
  rw [Pi.add_apply, Clock.mode_add, Pi.add_apply, w.lin_tested.map_add, Pi.add_apply,
    h a hk hp hw hz, g' a hk hp hw hz, add_zero]

theorem Free.sub (h : o.Free f) (g' : o.Free g) : o.Free (f-g) := by
  intro a k hk hp w hw z hz
  rw [Pi.sub_apply, Clock.mode_sub, Pi.sub_apply, w.lin_tested.map_sub, Pi.sub_apply,
    h a hk hp hw hz, g' a hk hp hw hz, sub_self]

theorem Free.smul (h : o.Free f) (c : KC) : o.Free (c • f) := by
  intro a k hk hp w hw z hz
  rw [Pi.smul_apply, Clock.mode_smul, Pi.smul_apply, w.lin_tested.map_smul, Pi.smul_apply,
    h a hk hp hw hz, smul_zero]

theorem Free.center [FourierTheory] (f : Packet b.page) : o.Free (center f) := by
  intro a k hk hp w _ _ _
  have e : Clock.mode (Kiln.center f a) k = 0 := by
    funext x
    exact (fourierCoeffZ_const (Clock.mean (f a) x) hk.int).trans (ite_eq_right hp.2.2)
  rw [e, w.lin_tested.map_zero]
  rfl

end Office

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
