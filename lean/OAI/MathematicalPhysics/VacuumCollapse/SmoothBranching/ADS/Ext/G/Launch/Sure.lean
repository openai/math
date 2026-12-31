module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDress

/-!
# Widths for launching

The reflecting proof, ADS gend. Here the widths and symmetries
common to several different metrics and perturbations. We need
them only in a slightly reduced shell.

* `central z` is a single spacetime metric at dial `z`.
* `Sure` is a condition on a single spacetime field.
* `CompactHol` ensures the widths needed for optical normalization:
  a fairly generous time width and freedom to rotate as well as to
  use the basic spatial width, which is taken from the pilot.

The pitch exponent used here is the same as in `Pulse.pitch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]

/-- Stamp with base point zero in the phase torus. -/
def central (z : Dial) : KV 4 → KMat 4 4 :=
  Lab.stamp Dress.speed.ν (Dress.g z) 0

/-- Screen radius with a buffer. -/
def edge (u : K) : K :=
  mon (s 800) * (3 + u * mon Beacon.pilot.width) / 2

/-- Shell through the wall. -/
def shell6 : Set (KV 4) :=
  Lab.shell (edge 6) 1

/-- Inner portion (normalized spatial radius ≤6). -/
def bowl : Set (KV 4) :=
  Lab.shell (edge 7) (3 * mon (s 800))

/-- Rotate about the pivot axis. -/
def rollLens (φ : K) (v : KV 3) : KV 3 :=
  Lens.tri *ᵥ ksp (AxK.rot φ (ktx 0 (Lens.triᵀ *ᵥ v)))

/-- Compact patches. -/
def pose (x : KV 4) (a : K × K × KV 3) : KV 4 :=
  ktx (x 0 + a.1) (rollLens a.2.1 (ksp x) + mon (s 800) • a.2.2)

def poseSet : Set (K × K × KV 3) :=
  {a | High ((s 800 : ℝ) - s 470) a.1 ∧ High 2 a.2.1 ∧ High Beacon.pilot.width a.2.2}

/-- Analyticity on compact patches. -/
def CompactHol {A : Type} [Arcs A] (f : KV 4 → A) : Prop :=
  ∀ x ∈ bowl, Hol (fun a => f (pose x a)) poseSet

def loop : K := Dress.D * K.pi

/-- Periodicity on a shell. -/
def RepeatsOn {A : Type} (f : KV 4 → A) (U : Set (KV 4)) : Prop :=
  ∀ t x, ktx t x ∈ U → ∀ j, IntK j → f (ktx (t + loop * j) x) = f (ktx t x)

/-- Symmetries and widths required of a metric or perturbation. -/
structure Sure (g : KV 4 → KMat 4 4) : Prop where
  symm : ∀ x ∈ shell6, (g x).IsSymm
  invt : ∀ t x, ktx t x ∈ shell6 →
    g (ktx t (-x)) = Lab.mirDisk * g (ktx t x) * Lab.mirDisk
  repeats : RepeatsOn g shell6
  regular : RegularZ (s 840) g shell6
  bowl : CompactHol g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
