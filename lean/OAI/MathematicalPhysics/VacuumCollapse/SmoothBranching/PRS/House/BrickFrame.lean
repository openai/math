module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Base

/-!
# Auxiliary actuators for the launch solver

In building the laser route for PRS, the launch solve uses reduced waves,
a gauge-error unknown, and a temporary actuator (added into the gauge
stress operator). Damping by this last device is only for an auxiliary
equation: divergence of the gauge stress, acting on the gauge error.
In particular the actuator does **not** need to preserve the physical
excitation spectrum.

This file is the low interface to those actuators. A `Box` simply holds the
operator and a buffer size. `Playing` describes some useful support,
smoothness, echo, and sensing behavior. Both input and output are in
radius-normalized Cartesian variables. Larger buffers allow more freedom
in vertex placement. The actuators used for the proof will be made by
spacing a finite bank of sensors and senders in time.

`brim` and `tube` are two other placement conventions:

* Boundary sphere in each outward chamber: can be used as through-seam.
  The nominal seam (radius .125) can be viewed from either chamber.
* Tube along the two chamber axes, restricted to times interior to a period,
  repeated on the cover. The central regions of the wave vertices can be
  packed here. Both hearing and sending stay off this tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Set MeasureTheory
open Render (VField gravLin)
open scoped ContDiff

def brim (b : Bool) (r : ℝ) : Set (V 4) :=
  putAt b '' {y | rad (sp y) = r}

def tube (p : ℕ) (δ : ℝ) : Set (V 4) :=
  {x | ∃ b y, ∃ n : ℤ, putAt b y = x ∧ rad (sp y) ≤ δ ∧
    y 0 - n * shift p ∈ Icc 0.01 (shift p - 0.01)}

/--
Possible actuator. Linear even on raw fields (taking advantage of the
freedom to extend each sensor; only readings on continuous input matter).
-/
structure Box where
  δ : ℝ
  act : VField →ₗ[ℝ] Fabric

namespace Box

variable (B : Box)

instance : Inhabited Box := ⟨⟨0, 0⟩⟩

/-- Gauge stress including actuator. -/
def addCut (d : VField) (g : Fabric) (c : VField) : Fabric :=
  cut d g c + B.act c

def addBand (d : VField) (g h : Fabric) : Fabric :=
  gravLin g h + B.addCut d g (lin d g h)

theorem addBand_eq (d : VField) (g h : Fabric) :
    B.addBand d g h = band d g h + B.act (lin d g h) :=
  (add_assoc _ _ _).symm

/-- Region in which input needs to be known; also contains support of output. -/
def footprint (b : Bool) : Set (V 4) :=
  putAt b '' {y | rad (sp y) ∈ Icc (2 * B.δ) 0.115}

def Tester (p : ℕ) (τ : VField) : Prop :=
  ContDiff ℝ ∞ τ ∧ Function.support τ ⊆
    {y | y 0 ∈ Icc 0 (shift p) ∧ rad (sp y) ∈ Icc (2 * B.δ) 0.115}

def sample (p : ℕ) (τ c : VField) (b : Bool) (m : ℤ) : ℝ :=
  ∫ y, τ y ⬝ᵥ c (putAt b (y + tx (m * shift p) 0))

/-- Sensor characterization (by testing, not specifying actual action).
Bounds for all period slabs imply smooth bounds on the cover. -/
def Senses (p : ℕ) : Prop :=
  ∃ tests : Set VField, tests.Finite ∧ (∀ τ ∈ tests, B.Tester p τ) ∧
    ∀ k, ∃ C : ℝ, 0 < C ∧
      ∀ c, (∀ b, ContinuousOn c (B.footprint b)) → ∀ A, 0 ≤ A →
        (∀ τ ∈ tests, ∀ b m, |sample p τ c b m| ≤ A) → cdGauge k (B.act c) (C * A)

structure Playing (p : ℕ) : Prop where
  pos : 0 < B.δ
  small : B.δ ≤ 0.001
  recent (c : VField) : recenter p (B.act c) = B.act (recenter p c)
  supp (c : VField) : Function.support (B.act c) ⊆ ⋃ b, B.footprint b
  silent (c : VField) : EqOn (B.act c) 0 (tube p B.δ)
  mute {b : Bool} {c : VField} : EqOn c 0 (B.footprint b) → EqOn (B.act c) 0 (zone b 0.130)
  region {b : Bool} {r : ℝ} {c : VField} :
    r ∈ Icc 0.115 0.130 → Function.support c ⊆ zone b r →
      Function.support (B.act c) ⊆ zone b r
  smooth (c : VField) : IsCd ∞ (B.act c)
  senses : B.Senses p
  price (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ c, (∀ b, ContinuousOn c (B.footprint b)) → ∀ A, 0 ≤ A →
      (∀ b, ∀ x ∈ B.footprint b, ‖c x‖ ≤ A) → cdGauge k (B.act c) (C * A)

namespace Playing

variable {B} {p : ℕ}

theorem echo (h : B.Playing p) {c : VField} (hc : Echo p c) : Echo p (B.act c) := by
  have he : recenter p c = c := funext hc
  exact congrFun (show recenter p (B.act c) = B.act c by rw [h.recent, he])

theorem twists (h : B.Playing p) {z : Circle} {c : Fin 2 → VField} (hc : Twists p z c) :
    Twists p z (fun i => B.act (c i)) := by
  intro i
  rw [h.recent, hc i, cscale_apply, cscale_apply, map_sum]
  simp only [map_smul]

theorem congr (h : B.Playing p) {b : Bool} {c c' : VField}
    (hc : EqOn c c' (B.footprint b)) :
    EqOn (B.act c) (B.act c') (zone b 0.130) := by
  have hx : EqOn (B.act (c - c')) 0 (zone b 0.130) :=
    h.mute fun _ hy => sub_eq_zero.mpr (hc hy)
  rw [map_sub] at hx
  exact fun _ hy => sub_eq_zero.mp (hx hy)

end Playing
end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
