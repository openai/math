module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO

/-!
# E localization packet lemma (SB Ab1.3)

A localized signed direct radiation field can be realized, to suitable
accuracy in **stress**, using a fixed band of real energies. Here we
specify the energy amplitude only. Formulas are the product-chart
null-geodesic quadratures on a spherical shot, for positive energy on
the overlap (from E double horizon back toward I).

* Covector angular part unit; frame columns (angular direction,
  perpendicular, position).
* Energy `e = -P_s`; `P_x = -1/z` with z positive.
* Follow from x=0 forward in x: geodesic angle arc J,
  scale time increment I/2.
* Transport brightness from x=0 by multiplying amplitude by exp(I);
  physical stress additionally has factor R² (at s=0).
* Measure at given x proportional to dz/z = de/disc.

Estimates before taking the angular integral. Far weight chosen so
estimates also hold after radial gauge change near I. Past-end
smallness here only in continuous norm.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Packet

open Radial

structure IsFlow (γ : ℝ → SO → SO) : Prop where
  ang : ∀ t g i, (γ t g).val i 2 = Real.cos t * g.val i 2 + Real.sin t * g.val i 0
  dir : ∀ t g i, (γ t g).val i 0 = Real.cos t * g.val i 0 - Real.sin t * g.val i 2
  perp : ∀ t g i, (γ t g).val i 1 = g.val i 1

variable (G : Radial)

def P (e x : ℝ) : V 3 :=
  ![-e, -1 / plus (G.q x) e, 1]

def I (e x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, 2 / (disc (G.q y) e * plus (G.q y) e)

def J (e x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, 1 / disc (G.q y) e

def amplitude (γ : ℝ → SO → SO) (f : ℝ → SO → ℝ) (e x : ℝ) (g : SO) : ℝ :=
  Real.exp (I G e x) * f e (γ (-J G e x) g)

def W (B : Set ℝ) (γ : ℝ → SO → SO) (f : ℝ → SO → ℝ) (x : ℝ) (g : SO)
    (i j : Fin 3) : ℝ :=
  G.R x ^ 2 * ∫ e in B, P G e x i * P G e x j * amplitude G γ f e x g / disc (G.q x) e

structure Good (n : ℕ) (L : ℝ) (B : Set ℝ) (γ : ℝ → SO → SO) (A c : SO → ℝ) (C t : ℝ)
    (f : ℝ → SO → ℝ) : Prop where
  smooth : ∀ g, ContDiff ℝ ∞ (fun e => f e g)
  poly : ∀ e, APoly n (f e)
  van : ∀ e, e ∉ B → ∀ g, f e g = 0
  far : ∀ x ∈ Ico (t^19) L, ∀ g i j, (1+(G.q x ^2)⁻¹) * |W G B γ f x g i j| ≤ t^110
  near : ∀ x ∈ Icc 0 (t^19), ∀ g,
    let u := Real.exp (-x / t^20)
    let w := W G B γ f x g
    |w 1 1 - u * A g| ≤ t^5 ∧
    |w 1 2 - 4*t^10*u*c g| ≤ t^15 ∧
    |w 1 0 + 2*t^20*u*A g| ≤ t^25 ∧
    |w 2 2| ≤ C*t^20

end Packet

class EPacketAPI : Prop where
  exists_good {s : Shot} {δ ε b u v : ℝ} (hs : s.Double δ ε b 0)
    (hk : s.κ ≤ 1e-25) (hr : ContDiffAt ℝ 4 s.E.q 0) (hu : 0 < u) (huv : u < v)
    {γ : ℝ → SO → SO} (hγ : Packet.IsFlow γ)
    {n : ℕ} {A c : SO → ℝ} (hA : APoly n A) (hc : APoly n c) :
    ∃ C, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f,
      Packet.Good s.E n (s.Y-s.c) (Icc u v) γ A c C t f

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
