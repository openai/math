module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Narrow local devices: interface

This corresponds to the port implementation and
gain hypotheses of Hk4 / [V] I5.

Coordinates are (s,w), with **rescaled** duty time s (proper time = δs) and sky
graph coordinate w. `L y` denotes emission density for ds dw (Lebesgue) for
incident profile y. To get a density for proper time, divide by δ.
Strength parameter factor h⁴ not included.

We work with smooth real functions. Twisted solves will complexify.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra
open scoped ContDiff FastInstances

abbrev Desk := ℝ × V 2

abbrev Device := (Desk → ℝ) → Desk → ℝ

/-- Mixed sky derivative at center. -/
def mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 2 → E) : E :=
  iteratedFDeriv ℝ 2 f 0 (fun i => Pi.single i 1)

/-- Tame flat profile: internally smooth, jets estimated with budget losses. -/
structure Tame {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Budget) (f : Hy (X → E)) : Prop where
  cd : Ev (ContDiff ℝ ∞ f)
  jets (x : Hy X) : AllJetAt b 1 f x

namespace Device

def patch (r : ℝ) : Set Desk := {z | |z.1| ≤ 1 ∧ ‖z.2‖ ≤ r}

/-- Continuous linear device on smooth inputs, local in duty time.
`r` is sky cap width; in graph coordinates we use the sup norm. -/
structure Nice (L : Device) (r : ℝ) : Prop where
  pos : 0 < r
  cd {y : Desk → ℝ} : ContDiff ℝ ∞ y → ContDiff ℝ ∞ (L y)
  support {y : Desk → ℝ} (hy : ContDiff ℝ ∞ y) : Function.support (L y) ⊆ patch r
  slice {y z : Desk → ℝ} (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (s : ℝ) (h : ∀ w, ‖w‖ ≤ r → y (s, w) = z (s, w)) (p : V 2) :
    L y (s, p) = L z (s, p)
  add {y z : Desk → ℝ} (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    L (y + z) = L y + L z
  smul {y : Desk → ℝ} (hy : ContDiff ℝ ∞ y) (c : ℝ) : L (c • y) = c • L y
  cost (k : ℕ) : ∃ (m : ℕ) (C : ℝ), ∀ y : Desk → ℝ, ContDiff ℝ ∞ y →
    (∀ x, jnorm m y x ≤ 1) → ∀ x, jnorm k (L y) x ≤ C

structure Duty (c : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ c
  support : Function.support c ⊆ Set.Icc (-1) 1
  nonneg (s : ℝ) : 0 ≤ c s
  integral : ∫ s, c s = 1

/-- Weak angle limit of a device at each time. Uniform on profiles
bounded in C³ in angle. -/
def Collapses (L : Hy Device) (g : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ (s : Hy ℝ) (y : Hy (Desk → ℝ)) (f : Hy (V 2 → ℝ)),
    Ev (ContDiff ℝ ∞ y) → Ev (ContDiff ℝ ∞ f) →
    Ev (∀ w, jnorm 3 (fun p => y (s, p)) w ≤ 1) →
    Ev (∀ w, jnorm 3 f w ≤ 1) →
    (∫ p, L y (s, p) * f p) - g * c s * mixed (fun p => y (s, p)) * mixed f ≺ 1

/-- Device realizes bare gain `g` and width `r` with budget losses `b`. -/
structure Design (b : Budget) (L : Hy Device) (g : ℝ) (r : Hy ℝ) : Prop where
  nice : Ev (Nice L r)
  tiny : r ≺ 1
  tame {y : Hy (Desk → ℝ)} : Tame b y → Tame b (L y)
  collapse : ∃ c, Duty c ∧ Collapses L g c

end Device

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
