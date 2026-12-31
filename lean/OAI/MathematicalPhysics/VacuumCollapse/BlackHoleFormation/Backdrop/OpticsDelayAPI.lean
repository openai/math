module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere

/-!
# Red-shift delay

Interface for the optics, clocks, and physical identification proofs.

The red-shift clock is `K` (an integral of the instantaneous surface
gravity, not the final surface gravity). Thus a signal starting at
small positive `gap` requires a `K`-delay at least
`-log gap + O(1)` before reception at scri. Conversely any target
after that delay plus a fixed constant is accessible.

The angular estimate is useful to identify which part of a late-time
model horizon one sees after this delay. We construct a particular
moving frame, following the generators of the null graph. In this
frame the squared angular displacement of a signal is also controlled
by the initial gap times `exp (ΔK)`. Angular momentum gives a latitude
approximately preserved by the frame; here we estimate with the
**unnormalized** reference spin vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Kerr Set Filter

/-- Angular generator field. -/
def turns (d : Backdrop) (y : ℝ × V 3) : V 3 :=
  d.h.turn d.g (d.h.pt y.1 y.2)

/-- Moving frame on the unit sphere, from time 0. -/
def D (d : Backdrop) (t : ℝ) (n : V 3) : V 3 := SphereField.φ d.turns (t,n)

/-- Generator with angle `n` at time 0. -/
def generator (d : Backdrop) (n : V 3) (t : ℝ) : V 4 :=
  d.h.pt t (d.D t n)

@[simp] lemma generator_time (d : Backdrop) (n : V 3) (t : ℝ) : d.generator n t 0 = t :=
  rfl

structure Delay (d : Backdrop) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  K_zero : d.K 0 = 0
  increment {s t : ℝ} : s ≤ t → d.K t - d.K s ∈ Icc ((t-s) / 8) (t-s)
  late {s t : ℝ} : 0 ≤ s → s ≤ t →
    |d.K t - d.K s - Model.kappa d.m.final * (t-s)| ≤ L * (t-s) * decay s
  inside {P Q} : d.cyl.Causal P Q → d.h.gap P ≤ 0 →
    d.h.gap Q ≤ Real.exp ((Q 0 - P 0) / L) * d.h.gap P
  strict {P Q} : d.cyl.Chron P Q → d.h.gap P ≤ 0 → d.h.gap Q < 0
  outside {P Q} : d.cyl.Causal P Q → 0 ≤ d.h.gap P →
    d.h.gap Q ≤ L * Real.exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P
  sharp {P Q} : P ∈ d.cyl.dom → Q ∈ d.cyl.dom → 1/100 ≤ x P → 0 < d.h.gap P →
    d.K (P 0) - Real.log (d.h.gap P) + L ≤ d.K (Q 0) →
    d.cyl.Chron P Q
  access {P} : P ∈ d.cyl.dom → 0 < x P → 0 < d.h.gap P →
    ∃ T, ∀ Q ∈ d.cyl.dom, T ≤ Q 0 → d.cyl.Chron P Q
  D_zero (n) : d.D 0 n = n
  bij_D {t : ℝ} : 0 ≤ t → BijOn (d.D t) {n | rad n = 1} {n | rad n = 1}
  causalOn_generator {n} : rad n = 1 →
    d.cyl.lor.CausalOn (d.generator n) (Ici 0)
  causal_generator {n m s t} : rad n = 1 → rad m = 1 → 0 ≤ s →
    (d.cyl.Causal (d.generator n s) (d.generator m t) ↔ n = m ∧ s ≤ t)
  angular {P Q n} : d.cyl.Causal P Q → 0 ≤ d.h.gap Q → rad n = 1 →
    rad (ang Q - d.D (Q 0) n)^2 ≤
      L * (rad (ang P - d.D (P 0) n)^2 + Real.exp (d.K (Q 0) - d.K (P 0)) * d.h.gap P)
  latitude {t n} : 0 ≤ t → rad n = 1 →
    |Model.spin d.p ⬝ᵥ (d.D t n - n)| ≤ L * d.ε

class DelayAPI : Prop where
  delay : ∃ L : ℝ, ∀ᶠ d in general, d.Delay L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
