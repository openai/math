module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core

/-!
# Forecasts

A leg forecast: transfer with bounded bandwidth, payable (in the
corresponding node kit) at the node score. Single forecast may use
many supply variables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Salon
open MvPolynomial (aeval)

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L]

structure Forecast (x : Snapshot c B τ L) (j : J) (P : Spool p c.s)
    (b : P.J → B) (n : ℕ) where
  X : Type
  [finite : Finite X]
  z : P.J → X → Signal p L
  weight : P.J → X → ℝ
  live : ∀ d i, (x.kit (b d)).Live (τ j) (z d i)
  supply : ∀ d i, Supply c 1 (x.kit (b d)) (0,τ j) (z d i) (weight d i)
  piece : P.J → (x.leg j).I → Post c.s (Poly p X)
  safe : ∀ d u, Post.Safe c.frame (piece d u) (weight d) ((x.leg j).score (b d) u)
  leads : ∀ l u, P.Leads n ((x.leg j).val l u)
    (fun d i k m => aeval (fun v => z d v l) (piece d u i k m))

attribute [instance] Forecast.finite

def Predicts (x : Snapshot c B τ L) (P : Spool p c.s) (b : P.J → B) (n : ℕ) : Prop :=
  ∀ j, Nonempty (x.Forecast j P b n)

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
