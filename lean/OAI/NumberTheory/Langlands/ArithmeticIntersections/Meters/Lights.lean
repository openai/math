module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
public import OAI.NumberTheory.Langlands.Digit.WideMotion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-! # Light on demand -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Jensen Filter Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

open ProbabilityTheory

structure Lamp (S : Study Gr) (V : Set (BLine Gr)) (w : ℝ) where
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  T : LMS C
  pure : T.Pure
  convolution : T.Convolution
  meter : PosModel p T
  valid : meter.Valid w
  g : Rack.Gens T Gr
  renders : meter.Renders S V g
  joint : On T V g
  gaussian (D : ALab finiteKit) [PPower p D] {U W} :
    PosModel.Positive U → PosModel.Positive W →
    displacement (meter.read D U) (meter.read D W) =
      gaussianReal 0 (dist (meter.read D U) (meter.read D W)^2).toNNReal

attribute [instance] Lamp.tensor Lamp.rows

def Lights (S : Study Gr) (V : Set (BLine Gr)) : Prop :=
  ∀ w : ℝ, 0 < w → Nonempty (Lamp S V w)

class LightsAPI : Prop where
  quiet {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V} (hL : Lights S V) (ho : IsOpen V)
    (hs : V ⊆ S.region) {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
    [∀ i, PPower p (L i)] {s : Scale} (hr : s.FiniteRate L)
    {U : _ → OShell p L} (hU : WideMovesOn s S V U) :
    Quiet s V U
  still {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V} (hL : Lights S V) (ho : IsOpen V)
    (hs : V ⊆ S.region) {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
    [∀ i, PPower p (L i)] {s : Scale} (hr : s.FiniteRate L)
    {U : _ → OShell p L} (hU : BranchMovesOn s S V U) :
    ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, (s.geom p L).dSq (U y) (U z) ≤ 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
