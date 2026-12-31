module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.Analysis.AsymptoticField.Sequence


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation.PotentialSynthesis

open Metric Analysis.AsymptoticField
open scoped FastVector

/-- The common exterior excursion, rotation about the third axis through
an angle proportional to the squared radius. -/
def twist (k : ℝ) (x : R3) : R3 :=
  ISynth.turn (unitVec 2) (k * ‖x‖ ^ 2) x

structure SpatialBound (G : Motion) (s : Set R3) (P : ℝ) : Prop where
  fwd (t : ℝ) (k : ℕ) (x) : x ∈ s → JetBoundAt k 2 P⁻¹ (fun y => G t y - y) x P
  bwd (t : ℝ) (k : ℕ) (x) : x ∈ s → JetBoundAt k 2 P⁻¹ (fun y => G.symm t y - y) x P

/-- Device for implementing incompressible motions. Its two outputs (reference and
control) depend on the input motion; the characteristic losses are uniform. -/
structure Device where
  L : ℝ
  ε : ℝ
  refMotion : Motion → Motion
  wave : Motion → ℝ → R3 → R3

structure Device.Input (r N : ℝ) (F : Motion) : Prop where
  move : F.IsMove
  supp : F.SupportedIn (ball 0 r)
  bound : F.Bound N

/-- The cost parameters in this internal predicate are
* r: input support radius
* W: workspace radius
* N: interior cost
* H: time cost (also H⁻¹ bounds the radial tracking error)
* L: loss, subpower
* ε: error, rapidly decaying
-/
structure Device.Spec (C : ℕ) (r W N H L ε : ℝ) (F G : Motion) (w : ℝ → R3 → R3) :
    Prop where
  move : G.IsMove
  supp : G.SupportedIn (ball 0 (8 * W))
  bound : G.Bound (L * H ^ C)
  score : IsScore G envelope (ball 0 (8 * W)) (BasicOn (ball 0 W)) (L * H ^ C) ε w
  endpoint : G 1 = F 1
  radial (t : ℝ) (x : R3) : |‖G t x‖ - ‖F t x‖| ≤ H⁻¹
  local_bound (X : ℝ) : N ≤ X → SpatialBound G (closedBall 0 X) (L * X ^ C)
  spatial : SpatialBound G univ (L * (max N W) ^ C)
  exterior (t : ℝ) :
    ∃ k : ℝ, |k| ≤ L ∧ ∀ x, 2 * r ≤ ‖x‖ → ‖x‖ ≤ W →
      dist (G t x) (twist k x) ≤ H⁻¹

structure Device.Good (D : Device) (C : ℕ) (r W N H : ℝ) : Prop where
  one_le : 1 ≤ D.L
  nonneg : 0 ≤ D.ε
  spec {F : Motion} (h : Input r N F) : Spec C r W N H D.L D.ε F (D.refMotion F) (D.wave F)
  affine {n : ℕ} (j : Fin n → Motion) (a : Fin n → ℝ)
      (h : ∀ k, Input r N (j k)) (ha : ∑ k, a k = 0) {d : ℝ}
      (hd : ∀ t x, ‖∑ k, a k • (j k).velocity t x‖ ≤ d) (t : ℝ) (x : R3) :
      ‖∑ k, a k • D.wave (j k) t x‖ ≤ D.L * H ^ C * d

/-- Quantitative synthesis with polynomial cost, exponent C.
Balances precision, workspace size and input budget, with a subpower loss `D.L`.

In the regime of this library the scale `n` (implicit in `[Scale]`, **not** our local
variable `N`) tends to infinity along a fixed ultrafilter. "Subpower", "polynomial" and
"rapid" (`O(n^{-m})` for every `m`) use that scale. -/
def Synthesis (C : ℕ) : Prop :=
  ∀ [Scale] (r W N H : RepresentativeSequence ℝ),
    (Ev i, 1 ≤ r i ∧ r i ≤ W i ∧ r i ≤ N i ∧ W i ≤ H i ∧ N i ≤ H i) →
    PolyGrowth H →
    ∃ D : RepresentativeSequence Device, ((fun i => (D i).L) ≼ 1) ∧ Rapid (fun i => (D i).ε) ∧
      Ev i, (D i).Good C (r i) (W i) (N i) (H i)

/-- Our common cost exponent. See `synthesis` in `HarmonicSynthesis.lean`. -/
@[no_expose] def synthExp : ℕ :=
  sInf {n : ℕ | Synthesis (n + 1)} + 1

theorem synthExp_pos : 0 < synthExp := Nat.succ_pos _

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
