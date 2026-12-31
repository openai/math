module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Local grade span and gate rigidity

This file specifies the local knot lemma used for rank (Md4–5)
and the quantitative readout used at a logic gate (Hb6.2, Cc3).
We work directly with the readings and auxiliary knobs in `Hb.Readings`.

Grade span is posed dually. An annihilator on the rows is already assumed
to vanish purely above a given grade; the tests force it to vanish purely
at that grade too. Here:

* the socket phase tests are single pure powers, constant along the ray
  tangent, and paired with quotient knob variation at writes;
* the metric tests are harmonic plane waves (transverse-traceless, in a
  unit frame) in any open angular aperture, paired with coordinate knob
  variation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot

set_option autoImplicit false
noncomputable section

open Filter Set Matrix Code
open scoped Topology Matrix.Norms.Elementwise

abbrev Weights (j : Job) := (j.rows → ℝ) →ₗ[ℝ] ℝ

/-- Only sees rows whose grade satisfies `P`. -/
def Blind (j : Job) (L : Weights j) (P : ℕ → Prop) : Prop :=
  ∀ y : j.rows → ℝ, (∀ r : j.rows, P (r.1.grade j.d) → y r = 0) → L y = 0

def test (j : Job) (L : Weights j) (s : Sample) : ℝ :=
  L (fun r => s.eval j.d 0 r.1)

/-- Restrict a reading to logic metric rows at one gate only. -/
def metricPart (b : Gate) (X : Row → ℝ) (r : Row) : ℝ :=
  match r with
  | .metric g _ _ _ => if g = b then X r else 0
  | _ => 0

def metricTest (j : Job) (L : Weights j) (b : Gate) (s : Sample) : ℝ :=
  L (fun r => metricPart b (s.eval j.d 0) r.1)

def KnobTest (j : Job) (L : Weights j) (s : Sample) (useKnob : Knob → Prop) : Prop :=
  ∀ dz : Knob → ℝ, (∀ a, dz a ≠ 0 → a ∈ j.knobs ∧ useKnob a) →
    HasDerivAt (fun t : ℝ => test j L {s with z := s.z + t • dz}) 0 0

/-- Phase tests. On links both sockets are needed only in degree zero. -/
def SocketTest (j : Job) (L : Weights j) (s : Sample) (k : ℕ) : Prop :=
  ∀ x ∈ j.c.sockets, (∀ e, x = .link e .stable → k = 0) →
    let y := s.event x.cord
    ∀ r : V 4, r ⬝ᵥ Bichar.tang (s.g y) (sp (grad (s.U x) y)) = 0 →
    test j L {s with U := s.U + Pi.single x (fun z => (r ⬝ᵥ (z - y)) ^ k)} = 0

def plane (w : V 3) (H E : Mat 4 4) (y : V 4) (k : ℕ) (z : V 4) : Mat 4 4 :=
  (tx 1 (-w) ⬝ᵥ (E⁻¹ *ᵥ (z - y))) ^ k • pull H E⁻¹

/-- Plane metric tests in some open beam aperture at each logic gate. -/
def PlaneTest (j : Job) (L : Weights j) (s : Sample) (k : ℕ) : Prop :=
  ∀ b ∈ j.c.emitters,
    let E := (s.scale b)⁻¹ • s.frame b
    ∃ w₀ : V 3, rad w₀ = 1 ∧ ∀ᶠ w : V 3 in 𝓝 w₀, rad w = 1 →
    ∀ H : Mat 4 4, H.IsSymm → (∀ i, H i 0 = 0) → H *ᵥ tx 0 w = 0 → H.trace = 0 →
    metricTest j L b {s with g := s.g + plane w H E (s.gate b) k} = 0

/-- Accuracy of the metric, all phases, and one phase relation at a logic
gate. The metric and individual phase statements are in the Hb chart; the
phase relation is in absolute coordinates. -/
structure Accurate (j : Job) (b : Gate) (r : Option (Fin 4) → ℝ)
    (s : Sample) (δ : ℝ) : Prop where
  flat : ∀ n ≤ j.d.J,
    ‖iteratedFDeriv ℝ n (fun y => s.metric j.d b y - eta 4) 0‖ ≤ δ
  phase : ∀ i, ∀ n ≤ j.d.J,
    ‖iteratedFDeriv ℝ n (s.phaseError j.d (.mk b i)) 0‖ ≤ δ
  combo : ∀ n ≤ j.d.J,
    ‖iteratedFDeriv ℝ n (fun y => ∑ i, r i * s.U (.arm (.mk b i)) y) (s.gate b)‖ ≤ δ

class API : Prop where
  phase {j : Job} {s : Sample} {L : Weights j} {k : ℕ} :
    j.Good → s.Regular j → s.ZeroRows j 0 → k ≤ j.depth →
    Blind j L (· ≤ j.d.J + 1 + 2*k) →
    SocketTest j L s k →
    KnobTest j L s (fun a => ∃ b m, a = .quotient b m) →
    Blind j L (· < j.d.J + 1 + 2*k)
  metric {j : Job} {s : Sample} {L : Weights j} {k : ℕ} :
    j.Good → s.Regular j → s.ZeroRows j 0 → j.tier = .top → 1 ≤ k → k ≤ j.d.J →
    Blind j L (· ≤ k) →
    (2 ≤ k → PlaneTest j L s k) →
    KnobTest j L s (fun a => ∃ b i m, a = .chart b i m) →
    Blind j L (· < k)
  /-- Uniform Ricci-to-gate error. In particular for Ricci-flat input,
  we get full order agreement with the target phase jets. -/
  logic {j : Job} {b : Gate} {r : Option (Fin 4) → ℝ} :
    j.Good → j.tier = .top → b ∈ j.c.emitters → ∑ i, r i • j.d.phase b i = 0 →
    ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ s : Sample, ∀ tilt, ∀ δ ∈ Icc 0 ε, s.Regular j → s.ZeroRows j tilt →
      ‖s.frame b‖ ≤ B → ‖(s.frame b)⁻¹‖ ≤ B → |s.z (.special b)| ≤ B →
      (∀ i m, Knob.chart b i m ∈ j.knobs → |s.z (.chart b i m)| ≤ B) →
      (∀ n ≤ j.d.J - 2,
        ‖iteratedFDeriv ℝ n (Coord.ricci (physical s.g)) (s.gate b)‖ ≤ δ) →
      Accurate j b r s (C*δ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot
