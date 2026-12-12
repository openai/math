module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit

/-!
# Propagation: probe interface
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes

/-- All main nodes (up to target degree and within height budget)
reach the seed depth. -/
def Setup.Seeded {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    (s : Setup p V n (ZMod q)) (d : Depth q E) : Prop :=
  ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k →
    ∀ j, d.Has (d.ι (x j)) (p.seedDep i)

/-- Outputs of probe propagation used in secant saturation. -/
structure ProbePropagation : Prop where
  /-- Full precision for the scrambled input, horizontally dilated.
  Corresponds to (t:bbase). -/
  base {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → ∀ {X : ℝ → ℝ}, (∀ t u, X t - X u ≤ p.B ^ 4 * |t - u|) →
    (∀ j, d.Has (d.ι (s.Y j)) (fun P => p.c * X (P 0))) →
    ∀ j, d.Has (d.ι (s.b j)) (fun P => p.c * p.k * X (P 0 / p.k))
  /-- Propagate convex depth to all main nodes.
  Corresponds to the probe part of (t:prop), applied as in (t:good). -/
  seed {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → (∀ j, d.Has (d.ι (s.Y j)) p.seedBase) → s.Seeded d

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
