module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Spot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import Mathlib.Data.EReal.Operations

/-!
# Interface: calculus of evaluation depths

Paper 2 fc:stack:prefix and fc:stack:reduced.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter Topology

namespace Place.Eval

structure DepthRules {R : Arith} {v : Place R} (e : v.Eval) : Prop where
  /-- Attainment. -/
  le_depth {A B f t} : (t : ℝ) ≤ e.depth A B f ↔ e.Depth A B f t
  strict_iff {A B f} : e.Strict A B f ↔ 0 ≤ e.depth A B f
  depth_rat {A B f} : e.depth A B f ≠ ⊥ → A.Rat B f
  /-- Positive depth iff zero window rank. -/
  q_eq_zero {A B f t} : e.Strict A B f → 0 < t →
    (e.q A B f t = 0 ↔ t ≤ e.depth A B f)
  /-- Pole test: trace of obstruction constant. -/
  pole {A B f} {t : ℝ} : A.Rat B f → 0 ≤ t →
    (-↑t ≤ e.depth A B f ↔ e.Done (A.domain B f).quot t)

  depth_zero (A B) : e.depth A B 0 = ⊤
  strict_integral {A B f} : A.Integral B f → e.Strict A B f
  depth_add (A B f g) : min (e.depth A B f) (e.depth A B g) ≤ e.depth A B (f+g)
  depth_neg (A B f) : e.depth A B (-f) = e.depth A B f
  depth_seq (A B C f g) : e.depth A B f + e.depth B C g ≤ e.depth A C (f ≫ₐ g)
  depth_shift_source (A B f t) :
    e.depth (A.shift v t) B f = e.depth A B f + (-↑t)
  depth_shift_target (A B f t) :
    e.depth A (B.shift v t) f = e.depth A B f + ↑t
  depth_wr {A B f} {C : R.Bundle} : A.Rat B f → 0 < C.rank →
    e.depth (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) = e.depth A B f

  q_nonneg (A B f s) : 0 ≤ e.q A B f s
  q_mono (A B f) : Monotone (e.q A B f)
  q_continuous (A B f) : Continuous (e.q A B f)
  q_le {A B f} : e.Strict A B f → ∀ s, e.q A B f s ≤ (Langlands.len R.G).rk f
  q_aid (A s) : e.q A A (aid _) s = A.rank
  q_map (A B) (f : Mor A.obj B.obj) :
    e.q A B (A.map B f) = e.reducedRank f.range
  q_add {A B f g} : e.Strict A B f → e.Strict A B g →
    ∀ s, e.q A B (f+g) s ≤ e.q A B f s + e.q A B g s
  q_seq {A B C f g} : e.Strict A B f → e.Strict B C g →
    ∀ s, e.q A C (f ≫ₐ g) s ≤ min (e.q A B f s) (e.q B C g s)
  q_wr {A B f} : e.Strict A B f → ∀ (C : R.Bundle) s,
    e.q (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) s = e.q A B f s * C.rank
  q_shift {A B f} : e.Strict A B f → ∀ t,
    e.q (A.shift v t) (B.shift v t) f = e.q A B f
  /-- Translating target by positive t delays window images. -/
  q_shift_target {A B f s t} : e.Strict A B f → 0 ≤ s → 0 ≤ t →
    e.q A (B.shift v t) f (s + t) * (s + t) = e.q A B f s * s

  closed_strict {A B f} (g : ℕ → Mor A.gen B.gen) :
    (∀ n, e.Strict A B (g n)) → A.Rat B f →
    Tendsto (fun n => (Langlands.len R.G).rk (g n - f)) atTop (𝓝 0) → e.Strict A B f

structure SpotRules {R : Arith} {v : Place R} (e : v.Eval) : Prop extends e.DepthRules where
  depth_tensor {A B C D f g} : e.depth A B f ≠ ⊥ → e.depth C D g ≠ ⊥ →
    e.depth (A.tensor C) (B.tensor D) (f ⊗ₐ g) = e.depth A B f + e.depth C D g
  q_tensor {A B C D f g s t} : e.Strict A B f → e.Strict C D g → 0 < s → 0 < t →
    e.q A B f s * e.q C D g t ≤ e.q (A.tensor C) (B.tensor D) (f ⊗ₐ g) (s+t)
  q0_tensor {A B C D f g} : e.Strict A B f → e.Strict C D g →
    e.q (A.tensor C) (B.tensor D) (f ⊗ₐ g) 0 = e.q A B f 0 * e.q C D g 0

end Place.Eval

class Spot (R : Arith) : Prop where
  spot {v : Place R} (e : v.Eval) : e.SpotRules

namespace Place.Eval
export Spot (spot)
end Place.Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
