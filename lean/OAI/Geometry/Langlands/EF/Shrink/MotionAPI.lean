module

public import OAI.Geometry.Langlands.EF.Shrink.Bank
public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Script
public import OAI.Geometry.Langlands.EF.Precision

/-!
# EF Shrink: stage realization interface

A local step, approximating payload tensor semantics and preserving energy boxes.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Estimate Filter

variable {s : Scale} {d d' u u' p : ℕ}

/-- Good state with respect to a box. -/
def Schema.Good (S : Schema s d u) (src : Box) (A U : ℝ) (x : S.State p) : Prop :=
  src.Good A U (S.widths x.1.2 x.2)

namespace Motion

/-- Move semantics from one box to another. -/
structure Sound
    (S : Schema s d u) (S' : Schema s d' u') (p : ℕ)
    (src tgt : Box) (A U : ℝ) (c : ℕ)
    (op : Planner.Op (S.bank p) (S'.bank p)) : Prop where
  noise (z x) : S.Good src A U x →
    Noise (((c + 2) * s.e : ℕ) : ℤ) (S.eval z x - op (S'.eval z) x)
  congr (f g x) : S.Good src A U x →
    (∀ y, S'.Good tgt A U y → f y = g y) → op f x = op g x

variable {src tgt : Box}

/-- Realize one stage. `K` controls the growth in the internal complexity
parameters; fixed before all scale parameters. The stage consumes `k` bits,
leaving `u` intact. -/
def Realizes (s : Scale) (st : Stage d d' src tgt) (K c m : ℕ) : Prop :=
  ∀ (A U : ℝ), 0 < A → s.t ≤ U →
    (s.e : ℝ) / 2^(m+4) ≤ A*U → A*U ≤ (s.e : ℝ)^2 →
    ∀ p u v : ℕ, u ≤ s.b → s.b ≤ v → K * v ≤ s.b^2 →
      ∀ S : Schema s d (u + st.k), S.Fits v →
        ∃ S' : Schema s d' u, S'.Fits (K * v) ∧
          ∃ op, Planner.Script (S.bank p) (S'.bank p) 2 op ∧
            Sound S S' p src tgt A U c op

/-- Stage realization at all sufficiently large scales. -/
def Claim : Prop :=
  ∀ {d d' : ℕ} {src tgt : Box} (st : Stage d d' src tgt),
    ∃ K : ℕ, 1 ≤ K ∧ ∀ L, 100 ≤ L → ∀ c m, ∀ᶠ n in atTop, Realizes ⟨L, n⟩ st K c m

end Motion

end OAI.Geometry.Langlands.EF.Shrink
