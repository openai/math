module

public import OAI.NumberTheory.Langlands.BTProb.Prob
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.PosReal
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# BT limit interface in probability units

This small API supports P7 passive ULs. The distance/shift/rank
unit divisor `D` lets us state the laws in original BT spaces.
Proved via `BT.Limit` and rescaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BTProb

open Filter
open scoped Topology

variable {I : Type} (u : UFrame I) (D : I → PosReal)
  (X : I → BTProb) (Y : BTProb)

/-- Sequence of points. -/
abbrev Seq := ∀ i, X i

variable {X}

/-- Norms eventually bounded in units D. -/
def Bounded (x : Seq X) : Prop := ∃ C : ℝ, ∀ᶠ i in u.f, dist (x i) 0 / D i ≤ C

/-- L²-tightness along the frame. -/
def Tame (x : Seq X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ ∀ᶠ i in u.f, tail₂ (x i) 0 (t * D i) / D i < ε

variable (X)

/-- BT scale-limit. `Rep` is weak representation, total on bounded
sequences, unique limit in the scale-limit, but squared distances can be
lost to tails. `Strong` representation is the tight case. -/
structure Limit where
  Rep : Seq X → Y → Prop
  surj (p) : ∃ x, Rep x p
  bounded {x p} : Rep x p → Bounded u D x
  exists_lim {x} : Bounded u D x → ∃ p, Rep x p
  zero : Rep (fun _ => 0) 0
  rep_sup {x y p q} : Rep x p → Rep y q → Rep (fun i => x i ⊔ y i) (p ⊔ q)
  rep_inf {x y p q} : Rep x p → Rep y q → Rep (fun i => x i ⊓ y i) (p ⊓ q)
  rep_shift {x p} {r : I → ℝ} {t} : Rep x p → Tendsto (fun i => r i / D i) u.f (𝓝 t) →
    Rep (fun i => shift (x i) (r i)) (shift p t)
  tendsto_rank {x p} : Rep x p → Tendsto (fun i => rk (x i) / D i) u.f (𝓝 (rk p))
  tendsto_truncated {x y p q} : Rep x p → Rep y q → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun i =>
      (dist (x i) (y i) / D i)^2 - (tail₂ (x i) (y i) (t * D i) / D i)^2)
      u.f (𝓝 (dist p q ^ 2 - tail₂ p q t ^ 2))

namespace Limit

variable {u D X Y} (L : Limit u D X Y)

/-- Strong representation: weak with no loss to tails. -/
structure Strong (x : Seq X) (p : Y) : Prop where
  rep : L.Rep x p
  tendsto_dist_zero : Tendsto (fun i => dist (x i) 0 / D i) u.f (𝓝 (dist p 0))

end Limit

/-- Existence of scale-limits. -/
class HasLimits : Prop where
  hasLimit {I : Type} (u : UFrame I) [u.CI] (D : I → PosReal) (X : I → BTProb) :
    ∃ Y : BTProb, Nonempty (Limit u D X Y)

end OAI.NumberTheory.Langlands.BTProb
