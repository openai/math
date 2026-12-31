module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Defs
public import Mathlib.SetTheory.Cardinal.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Entropy transfer

For a family of points (`src`) and an ultrafilter we can pass to a new
point carrying their limit. Basically a positive-logic ultraproduct with
cost measured by a rescaled limit, and **cost-zero imposable** conditions
becoming true on the nose.

This file specifies the universal interface `Transfer`. To state it,
we represent elements (of the transferred M-sets) by germs of values
over an auxiliary filter projecting to the ultrafilter. We work with
everywhere nonempty types without essential loss (use predicates; e.g.,
invisible fibers can always be filled by a default value).
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {I : Type}

/-- Entropy ultraproduct transfer. -/
structure Transfer (src : I → Point) (u : Ultrafilter I) (s : I → ℝ≥0∞) (κ : I → Cardinal.{0}) where
  /-- New point. -/
  target : Point
  /-- Auxiliary sample space. -/
  Ω : Type
  /-- Projection. -/
  idx : Ω → I
  /-- Environment filter. -/
  env : Filter Ω
  projection : Filter.map idx env = (u : Filter I)
  /-- Transfer of a family of M-sets. -/
  Obj : (X : I → Type) → [∀ i, MulAction (src i).M (X i)] → [∀ i, Nonempty (X i)] → Type
  [action {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)] :
    MulAction target.M (Obj X)]
  [inh {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)] :
    Nonempty (Obj X)]
  /-- Representative. -/
  rep {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)] :
    Obj X → (ω : Ω) → X (idx ω)
  /-- Extensionality. -/
  eq_of_eventually {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      {x y : Obj X} :
    (∀ᶠ ω in env, rep x ω = rep y ω) → x = y
  pairing
      {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      {Y : I → Type} [∀ i, MulAction (src i).M (Y i)] [∀ i, Nonempty (Y i)]
      (x : Obj X) (y : Obj Y) :
    ∃ z : Obj (fun i => X i × Y i), ∀ᶠ ω in env, rep z ω = (rep x ω, rep y ω)
  preserve
      {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      {Y : I → Type} [∀ i, MulAction (src i).M (Y i)] [∀ i, Nonempty (Y i)]
      (R : ∀ i, Set (X i × Y i)) :
    (∀ᶠ i in u, (src i).Stable (R i)) →
      target.Stable {p : Obj X × Obj Y | ∀ᶠ ω in env, (rep p.1 ω, rep p.2 ω) ∈ R (idx ω)}
  /-- Existence with constraints and parameters. -/
  solve
      {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      {Y : I → Type} [∀ i, MulAction (src i).M (Y i)] [∀ i, Nonempty (Y i)]
      (R : ∀ i, Set (X i × Y i)) (stable : ∀ᶠ i in u, (src i).Stable (R i)) (x : Obj X) :
    (∀ᶠ ω in env, ∃ y, (rep x ω, y) ∈ R (idx ω)) →
    ∃ y : Obj Y, ∀ᶠ ω in env, (rep x ω, rep y ω) ∈ R (idx ω)
  stone (X : I → Type) [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)] :
    (∀ᶠ i in u, Cardinal.mk (X i) ≤ κ i) → target.Stone (Obj X)
  reflect {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      (A B : ∀ i, Set (X i)) :
    (∀ᶠ i in u, (src i).Stable (A i)) → (∀ᶠ i in u, (src i).Stable (B i)) →
    target.h {x : Obj X | ∀ᶠ ω in env, rep x ω ∈ A (idx ω)}
      {x : Obj X | ∀ᶠ ω in env, rep x ω ∈ B (idx ω)} = 0 →
    {x : Obj X | ∀ᶠ ω in env, rep x ω ∈ A (idx ω)} ⊆ {x | ∀ᶠ ω in env, rep x ω ∈ B (idx ω)}
  /-- Exact rescaled cost formula. -/
  tendsto {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
      (A B : ∀ i, Set (X i)) :
    (∀ᶠ i in u, (src i).Stable (A i)) → (∀ᶠ i in u, (src i).Stable (B i)) →
    Tendsto (fun i => s i * (src i).h (A i) (B i)) u
      (𝓝 (target.h {x : Obj X | ∀ᶠ ω in env, rep x ω ∈ A (idx ω)}
        {x : Obj X | ∀ᶠ ω in env, rep x ω ∈ B (idx ω)}))

attribute [instance] Transfer.action Transfer.inh

/-- Completion principle: universal interface for entropy transfer. -/
def Completion : Prop :=
  ∀ {I : Type} (src : I → Point) (u : Ultrafilter I) (s : I → ℝ≥0∞) (κ : I → Cardinal.{0}),
    (∀ i, s i ≠ 0) → (∀ i, s i ≠ ⊤) → Nonempty (Transfer src u s κ)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
