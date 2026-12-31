module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SimultaneousCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.OC.Persistent

/-!
# Relaying active ordinary blocks

This file states the local compatibility needed of a composite ordinary-coordinate
realization to synchronize literal diagrams. We ask it only for our sampled matrices,
with a single system of bridges witnessing compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {s : I → OC.Scale}

namespace Lens

/-- Compose choice of sizes ℓ along the disjoint union of coordinate indices. -/
def sigma (U : UFrame I) (l : ∀ i, Lens (s i)) : Lens (OC.Scale.sigma U s) where
  index a z := (l z.1).index a z.2
  grows a := by
    intro H h
    change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, (l i).index a j ∈ H
    exact .of_forall fun i => (l i).grows a h
  ratio a := by
    intro H h
    change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, ((l i).index a j : ℝ) / (s i).K j ∈ H
    exact .of_forall fun i => (l i).ratio a h

end Lens

variable [GoodModelAPI] {A : I → Base} {B : Base}
  (r : Base.Relay U A B) (l : ∀ i, Lens (s i))
  (d : ∀ i, Realization (s i) (A i)) (d' : Realization (OC.Scale.sigma U s) B)

/-- The part of local compatibility needed to synchronize literal matrices.
In particular the bridges are chosen once (for fixed a), not per place. -/
def Relayed : Prop :=
  ∀ a : PosReal,
  ∃ q : ∀ X : Block,
    Bridge r.p (fun i => active (l i) (d i) a X) (active (Lens.sigma U l) d' a X),
  ∀ (F : LField) (v : Place F)
    [∀ i, ((A i).place F v).Central] [(B.place F v).Central]
    (X Y : Block) (M : Ink X Y v.Comp), M.Bound 0 →
    (r.place F v).LMaps (q X) (q Y)
      (fun i => act (l i) (d i) a v M) (act (Lens.sigma U l) d' a v M)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
