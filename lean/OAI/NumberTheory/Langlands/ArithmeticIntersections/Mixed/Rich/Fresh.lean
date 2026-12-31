module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Freshness in a family of places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith
open scoped Ac

/-- Invisible in every thickness of this place. `reduce` is tensoring on
the right by that interval. -/
def Fresh {R : Arith} (v : R.Place) (X : R.C) : Prop :=
  ∀ a b, IsZeroA (v.reduce a b X)

/-- We aim for coprimality and availability of radices simultaneously for
all choices of ordinary reference, as well as pairwise coprimality. The
radix relative to the reference at width t≥0 is then the section from
this place, transported via the isomorphism here. (No multiplicative
coherence of that choice required.) -/
structure Spare (B : Base) (v : ℝ → B.R.Place) : Prop where
  injective : Function.Injective v
  weight i : (v i).weight = 1
  coprime : Pairwise fun i j => (v i).Coprime (v j)
  other i a : (v i).Coprime (B.rat a)
  link i a : Nonempty ((v i).Link (B.rat a))

theorem fresh {R : Arith} {I : Type*} {v : I → R.Place}
    (h : Pairwise fun i j => (v i).Coprime (v j)) (X : R.C) [IsTorsion X] :
    {i | ¬ Fresh (v i) X}.Countable := by
  have per (i) : ∃ a b, ¬ Fresh (v i) X → ¬ IsZeroA ((v i).reduce a b X) := by
    by_cases hx : Fresh (v i) X
    · exact ⟨0,0,fun f => (f hx).elim⟩
    · unfold Fresh at hx
      obtain ⟨a,b,h⟩ := not_forall.mp hx |>.imp fun _ => not_forall.mp
      exact ⟨a,b,fun _ => h⟩
  choose a b hf using per
  have hs : Summable fun i => R.deg ((v i).reduce (a i) (b i) X) :=
    summable_of_sum_le (fun _ => R.deg_nonneg _) (fun s => Place.sum_deg_reduce_le h s a b X)
  exact hs.countable_support.mono (fun i hi h0 => hf i hi (R.deg_eq_zero.mp h0))

theorem Spare.fresh_list {B : Base} {v} (h : Spare B v) {I : Type*} [Countable I]
    (X : I → B.R.C) [∀ i, IsTorsion (X i)] :
    {j | ¬ ∀ i, Fresh (v j) (X i)}.Countable := by
  have h := Set.countable_iUnion (fun i => fresh h.coprime (X i))
  exact h.mono (fun j hj => Set.mem_iUnion.mpr (not_forall.mp hj))

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
