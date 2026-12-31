module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Meter.Basic

/-! Ward meter compatibility across word shapes. Ingredients for the law part of
the Gram experiment. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]

structure Atlas (M : ModeAlg) (Λ : Type) [MeasurableSpace Λ] (X : C) where
  n (w : Tree) : Meter (Sb (w.eval X)) (Ward M Λ w.pos)

namespace Atlas

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {X : C} (a : Atlas M Λ X)

structure Coherent : Prop where
  size : len C X = 1
  perm {w v : Tree} (e : w.pos ≃ v.pos) {E} (he : MeasurableSet E) :
    (a.n v).cell (Ward.pull e.toEmbedding ⁻¹' E) =
      (Tree.reindex e X).hom.push ((a.n w).cell E)
  left (w v : Tree) {E} (he : MeasurableSet E) :
    (a.n (w.pair v)).cell
      (Ward.pull (Function.Embedding.inl : w.pos ↪ (w.pair v).pos) ⁻¹' E) =
      (tRight (v.eval X)).sub ((a.n w).cell E)

structure Woven : Prop extends a.Coherent where
  right (w v : Tree) {E} (he : MeasurableSet E) :
    (a.n (w.pair v)).cell
      (Ward.pull (Function.Embedding.inr : v.pos ↪ (w.pair v).pos) ⁻¹' E) =
      (tLeft (w.eval X)).sub ((a.n v).cell E)

def Flush (τ : Λ → Gram.Triple) : Prop :=
  ∀ w, Ward.Flush τ (a.n w).measure

/-- A row indexing for a Tree. -/
structure Index (I : Type) where
  w : Tree
  e : I ≃ w.pos

variable {I J K : Type}

abbrev Index.pair (i : Index I) (j : Index J) : Index (I ⊕ J) :=
  ⟨i.w.pair j.w, i.e.sumCongr j.e⟩

variable [Fintype I]

private theorem has_size (n : ℕ) : ∃ w : Tree, Fintype.card w.pos = n + 1 := by
  induction n with
  | zero => exact ⟨.leaf, show Fintype.card Unit = 1 from Fintype.card_unit⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w.pair .leaf, ?_⟩
    change Fintype.card (w.pos ⊕ Unit) = _
    simp [hw]

instance [Nonempty I] : Nonempty (Index I) := by
  obtain ⟨w,hw⟩ := has_size (Fintype.card I - 1)
  exact ⟨w,Fintype.equivOfCardEq (by rw [hw, Nat.sub_add_cancel Fintype.card_pos])⟩

def index (I : Type) [Fintype I] [Nonempty I] : Index I :=
  Classical.ofNonempty

def atIndex (i : Index I) : Meter (Sb (i.w.eval X)) (Ward M Λ I) :=
  (a.n i.w).map _ (Ward.meas_pull i.e.toEmbedding)

def law (I : Type) [Fintype I] [Nonempty I] : Measure (Ward M Λ I) :=
  (a.atIndex (index I)).measure

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
