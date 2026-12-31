module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.Higher.Shapes
public import OAI.NumberTheory.Langlands.AG.Higher.Fuel
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure
import OAI.NumberTheory.Langlands.AG.Higher.ProvePlot
import OAI.NumberTheory.Langlands.AG.Higher.Pages
import OAI.NumberTheory.Langlands.AG.Higher.Storm
import OAI.NumberTheory.Langlands.AG.Higher.Kite
import OAI.NumberTheory.Langlands.AG.Higher.Shuffle
import OAI.NumberTheory.Langlands.AG.Higher.Caliber
import OAI.NumberTheory.Langlands.AG.Higher.Fold
import OAI.NumberTheory.Langlands.AG.LengthClosure

/-!
# Closure: higher Chow theory

Supplied assuming closure of external dependencies.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete
open Higher _root_.CategoryTheory

theorem expound (p : ℕ) (k : Type) [Fact p.Prime] [Field k] [CharP k p] [IsAlgClosed k] :
    PlotAPI k ∧ Shapes k ∧ Nonempty (Fuel k) := by
  have := chowField k p
  have := fiberDimAPI
  have : PlotAPI k := PlotAPI.proved p
  have : Shapes k := Shapes.proved k
  refine ⟨inferInstance,inferInstance,?_⟩
  have : Desk k := by constructor <;> infer_instance
  have : Seal k := Seal.proved
  have : Bridge k := Bridge_proved
  have : Breeze k := Breeze.proved
  have : Lock k := Lock.proved p
  exact forge k (folio_ordinary k)

theorem book_ground (p : ℕ) (k : Type) [Fact p.Prime] [Field k] [CharP k p] [IsAlgClosed k] :
    ∀ {B : Book k}, B.Ordinary → ∀ {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y}, Proper f →
      ∀ i, B.Equi f i 0 → Set.BijOn (AG.push f) (grade X i) (grade Y i) := by
  have := chowField k p
  have := fiberDimAPI
  have : PlotAPI k := PlotAPI.proved p
  have : Shapes k := Shapes.proved k
  have : Desk k := by constructor <;> infer_instance
  intro B h X Y _ _ f hf i e
  exact gradeComparison k h hf i e
