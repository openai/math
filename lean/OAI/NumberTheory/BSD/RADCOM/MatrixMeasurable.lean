module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Polish spaces of matrices

Mathlib provides the product σ-algebra and its Borel space instance. For
countable index types, the product topology on matrices is also Polish
whenever the entry space is Polish.
-/

@[expose] public section

open TopologicalSpace

instance Matrix.instPolishSpace {ι κ α : Type*} [Countable ι] [Countable κ] [TopologicalSpace α] [PolishSpace α] :
    PolishSpace (Matrix ι κ α) := inferInstanceAs (PolishSpace (ι → κ → α))
