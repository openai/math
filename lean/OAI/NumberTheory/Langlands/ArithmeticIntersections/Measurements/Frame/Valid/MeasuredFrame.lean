module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank law of clock frames -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open Filter Topology

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]

/-- Objects of a frame should have length their mass, and image ranks
of matrices are given by rank limits. -/
structure Valid (F : Frame c K) : Prop extends F.Law where
  len_obj (X : PureWire c) : len K (F X) = X.mass
  tendsto_rank {X Y : PureWire c} [∀ i, Fintype (X.idx i)] (h : X.Matches Y) (f : X.Mat Y) :
    Tendsto (fun i => (f i).rank * Real.exp (-X.energy i)) c.U.f (𝓝 ((len K).rk (F.map X Y f)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
