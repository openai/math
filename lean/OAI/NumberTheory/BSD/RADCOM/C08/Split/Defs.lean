module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open TopologicalSpace

/-- Exact splitting of cocycles with values in a compact group admitting
a faithful finite-dimensional continuous orthogonal representation. -/
class RepSplitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : G →* (V ≃ₗᵢ[ℝ] V)) (hc : ∀ v : V, Continuous fun g => ψ g v)
    (hinj : Function.Injective ψ)
    {X : C.Ob} (h : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U : Label X.End G, L.Splits U

end OAI.NumberTheory.BSD.RADCOM.Split
