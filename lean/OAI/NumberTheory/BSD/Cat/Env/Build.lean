module

public import OAI.NumberTheory.BSD.Cat.Env.ChartSeed
public import OAI.NumberTheory.BSD.C09.Chart.WarpDefs

@[expose] public section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Function

variable {G : Stage} [G.Full] {P : Palette G}

namespace Palette.TensorData

variable [G.Tensor] [G.TensorFlat] [G.TensorVol]

structure Valid (T : P.TensorData) (D : Chart P) : Prop extends T.Coherent D where
  warp : T.mul.Valid D D D

theorem Valid.legal {T : P.TensorData} {D : Chart P} (h : T.Valid D) : T.Legal D :=
  ⟨h.toCoherent, fun hf hg => h.warp.integral hf hg⟩

end Palette.TensorData

namespace Envelope

/-- Existence in the general additive case, with tensor structure
available whenever we have valid tensor data. -/
class BuildGap : Prop where
  build {G : Stage} [G.Full] [G.Bounded] {P : Palette G} [Nonempty P.Expr]
    (D : Chart P) (hs : D.EssSmall) (hc : D.Closed) :
      ∃ (A : AC.Over G) (R : Realization A.toAC D),
        R.Generates ∧
        ∀ [G.Tensor] [G.TensorFlat] [G.TensorVol]
          (_ : ∀ n : ℕ, Injective ((n+1) • G.unit.id))
          (T : P.TensorData), T.Valid D →
            ∃ U : A.Tensor, letI := U.toTensor; R.Tensor T

end Envelope

namespace Chart

open Envelope

variable [BuildGap] [G.Bounded]

theorem realize [Nonempty P.Expr] (D : Chart P) (hs : D.EssSmall) (hc : D.Closed) :
    ∃ (A : AC.Over G) (R : Realization A.toAC D), R.Generates :=
  let ⟨A, R, g, _⟩ := BuildGap.build D hs hc
  ⟨A, R, g⟩

variable [G.Tensor] [G.TensorFlat] [G.TensorVol]

theorem realize_tensor (D : Chart P) (hs : D.EssSmall) (hc : D.Closed)
    (hi : ∀ n : ℕ, Injective ((n+1) • G.unit.id)) {T : P.TensorData} (ht : T.Valid D) :
    ∃ (A : AC.Over G) (R : Realization A.toAC D), R.Generates ∧
      ∃ U : A.Tensor, letI := U.toTensor; R.Tensor T :=
  have : Nonempty P.Expr := ⟨T.unit⟩
  let ⟨A, R, g, t⟩ := BuildGap.build D hs hc
  ⟨A, R, g, t hi T ht⟩

end Chart
end OAI.NumberTheory.BSD
