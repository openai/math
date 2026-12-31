module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Triangles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost

/-!
# Core validity of a stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (S : Stage K)

/-- Density factor on axis set I. -/
def k (U : Coef) (I : Finset ℕ) : ℝ :=
  Real.log (Nat.card U) / ∏ i ∈ I, S.b i

structure Primed : Prop where
  pos : ∀ i, 0 < S.b i
  rendered : Rendered S.b
  vertical : S.spools.Vertical
  loom (U) : (S.F U).Loom S.bed (shortRoad K)
  boost (U) : (S.F U).Boost S.bed (shortRoad K)
  polished (U) : (S.F U).Polished
  invoice (U) : (S.F U).Invoice S.bed (shortRoad K) (S.k U)
  triangles (U) : (S.F U).Triangles

namespace Primed

variable {S} (h : S.Primed)
include h

lemma perfect (U) {L} (hf : Set.Finite L) (hr : (S.F U).Reg L) (d) :
    ((S.F U).slot L d).Polished := (h.polished U).slot hf hr d

end Primed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
