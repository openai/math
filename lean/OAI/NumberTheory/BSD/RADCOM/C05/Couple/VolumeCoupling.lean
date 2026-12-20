module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Filter

/-- From scored grids of arbitrarily high pair count, extract systems
whose volumes approach the desired coupled determinant. -/
class VolumeCoupling : Prop where
  extract {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB] (hC : Scales C)
      {W : World T C} [W.Good] {p : Pairs} (hp : p.Valid W.k W.pool)
      {col : Color} (hc : ∀ i ∈ W.pool, W.k i = true → color i = col)
      (h : GridOutput W.k p W.toPadGrid) {b : ℕ} (hb : 2 ≤ b)
      {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ V r c, Padded.CoupledLimit (T := T) V W.k p b
      ⟨fun s => (W.grid s).wall ∅, fun s t => W.mul s t ∅ ∅⟩ U r c

end OAI.NumberTheory.BSD.RADCOM.C05
