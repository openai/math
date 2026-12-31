module

public import OAI.AlgebraicGeometry.Langlands.Betti.LocalExact.Local
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom

/-! Smooth de Rham compact MV consequences. -/

public section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Form Topology EtaleTheory

class SmoothMV : Prop where
  localExact : LocalExact
  kunneth {X Y Z : Type}
    [TopologicalSpace X] [PlotSpace X] [Nice X] [CompactSpace X]
    [TopologicalSpace Y] [PlotSpace Y] [Nice Y]
    [TopologicalSpace Z] [PlotSpace Z]
    {f : Z → X} {g : Z → Y} {h : X × Y → Z}
    (hf : Holo f) (hg : Holo g) (hh : Holo h)
    (l : Function.LeftInverse h (fun z => (f z, g z)))
    (r : Function.RightInverse h (fun z => (f z, g z))) :
    GMod.Kunneth (GAlg.cross (pullH hf) (pullH hg))
  central {X Z : Type}
    [TopologicalSpace X] [PlotSpace X] [Nice X] [CompactSpace X]
    [TopologicalSpace Z] [PlotSpace Z] [Nice Z]
    {f : X → Z} (h : Holo f) (hf : IsClosedEmbedding f)
    {i j k : ℕ} (e : i+j=k) {a : H Z i} {b : H Z j}
    (ha : pullH (holo_val (P:=fun z => z ∉ Set.range f)) i a = 0)
    (hb : pullH h j b = 0) :
    (H Z).cup e a b = 0

end OAI.AlgebraicGeometry.Langlands.Betti
