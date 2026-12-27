module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Germ
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Metrizable.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.LocalSupport.LocalSupport

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Set Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {t : Set Y}

/-- For a closed embedding of good spaces, germ cochains compute ordinary cohomology. -/
theorem gRestr_qi_closed [MetrizableSpace Y]
    [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y]
    (hf : IsClosedEmbedding f) (h : range f = t) (M : Type) [AddCommGroup M] :
    (gRestr hf.continuous h.subset M).QI := by
  exact LocalSupport.gRestr_qi ⟨f,hf.continuous⟩ hf.isEmbedding h M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
