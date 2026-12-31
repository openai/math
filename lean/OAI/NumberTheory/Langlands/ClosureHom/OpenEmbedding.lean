module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import Mathlib.GroupTheory.Index

/-!
# Open embedding of absolute Galois groups
-/

public section
namespace OAI.NumberTheory.Langlands.ClosureHom

open Topology

variable {K L : Type} [Field K] [Field L] (f : ClosureHom K L) (h : f.base.Finite)

include h

lemma isOpenEmbedding_galMap [PerfectField L] : IsOpenEmbedding f.galMap :=
  ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap h)).isEmbedding, f.isOpen_range h⟩

lemma finiteIndex_range [PerfectField K] : f.range.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient (H := (f.openRange h).toSubgroup)

end OAI.NumberTheory.Langlands.ClosureHom
