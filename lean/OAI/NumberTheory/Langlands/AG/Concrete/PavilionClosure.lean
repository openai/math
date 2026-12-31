module

public import OAI.NumberTheory.Langlands.AG.Gr.Pavilion
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Closing the local perfect-QP criterion -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

@[scoped instance] theorem pavilionLocal : Gr.PavilionLocal k := by
  have := ampleAPI
  have := chartedExtra k
  have := chartedAPI k
  constructor
  intro p _ _ _ X L a loc
  have := a.qcSepScheme
  refine Charted.perfectQP
    (Charted.of_charts p inferInstance QcSepScheme.separated.diagonal.immersion inferInstance ?_) a
  intro x
  obtain ⟨_,_,pqp,hi,h⟩ := loc x
  exact ⟨_,_,⟨pqp,hi.etale⟩,h⟩

end OAI.NumberTheory.Langlands.AG.Concrete
