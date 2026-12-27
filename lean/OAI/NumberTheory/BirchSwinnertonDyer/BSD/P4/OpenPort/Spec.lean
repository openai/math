module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Belt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpecProof

/-! # Specialization comparison for archived recurrence -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth

/-- The analytic recurrence, specialized at zero,
is the complexification of arch-realizing
the arithmetic recurrence at Y. -/
public theorem analytic_head (B : Basin) (S : Finset Nat.Primes)
    (hs : Guarded S) (U : Entries S) :
    ((analytic B S hs).obj U).map (EntCat.head _) =
      (belt B S hs U).map (PropCat.complexify _) := by
  exact specialize_analytic ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
