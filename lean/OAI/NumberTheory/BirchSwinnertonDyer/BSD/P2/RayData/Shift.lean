module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

variable {I : Type*} [Finite I] {A : Type} [AddCommGroup A] [PartialOrder A]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

theorem RayData.high_shift (r : RayData I A T) (d : T) :
    Tendsto (· + d) r.high r.high := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [r.eventually_high]
  intro x c
  simpa only [add_right_comm x d] using
    (r.eventually_high (p := fun x => x ∈ s)).mp hs (x + d) c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
