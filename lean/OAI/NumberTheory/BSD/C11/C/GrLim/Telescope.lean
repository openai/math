module

public import OAI.NumberTheory.BSD.Cat.Grid.NetDefs

/-!
# Telescoping over a total net
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Net

variable {ι L G : Type*} [LinearOrder ι] [Fintype ι]
variable [Lattice L] [BoundedOrder L] [AddCommGroup G]

theorem sum_hi_sub_lo (N : Net ι L) (f : L → G) :
    ∑ i, (f (N.hi i) - f (N.lo i)) = f ⊤ - f ⊥ := by
  suffices ∀ s : LowerSet ι, (∑ i ∈ s.cells, (f (N.hi i) - f (N.lo i))) =
      f (N s) - f ⊥ by simpa using this ⊤
  intro s
  induction s using LowerSet.single_induction with
  | empty => simp
  | step i s t h ih =>
    have hs : s = LowerSet.Iio i :=
      le_antisymm (fun j hj => lt_of_not_ge fun hij => h.out (s.lower hij hj)) h.Iio_le
    have ht : t = LowerSet.Iic i := by
      rw [← h.sup_Iic, hs]
      exact sup_eq_right.mpr (LowerSet.single_Iio_Iic i).le
    rw [h.sum_cells, ih, hs, ht]
    unfold hi lo
    exact sub_add_sub_cancel' ..

end OAI.NumberTheory.BSD.Net
