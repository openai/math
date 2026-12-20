module
public import OAI.NumberTheory.BSD.AG.Curve.Defs
public import OAI.NumberTheory.BSD.AG.Space.Limits

/-!
Products inherit additive space structure; in both cases the group is
the usual pointwise one definitionally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

instance (X Y : Space) [AddSpace X] [AddSpace Y] : AddSpace (X.prod Y) where
  group R := inferInstanceAs (AddCommGroup (X R × Y R))
  plot_zero := ⟨AddSpace.plot_zero, AddSpace.plot_zero⟩
  plot_add h k := ⟨AddSpace.plot_add h.1 k.1, AddSpace.plot_add h.2 k.2⟩
  plot_neg h := ⟨AddSpace.plot_neg h.1, AddSpace.plot_neg h.2⟩

instance {ι : Type} (X : ι → Space) [∀ i, AddSpace (X i)] :
    AddSpace (Space.pi X) where
  group R := inferInstanceAs (AddCommGroup (∀ i, X i R))
  plot_zero _ := AddSpace.plot_zero
  plot_add h k i := AddSpace.plot_add (h i) (k i)
  plot_neg h i := AddSpace.plot_neg (h i)

end OAI.NumberTheory.BSD.AG
