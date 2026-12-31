module

public import OAI.NumberTheory.Langlands.ColumnKernel

/-!
# Columns via naturally isomorphic functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AI

open scoped Ac

variable {C D : Ac} {F G : AF C D} {I : Type*} [Finite I]
  {X Y : C} {X' Y' : D}
  (e : AI F G) {a : IsoA (G X) X'} {b : IsoA (G Y) Y'}

theorem pre_carries {f : Mor X Y} {g : Mor X' Y'}
    (h : G.Carries a b f g) :
    F.Carries ((e.app X).trans a) ((e.app Y).trans b) f g := by
  rw [AF.Carries, IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, e.natural,
    Mor.seq_assoc, h.comm, Mor.seq_assoc]

theorem pre_colVia [Abel C] [Abel D] (hf : F.Exact) (hg : G.Exact)
    (a : IsoA (G X) X') (p : Sb (copies I X)) :
    F.colVia ((e.app X).trans a) p = G.colVia a p := by
  obtain ⟨Y, f, rfl⟩ := p.exists_ker_desc
  have h (i) := G.carries a (.refl _) (f i)
  rw [G.colVia_ker_desc hg h]
  exact F.colVia_ker_desc hf (fun i => e.pre_carries (h i))

end OAI.NumberTheory.Langlands.AI
