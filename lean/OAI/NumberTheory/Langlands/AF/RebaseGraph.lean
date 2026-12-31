module

public import OAI.NumberTheory.Langlands.AbelRebase
public import OAI.NumberTheory.Langlands.AF.AFPair

/-!
# Graphs through a square of functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {A B C D : Ac} [Abel C] [Abel D]
variable {X Y : A}

theorem graphSb_eq_ker (U : AF A C) (f : Mor (U X) (U Y)) :
    U.graphSb f = (U.map fst ≫ₐ f - U.map snd).ker := by
  ext; simp [sub_eq_zero]

/-- Transport of graphs for a commuting square with exact bottom functor F. The iso family
`e` allows specifying the square pointwise. -/
theorem Exact.rebase_graphSb {F : AF C D} (h : F.Exact)
    (U : AF A C) (V : AF B D) (G : AF A B)
    (e : ∀ X, IsoA (F (U X)) (V (G X)))
    (he : ∀ {X Y} (f : Mor X Y),
      F.map (U.map f) ≫ₐ (e Y).hom = (e X).hom ≫ₐ V.map (G.map f))
    {f : Mor (U X) (U Y)} {g : Mor (V (G X)) (V (G Y))}
    (sq : F.map f ≫ₐ (e Y).hom = (e X).hom ≫ₐ g) :
    (V.map (G.bipIso X Y).hom).push (F.rebase (e _) (U.graphSb f)) = V.graphSb g := by
  rw [graphSb_eq_ker, graphSb_eq_ker, show V.map _ = (V.iso (G.bipIso X Y)).hom from rfl,
    ← rebase_trans]
  apply h.rebase_ker (e' := e Y)
  change _ = ((e _).hom ≫ₐ V.map (G.bipIso X Y).hom) ≫ₐ _
  rw [map_sub, Mor.sub_seq, map_seq, Mor.seq_assoc, sq,
    ← Mor.seq_assoc, he, he]
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_sub (V.map _), ← Mor.seq_assoc (V.map _),
    ← V.map_seq, bipIso_hom_fst, ← V.map_seq, bipIso_hom_snd]
  rw [Mor.seq_sub]

end OAI.NumberTheory.Langlands.AF
