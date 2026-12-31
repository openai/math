module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.Sb.Diagonal

/-! Kernel arrays of dust chart slices are diagonal. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {N C : Ac} [Abel C]

lemma _root_.OAI.NumberTheory.Langlands.AF.drop_le (F : AF N C)
    {X Y X' Y' : N} {f : Mor X Y} {f' : Mor X' Y'}
    (u : Mor X X') (v : Mor Y Y')
    (h : u ≫ₐ f' = f ≫ₐ v) :
    (F.map u).push (F.map f).ker ≤ (F.map f').ker := by
  rw [Mor.push_le_iff,← Mor.ker_seq,← F.map_seq,h,F.map_seq,Mor.ker_seq]
  exact Mor.ker_le_pull ..

namespace Slice
variable (F : AF N C) {X Y : N} (s : Slice X) (e : IsoA X Y)

/-- Front cut of a slice. -/
abbrev drop := (F.map s.down).ker

lemma feed : (F.map e.hom).push (s.drop F) ≤ (s.move e).drop F :=
  F.drop_le _ (aid _) (by simp [move])

lemma pull_back : (F.map e.inv).push ((s.move e).drop F) ≤ s.drop F :=
  F.drop_le _ (aid _) (by simp [move])

variable {A : Ac} {ι : Type} [Finite ι]

lemma diagonal (G : AF A N) (X : ι → A) (s : ∀ i, Slice (G (X i))) :
    Sb.Diagonal (G.seq F) X ((bipros s).move (G.biproIso X).symm |>.drop F)
      (fun i => (s i).drop F) where
  proj i := F.drop_le (G.map (bipro.proj X i)) (bipro.proj (fun i => (s i).v) i) (by simp [move,bipros])
  incl i := F.drop_le (G.map (bipro.incl X i)) (bipro.incl (fun i => (s i).v) i) (by simp [move,bipros])

end Slice

namespace Chart

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} (F : AF N C)
variable (g : Chart m G)
variable {ι : Type} [Finite ι]

lemma diagonal (H) (A : ι → Badges) :
    Sb.Diagonal (G.toAF.seq F) (fun i => m.term (A i) H)
      ((g.terms H A).drop F) (fun i => (g.term (A i) H).drop F) :=
  Slice.diagonal F G.toAF _ _

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Dust
