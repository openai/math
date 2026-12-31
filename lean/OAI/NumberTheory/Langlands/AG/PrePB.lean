module

public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ChowEuler

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Conclusions before splitting/projective bundle. -/
class PrePB : Prop where
  chern_iso {X : Space k} {E F : QC X} (h : E.IsBundle) (e : E ≅ F) (i : ℕ) :
    chern E i = chern F i
  chern_pull {X Y : Space k} {E : QC X} (h : E.IsBundle) (f : Y ⟶ X) (i : ℕ) :
    chern ((QC.pull f).obj E) i = A.pull f (chern E i)
  chern_degree {X : Space k} {E : QC X} (h : E.IsBundle) (i : ℕ) :
    (chern E i).HasDegree i
  chern_zero {X : Space k} {E : QC X} (h : E.IsBundle) :
    chern E 0 = 1
  chern_above_low {X : Space k} {E : QC X} {r i : ℕ} (h : E.HasRank r) (hr : r ≤ 1)
      (hi : r < i) :
    chern E i = 0
  chern_ses {X : Space k} {E F G : QC X}
      (he : E.IsBundle) (hf : F.IsBundle) (hg : G.IsBundle)
      (f : E ⟶ F) (g : F ⟶ G)
      (h : ∀ ⦃R⦄ (x : X R), Function.Injective (f.app x) ∧
        Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x))
      (n : ℕ) :
    chern F n = ∑ ij ∈ Finset.antidiagonal n, chern E ij.1 * chern G ij.2
  c1_mul {X : Space k} (L M : QC.Line X) :
    c1 (L.mul M) = c1 L + c1 M

  euler_line {X : Space k} {E : QC X} (he : E.HasRank 1) (s : E.Sec) :
    (euler s).post s.zeros.ι (Category.comp_id _) = chern E 1
  smooth_totalMap {X : Space k} {E F : QC X} {m n : ℕ}
      (he : E.HasRank m) (hf : F.HasRank n) (q : E ⟶ F)
      (hq : ∀ ⦃R⦄ (x : X R), Function.Surjective (q.app x)) :
    BSmooth (QC.totalMap q) (m-n)

end OAI.NumberTheory.Langlands.AG
