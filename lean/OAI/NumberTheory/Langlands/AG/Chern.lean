module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import Mathlib.Algebra.Exact.Basic

/-!
# Chern class API

These classes are defined on arbitrary vector bundles on arbitrary
spaces. Properties specified here: functoriality, Whitney, dimension
(vanishing above rank), additivity of first Chern class. Geometric
normalization is separate.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Chern class basic properties. -/
class ChernAPI : Prop where
  chern_iso {X : Space k} {E F : QC X} (h : E.IsBundle) (e : E ≅ F) (i : ℕ) :
    chern E i = chern F i
  chern_pull {X Y : Space k} {E : QC X} (h : E.IsBundle) (f : Y ⟶ X) (i : ℕ) :
    chern ((QC.pull f).obj E) i = A.pull f (chern E i)
  chern_degree {X : Space k} {E : QC X} (h : E.IsBundle) (i : ℕ) :
    (chern E i).HasDegree i
  chern_zero {X : Space k} {E : QC X} (h : E.IsBundle) :
    chern E 0 = 1
  chern_above {X : Space k} {E : QC X} {r i : ℕ} (h : E.HasRank r) (hi : r < i) :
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

export ChernAPI (chern_iso chern_pull chern_degree chern_zero chern_above chern_ses c1_mul)

variable {k} [ChernAPI k] {X Y : Space k}

lemma c1_iso {L M : QC.Line X} (e : L.sheaf ≅ M.sheaf) :
    c1 L = c1 M := chern_iso L.isLine.isBundle e 1

lemma c1_pull (L : QC.Line X) (f : Y ⟶ X) :
    c1 (L.pull f) = A.pull f (c1 L) :=
  chern_pull L.isLine.isBundle f 1

lemma c1_degree (L : QC.Line X) : (c1 L).HasDegree 1 :=
  chern_degree L.isLine.isBundle 1

end OAI.NumberTheory.Langlands.AG
