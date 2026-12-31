module

public import OAI.NumberTheory.Langlands.AG.Tangent.Dzero
public import OAI.NumberTheory.Langlands.AG.Tangent.Polynomial
public import OAI.NumberTheory.Langlands.AG.Tangent.Pure

/-!
# Interface: pure coordinates on a tangent block
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {M : Span G} {N : Span H}

/-- A tangent block: a bundle of rank r, with an accompanying measured
class x killed by the (r+1)-th power relation, and with all measured line
quotients satisfying the block polynomial. -/
structure Block (r : ℕ) (x : M) (E : EQC G) : Prop where
  rank : E.val.HasRank r
  pow : Dzero M ((SymmetricAlgebra.ι ℝ M x) ^ (r+1))
  quot {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N)
      (L : ELine H) (hL : wt L ∈ N) (q : (EQC.pull i.g).obj E ⟶ L.sheaf) :
    QC.Surjective q.hom →
    Dzero N (poly r (SymmetricAlgebra.ι ℝ N (i.lin x)) (charLine L hL))

lemma Block.pull {r : ℕ} {x : M} {E : EQC G} (h : Block r x E) (i : Test M N) :
    Block r (i.lin x) ((EQC.pull i.g).obj E) where
  rank := h.rank.pull _
  pow := by simpa using h.pow.pull i
  quot j L hL q hq := by rw [← Test.lin_comp]; exact h.quot _ _ hL q hq

/-- One-step rule to derive monic relations from coordinates. -/
def CoordinateRule (k : Type) [CommRing k] : Prop :=
  ∀ {X : Space k} {G : GD X} {M : Span G} {r : ℕ} {x y : M}
    {ι : Type} {E : ι → EQC G} {j : ι},
    Block r x (E j) →
    ∀ {m : ℕ}, 0 < m →
    ∀ L : ELine G, wt L = m • y.val →
    ∀ s : EQC.word E (List.replicate m j) ⟶ L.sheaf,
    FiberPure s →
    ∀ {z : Chars M},
    (∀ {Y : Space k} {H : GD Y} {N : Span H}
      (i : Test M N), Reduced Y → ((EQC.pull i.g).map s).hom = 0 → Dzero N (i.pull z)) →
    Dzero M (poly r (SymmetricAlgebra.ι ℝ M x) (SymmetricAlgebra.ι ℝ M y) * z)

end OAI.NumberTheory.Langlands.AG.Tangent
