module

public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.MarginAbs
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Proper closed support on geometric projective lines
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

namespace Sh

variable [LynFacts] {K : Type} [Field K] [IsAlgClosed K]
variable {A : Sh etale (Lyn (spec K))}

lemma margin_closed {Z : Set (Lyn (spec K)).Pt} (hZ : IsClosed Z) (ne : Z ≠ Set.univ)
    (h : ∀ p : etale.Pt (Lyn (spec K)), p.loc ∉ Z → Subsingleton (A.pt p)) :
    A.Margin (Lyn.π (spec K)) :=
  have hf := (Lyn.facts (spec K)).proper
  margin_finite hf.finiteType.locallyFiniteType hf.separated hZ
    (LynFacts.finite (Field.toIsField K) hZ ne) h

lemma margin_open {U : Spc} {i : U ⟶ Lyn (spec K)} (hi : OpenImm i)
    (hu : Nonempty U.Pt) (z : (A.pull i).Blank) :
    A.Margin (Lyn.π (spec K)) := by
  refine margin_closed hi.pt.isOpen_range.isClosed_compl ?_ ?_
  · simp
  · intro p hp
    obtain ⟨q,rfl⟩ := (hit_immersion hi.immersion p).mpr (by simpa using hp)
    exact z q

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
