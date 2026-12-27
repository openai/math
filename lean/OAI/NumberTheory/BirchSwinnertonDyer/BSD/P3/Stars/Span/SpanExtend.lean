module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.GluingProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AcyclicProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ShrinkProof

/-!
# Extension across habitats
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'

namespace Span

-- retain Group input for API uniformity and stability
lemma induction {ι G : Type} [Group G] {p q : Aster ι G → Prop} {b : Base ι G}
    {ℓ : ℝ} (h : Span b p q ℓ) (P : Subtype q → Prop)
    (start : ∀ A, P (widen h.incl A))
    (cut : ∀ (c : BinaryCut ι G) (k : c.Within q),
      P ⟨_,k.left⟩ → P ⟨_,k.right⟩ → P ⟨_,k.meet⟩ → P ⟨_,k.parent⟩) :
    ∀ A, P A := by
  exact Proof.span_induction h P start cut

variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {ℓ : ℝ} (h : Span b p q ℓ) {X : Subtype p ⥤ C}
include h

lemma arrows (R : Subtype q → Subtype q → Prop)
    (start : ∀ A B, A ≤ B → R (widen h.incl A) (widen h.incl B))
    (pre : ∀ A M B, A ≤ M → A.val.root = M.val.root → M ≤ B → R M B → R A B)
    (cut : ∀ A (c : BinaryCut ι G) (k : c.Within q),
      A ≤ ⟨_,k.parent⟩ → R A ⟨_,k.left⟩ → R A ⟨_,k.right⟩ → R A ⟨_,k.parent⟩) :
    ∀ A B, A ≤ B → R A B := by
  exact Proof.span_arrows h R start pre cut

lemma receivingUP {Y : Subtype q ⥤ C} (s : Subdivision Y) : ReceivingUP Y h.incl := by
  exact Proof.span_receivingUP h s

lemma morphismUP {Y : Subtype q ⥤ C} (s : Subdivision Y) : MorphismUP Y h.incl :=
  .of_receiving (h.receivingUP s)

lemma extension [HasPullbacks C] (s : Subdivision X) :
    Nonempty (Extension X h.incl) := by
  exact Proof.span_extension h s

variable [Abelian C] [LinearOrder ι] {bw : ι → ℝ}

lemma shrink (s : AcyclicShrink X) (E : Extension X h.incl) :
    AcyclicShrink E.wide ∧ EpicShrink E.wide := by
  exact Proof.span_shrink h s E

lemma insert (s : AcyclicInsert X ℓ bw) (E : Extension X h.incl) (k : EpicShrink E.wide) :
    AcyclicInsert E.wide ℓ bw := by
  exact Proof.span_insert h s E k

end Span

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
