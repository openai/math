module

public import OAI.NumberTheory.Langlands.AG.Op.Calibrated

/-!
# Turning homology into supported operations
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {L Y D A : Space k} {p : D ⟶ A} {a : A ⟶ L} {q : D ⟶ Y}

/-- The return transform. -/
def poincare (θ : Op a) (β : Op (prod.lift q (p ≫ a))) :
    Op Y.toPt →ₗ[ℚ] Op p :=
  θ.divide rfl ∘ₗ calibrate (prod.isPullback Y L) β rfl

variable [BMLaws (Space k)] {θ : Op a} {β : Op (prod.lift q (p ≫ a))}
    {d e : ℤ} (h : θ.Strong d) (b : β.Calibrated e) (y : BRep Y.toPt)
include h b y

lemma poincare_rep : BRep p :=
  h.rep.of_comp (b.rep.comp (y.base (prod.isPullback Y L)))

lemma poincare_rule (x : Op Y.toPt) :
    θ.thenAs (poincare θ β x) rfl =
      (x.base (prod.isPullback Y L)).thenAs β rfl :=
  h.then_divide (poincare_rep h b y) _ _

lemma gradedIso_poincare : GradedIso (poincare θ β) (e - d) := by
  refine (h.gradedIso (poincare_rep h b y) rfl).cancel_left ?_ (poincare_rule h b y)
  rw [sub_add_cancel]
  have t := b.iso y (X' := L) (IsPullback.id_vert L.toPt)
    (prod.isPullback Y L) (𝟙 Y) (.id_horiz _) (f' := p ≫ a) rfl
  erw [Op.base_id] at t
  exact t

end OAI.NumberTheory.Langlands.AG.Op

