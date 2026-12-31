module

public import OAI.NumberTheory.Langlands.AG.API

/-!
# A chartwise variant of étaleness. Used for maps which need not be representable.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Étale on precomposing with PQP charts. Use with both spaces charted. -/
def MiniEtale (f : X ⟶ Y) : Prop :=
  ∀ ⦃U : Space k⦄ ⦃u : U ⟶ X⦄, PQPChart u → PQPChart (u ≫ f)

lemma MiniEtale.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : MiniEtale f) (hg : MiniEtale g) :
    MiniEtale (f ≫ g) := by
  intro U u hu
  rw [← Category.assoc]
  exact hg (hf hu)

variable [ChartedAPI k] {f : X ⟶ Y}

lemma MiniEtale.of_etale (h : Etale f) : MiniEtale f :=
  fun _ _ hu => hu.comp h

lemma MiniEtale.etale (h : MiniEtale f) (hx : PerfectQP X) : Etale f := by
  simpa using (h hx.chart).etale

end OAI.NumberTheory.Langlands.AG
