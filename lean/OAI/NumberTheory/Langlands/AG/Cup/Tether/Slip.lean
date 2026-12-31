module

public import OAI.NumberTheory.Langlands.AG.Tether

/-!
# Pulling an orientation through a square plus a locally étale slip
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Cup.Tether

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable {X Y A B : Space k}
variable {p : X ⟶ Y} {q : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y}

/-- A tether for a square having locally étale gap map. On any rectangle,
pull to the fibre product by the orientation `β`, then pull as étale cycles.
Used for composition of a PQP-representable orientation and a locally étale step.

The intermediate grade is the same as the final grade. -/
def slip (e : a ≫ p = q ≫ b) (β : Op p) : Tether q where
  app {_ _ v u r} s _ m :=
    let t := pb.isPullback p (v ≫ b)
    let j := t.lift (u ≫ a) r (by
      rw [Category.assoc, e, ← Category.assoc, s.w, Category.assoc])
    (ECy.pull j).comp (ECy.cap (β.base t) m)

end Cup.Tether
end OAI.NumberTheory.Langlands.AG
