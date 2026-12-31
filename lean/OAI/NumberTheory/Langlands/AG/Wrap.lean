module

public import OAI.NumberTheory.Langlands.AG.Picked
public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.Pick
public import OAI.NumberTheory.Langlands.AG.ChowSupport

/-!
# Unit palette envelope and picked operation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set CategoryTheory AG Space

namespace palette

variable {k : Type} [Field k] {X Z : Space k}

/-- Unit palette represents a branching envelope. -/
structure Wrap (f : Z ⟶ X) where
  mark : Z ⟶ palette f Unit
  classifier : IsClassifier f mark (proj f Unit)
  picked {A : CommAlgCat.{0} k} (z : Z A) : Picked (mark.app z) z ()

namespace Wrap

variable {f : Z ⟶ X} (w : Wrap f)

lemma comm : w.mark ≫ proj f Unit = f :=
  w.classifier.w

lemma mem (z : Z.Pt) : ptMap w.mark z ∈ cap f Unit := by
  induction z using Pt.inductionOn
  rw [ptMap_point]
  exact (w.picked _).cap _

def embark : Z ⟶ locus (cap f Unit) :=
  locus.lift _ w.mem

lemma embark_incl : w.embark ≫ locus.incl _ = w.mark := rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Pick the chosen sheet of the operation and push to palette support. -/
def focus : Op f →ₗ[ℚ] Op (locus.incl (cap f Unit)) :=
  (Op.postₗ w.embark w.embark_incl).comp (Op.pickₗ w.comm)

lemma focus_apply (x : Op f) :
    w.focus x = (x.pick w.comm).post w.embark w.embark_incl := rfl

end palette.Wrap

/-- Palette input: smallness for colorings and unit palette envelope. -/
class WrapAPI (k : Type) [Field k] : Prop where
  colorable {X Z : Space k} {f : Z ⟶ X} (h : Branch f) : Colorable f
  wrap {X Z : Space k} {f : Z ⟶ X} (h : Branch f) : Nonempty (palette.Wrap f)

end OAI.NumberTheory.Langlands.AG
