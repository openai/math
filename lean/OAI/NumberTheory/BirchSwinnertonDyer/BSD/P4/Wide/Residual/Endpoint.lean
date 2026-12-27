module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Row
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Finalize

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide

universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {V I K : Type}

namespace Residual

variable [Nontrivial V]

private theorem hasBuilder (P : Pack C) : Nonempty (Builder V P) := by
  exact Builder.exists_builder P

private def recipe (P : Pack C) : Builder V P := (hasBuilder P).some

/-- The endpoint from a two-place rolled contraction. -/
def Row.gybe {X : Wide V C} {r : Residual X} (R : Row r) (P : Pack C) (F : X.Frame) :
    Gybe R :=
  (recipe P).build R F

lemma Row.Tame.gybe {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
    {X : I → Wide V C} {r : ∀ i, Residual (X i)}
    {R : ∀ i, Row (r i)} {F : ∀ i, (X i).Frame}
    (hR : Row.Tame T h u R) (P : Pack C) [T.Packs P] (hF : Frame.Tame T h u F) :
    Gybe.Test T h u (fun i => (R i).gybe P (F i)) :=
  (recipe P).test hR hF

end Residual
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
