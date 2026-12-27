module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.DelayedProof


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat
attribute [local instance] HasFastSums.hasFiniteBiproducts

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFastSums C]
variable [HasFastSplitting C]
variable {X : Subtype b.Valid ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

theorem Fast13.split (h : Fast13 X ℓ bw) (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower d X ⋙ HPartial.of k) A,
      ∀ (B : Sample b.Valid) r, ∃ f : PMor k ((A.cochain d).obj X) ((B.cochain d).obj X),
        f.classOf = s.run B ∧ f.Delayed r := by
  exact Proof.split h A firm d k size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
