module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Decor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.DelayedProof

/-!
# Marked transfers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFastSums C] [HasFiniteBiproducts C]
variable [HasFastSplitting C]
variable {X : Subtype b.Valid ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

lemma Fast13.decor_split (h : Fast13 X ℓ bw)
    (hp : Stage b ℓ p) (d : Decor ((Stars.restrict hp.valid).obj X)) (hd : d.Tests ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (r k : ℤ) (size : k - r + 2 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower r X ⋙ HPartial.of k) (A.relax hp.valid),
      ∀ (B : Sample p) t, ∃ f : PMor k ((A.cochain r).obj ((Stars.restrict hp.valid).obj X))
          ((B.cochain r).obj ((Stars.restrict hp.valid).obj X)),
        f.classOf = s.run (B.relax hp.valid) ∧ f.Delayed t ∧ d.Marked f := by
  exact Proof.decor_split h hp d hd A firm r k size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
