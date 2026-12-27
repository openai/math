module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Measured
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Measured


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

theorem exists_join_run [LinearOrder ι] (b : Base ι G)
    {ℓ : ℝ} (pos : 0 < ℓ) {bw : ι → ℝ} (hb : ∀ i ∈ b.axes, 0 < bw i)
    (I J : Finset ι) (hi : (↑I : Set ι) ⊆ b.axes) (hj : (↑J : Set ι) ⊆ b.axes) :
    ∃ (A : Tests (b.Short ℓ) I) (B : Tests (b.Short ℓ) J),
      A.val.Firm ℓ bw ∧ B.val.Firm ℓ bw ∧ Nonempty (JoinRun A.sample B.sample ℓ bw) := by
  exact Rig.join_run b pos hb I J hi hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
