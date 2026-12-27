module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Station

/-!
# Existence of geometric stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable [LinearOrder ι] {ℓ ℓ' : ℝ} {bw : ι → ℝ}

lemma Station.nonempty (hp : Stage b ℓ' p) (le : ℓ ≤ ℓ')
    (A : Sample p) (firm : A.test.val.Firm ℓ bw) :
    Nonempty (Station A ℓ bw) := by
  exact Rig.station hp le A firm

lemma Station.nonempty_long
    (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw) :
    Nonempty (Station A ℓ bw) :=
  Station.nonempty (.long b (lt_max_of_lt_right zero_lt_one)) (le_max_left ℓ 1) A firm

lemma Join.exists_forward (hp : Stage b ℓ p)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw) (B : Sample p) (d : ℝ) :
    ∃ j : Join A B, j.Large ℓ bw ∧ j.Forward d :=
  let ⟨σ⟩ := Station.nonempty hp le_rfl A firm
  let ⟨j,k,f⟩ := σ.exists_forward B d
  ⟨j,σ.large k,f⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
