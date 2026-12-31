module

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Admissible

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Both signs. Launch sets measured in full laboratory coordinates, even in the centered
case (as in `Mass.vol`). Assumes admissible level, including nonexceptional binary joints
with nonempty regular locus. -/
structure EndsVolumeAt (m : Mass ι) (l : Level d) : Prop where
  ae_not_collision : ∀ᵐ z ∂m.vol l, ∀ s, ¬m.Collision s z
  ae_normal (h : Fintype.card ι ≤ 3) : ∀ᵐ z ∂m.vol l, ∀ s, m.Normal s z
  pos_normal : 0 < m.vol l {z | ∀ s, m.Normal s z}
  infinite_normal (h : 3 ≤ Fintype.card ι) : m.vol l {z | ∀ s, m.Normal s z} = ⊤
  infinite_interior (h : 4 ≤ Fintype.card ι) :
    m.vol l (interior {z | ∀ s, m.Normal s z}) = ⊤

def EndsVolume : Prop :=
  ∀ {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {l : Level d},
    2 ≤ Fintype.card ι → d = 2 ∨ d = 3 → m.Pos → m.Admissible l →
      EndsVolumeAt m l

end OAI.MathematicalPhysics.NewtonianGravity
