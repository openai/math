module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Yoke

/-! A yoke in pairs switched by a prescribed matrix. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

def Duet {K d J : Type} [Group K] [Fintype J]
    (M : Matrix J J ℝ) (χ : Chime K d) (U : K → Matrix J J ℝ) (n : ℕ) : Prop :=
  ∃ y : Fin n × Bool → Bard K d J, Yoke.Sound y χ U ∧
    ∀ i, Bard.Mates M (y (i,false)) (y (i,true))

end OAI.NumberTheory.Langlands.BlochKato.TP
