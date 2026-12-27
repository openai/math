module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.CardinalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PadderCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Single

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common P1

namespace Seam

theorem exists_cardinal_normalized_core (F : Level) (r : Irr F.G) (v T : ℝ) (left : Bool) :
    ∃ p : Seam, 0 ≤ p ∧ p.AtLevel F ∧ (∀ z, p z ≠ 0 → if left then z.t < T else T < z.t) ∧
      p.IsCardinalNormalized F r v ∧ p.energy = mult r v := by
  let T' := if left then T-1 else T+1
  have hb : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨P,hP,hn,hs,hj,-,he⟩ := isolating_test r v T' left hb
  obtain ⟨p,hF,hd,-,hp,hz⟩ := PadderCore.seam hb hP hn hs
  refine ⟨p,hp,hF,fun z h => ?_,fun s y hy => ?_,?_⟩
  · have h' := hz z h
    cases left <;> simp [Interpolation.halfline,T'] at h' ⊢ <;> linarith
  · rw [Profile.fourier,hd]
    split
    · exact hj.value _ _ hy ‹_›
    · next h =>
        obtain ⟨h₁,h₂⟩ := not_or.mp h
        simpa using hj.zero s y 0 (.inr rfl) (Nat.pos_of_ne_zero hy) h₁ h₂
  · rw [hF.energy_eq_spectral,hd]
    exact he

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
