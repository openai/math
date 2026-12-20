module

public import OAI.NumberTheory.BSD.C08.Kernel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Kernel
open HeckeWeil AR

variable {A : AC} [A.Tensor] {G : PhaseGroup}

class Sound (T : Kernel A G) : Prop where
  rho (T) : T.rho = 1
  exists_good (T) : ∃ pr V R, T.Good (pr:=pr) (V:=V) R

export Sound (exists_good)

variable (T : Kernel A G) [Sound T]

theorem rho_eq_one : T.rho = 1 := Sound.rho T

theorem neutral (w : ℝ) : (T.tape w).Neutral := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.neutral w

theorem rank (w : ℝ) : (T.tape w).rank = max w 0 := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [h.rank, rho_eq_one, one_mul]

theorem rank_K (w : ℝ) (P : Profile G) : len (T.K w P) = max (w - P.mass) 0 := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [h.rank_K, rho_eq_one, one_mul]

theorem K_sup (w : ℝ) (P Q : Profile G) :
    T.K w (P ⊔ Q) = T.K w P ⊓ T.K w Q := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.K_sup _ _ _

theorem K_zero (w : ℝ) : T.K w 0 = ⊤ := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.K_zero w

theorem K_anti (w : ℝ) : Antitone (T.K w) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.K_anti w

theorem dist_K_le (w : ℝ) (P Q : Profile G) :
    dist (T.K w P) (T.K w Q) ≤ dist P Q := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  simpa only [rho_eq_one, one_mul] using h.dist_K_le w P Q

end OAI.NumberTheory.BSD.Kernel
