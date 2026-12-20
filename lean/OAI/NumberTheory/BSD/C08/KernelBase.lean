module

public import OAI.NumberTheory.BSD.C08.KernelDefs
public import OAI.NumberTheory.BSD.C03.Strong.Visible
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.HeckeWeil.AR.Rank

public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Kernel

variable {A : AC} {G : PhaseGroup} (T : Kernel A G)

/-- A cheap thin bump (cost control uniform in all sufficiently large widths). -/
structure Focus (F : Profile G) (z : Z G) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.Thin z ε
  pos : 0 < F.mass
  small : F.mass < ε
  cost {w : ℝ} : ε ≤ w →
    ((-(T.rho * (w * F.comass + ε * F.mass)) : ℝ) : WithBot ℝ) ≤ (T.tape w).deg (T.K w F)

structure Base : Prop where
  rho_pos : 0 < T.rho
  neutral (w : ℝ) : (T.tape w).Neutral
  rank (w : ℝ) : (T.tape w).rank = T.rho * max w 0
  rank_K (w : ℝ) (P : Profile G) : len (T.K w P) = T.rho * max (w - P.mass) 0
  K_sup (w : ℝ) (P Q : Profile G) : T.K w (P ⊔ Q) = T.K w P ⊓ T.K w Q
  visible_K (w : ℝ) (P : Profile G) : (T.tape w).Visible (T.K w P)
  focus (z : Z G) (ε : ℝ) : 0 < ε → ∃ F, T.Focus F z ε

namespace Base

variable {T} (h : T.Base) (w : ℝ)
include h

theorem rho_nonneg : 0 ≤ T.rho := h.rho_pos.le

theorem K_zero : T.K w 0 = ⊤ := by
  refine eq_of_len_eq le_top ?_
  rw [h.rank_K, Profile.mass_zero, sub_zero, ← h.rank]; rfl

theorem K_eq_bot_iff (P : Profile G) : T.K w P = ⊥ ↔ w ≤ P.mass := by
  rw [← len_eq_zero, h.rank_K, mul_eq_zero, or_iff_right h.rho_pos.ne',
      max_eq_right_iff, sub_nonpos]

theorem K_top_of_nonpos (hw : w ≤ 0) (P : Profile G) : T.K w P = ⊤ := by
  rw [(h.K_eq_bot_iff w P).mpr (hw.trans P.mass_nonneg), ← h.K_zero,
      (h.K_eq_bot_iff w 0).mpr (by simpa using hw)]

theorem K_anti : Antitone (T.K w) := by
  intro P Q hpq
  rw [← sup_eq_right.mpr hpq, h.K_sup]
  exact inf_le_left

theorem gap_K_le (P Q : Profile G) :
    gap (T.K w P) (T.K w Q) ≤ T.rho * ((P ⊔ Q).mass - P.mass) := by
  rw [gap_eq, ← h.K_sup, h.rank_K, h.rank_K, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ h.rho_nonneg
  have : P.mass ≤ (P ⊔ Q).mass := Profile.mass_mono le_sup_left
  cash only [this]

theorem dist_K_le (P Q : Profile G) :
    dist (T.K w P) (T.K w Q) ≤ T.rho * dist P Q := by
  rw [dist_eq_d1, d1]
  refine (add_le_add (h.gap_K_le w P Q) (h.gap_K_le w Q P)).trans (le_of_eq ?_)
  rw [← mul_add, Profile.dist_eq_mass, sup_comm Q]
  congr 1
  cash only [P.mass_sup_add_mass_inf Q]

theorem continuous_K : Continuous (T.K w) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,h.rho_nonneg⟩) (h.dist_K_le w)).continuous

theorem K_inf (P Q : Profile G) (hw : (P ⊔ Q).mass ≤ w) :
    T.K w (P ⊓ Q) = T.K w P ⊔ T.K w Q := by
  symm
  refine eq_of_len_eq (sup_le (h.K_anti w inf_le_left) (h.K_anti w inf_le_right)) ?_
  have hp : P.mass ≤ w := (Profile.mass_mono le_sup_left).trans hw
  have hq : Q.mass ≤ w := (Profile.mass_mono le_sup_right).trans hw
  have hm : (P ⊓ Q).mass ≤ w := (Profile.mass_mono inf_le_left).trans hp
  have e := len_val (T.K w P) (T.K w Q)
  rw [← h.K_sup, h.rank_K, h.rank_K, h.rank_K] at e
  rw [h.rank_K]
  cash only [hw, hp, hq, hm, e, P.mass_sup_add_mass_inf Q]

end Base
end OAI.NumberTheory.BSD.Kernel
