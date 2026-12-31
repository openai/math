module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

/-!
# Scaling allowances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

variable {P : Packets G} {p : Seam G} {q : Bool → Bool → Seam G} {r : ℝ}

theorem Switch.smul (h : P.Switch p q) (hr : 0 ≤ r) :
    P.Switch (r • p) (fun i s => r • q i s) where
  nonneg i s := smul_nonneg hr (h.nonneg i s)
  plus i := by rw [← smul_sub]; exact P.null.smul_mem _ (h.plus i)
  minus i := by rw [← smul_add]; exact P.null.smul_mem _ (h.minus i)
  apart := by
    simp only [arm, ← smul_add]
    exact fun _ _ hz hw => h.apart (right_ne_zero_of_mul hz) (right_ne_zero_of_mul hw)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {a b : ℝ}

theorem Allows.smul (h : P.Allows p a b) (hr : 0 ≤ r) :
    P.Allows (r • p) (r * a) (r * b) := by
  obtain ⟨q, hq, ha, hb⟩ := h
  refine ⟨_, hq.smul hr, ?_⟩
  simp only [both, arm, ← smul_add, map_smul, smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left ha hr, mul_le_mul_of_nonneg_left hb hr⟩

theorem Allows.translate (h : P.Allows p a b) (t : ℝ) :
    P.Allows (p.translate t) (exp (-(t/2)) * a) (exp (t/2) * b) := by
  obtain ⟨q, hq, ha, hb⟩ := h
  refine ⟨_, hq.translate t, ?_⟩
  simp only [both, arm, ← map_add, Seam.flip_translate, Seam.mass_translate, neg_div, neg_neg]
  exact ⟨mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le⟩

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
