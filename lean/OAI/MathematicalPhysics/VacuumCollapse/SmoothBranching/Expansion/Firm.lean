module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.ExpansionAnchor

/-!
# Quantitative timelike anchor (Ai2.2)

The same conclusion with a prescribed floor on strictness, suitably small
compared with the detuning. This is useful for continuity in launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion

set_option autoImplicit false
@[expose] public section

open Filter Set Topology
open scoped Matrix.Norms.Elementwise

def Firm (g : ℕ → V 4 → Mat 4 4) (pin : ℝ → V 3) (c : ℕ → ℝ) : Prop :=
  (∀ᶠ i in atTop, 0 < c i) ∧
  ∃ a : ℕ → ℝ → V 3, Tendsto (fun it => dist (a it.1 it.2) (pin it.2)) deepTime (𝓝 0) ∧
    ∀ᶠ i in atTop, Continuous (a i) ∧ ∀ t, ∃ v, HasDerivWithinAt (a i) v (Ici t) t ∧
      bil (g i (tx t (a i t))) (tx 1 v) (tx 1 v) < -c i / (1 + |t|)

lemma Firm.anchored {g : ℕ → V 4 → Mat 4 4} {pin : ℝ → V 3} {c : ℕ → ℝ} (h : Firm g pin c) :
    Anchored g pin := by
  obtain ⟨hc, a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  filter_upwards [hc, h] with i hi h
  refine ⟨h.1, fun t => ?_⟩
  obtain ⟨v, hv, h⟩ := h.2 t
  exact ⟨v, hv, h.trans (div_neg_of_neg_of_pos (neg_neg_of_pos hi)
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)))⟩

class FirmAPI : Prop where
  firm {P : ℝ} {K : Set (V 3)} {g₀ : V 4 → Mat 4 4} {pin : ℝ → V 3}
    {proto : ℕ → V 4 → Mat 4 4} {δ : ℕ → ℝ → ℝ}
    (hd : Detunes P K g₀ pin proto δ)
    (g : ℕ → V 4 → Mat 4 4)
    (ht : ∀ t ∈ Icc 0 P, TendsCAt 1 deep
      (fun i y => g i.1 (tx (i.2 * P + y 0) (sp y))) g₀ (tx t (pin t)))
    (he : ∀ᶠ i in deepTime, ∀ x ∈ K,
      ‖g i.1 (tx i.2 x) - proto i.1 (tx i.2 x)‖ ≤ δ i.1 i.2)
    (c : ℕ → ℝ) (hc : ∀ᶠ i in atTop, 0 < c i)
    (hb : ∀ᶠ i in deepTime, c i.1 / (1 + |i.2|) ≤ δ i.1 i.2) :
    Firm g pin c

namespace Detunes
export FirmAPI (firm)
end Detunes

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion
