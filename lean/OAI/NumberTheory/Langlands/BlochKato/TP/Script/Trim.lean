module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import OAI.NumberTheory.Langlands.ELength
import OAI.NumberTheory.Langlands.Length.EGap

/-!
# Removing positive padding at a length-continuous limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac ENNReal

variable {C : Ac.{0}} [Abel C] {Y : C}

/-- Subobjects containing S whose lengths approach its finite length
have S as their intersection (in the subobject poset). -/
theorem trim [EMeasured C] (S : Sb Y) (T : ℕ → Sb Y)
    (h : ∀ n, S ≤ T n)
    (hf : (elen C).sb S ≠ ⊤)
    (hv : Tendsto (fun n => (elen C).sb (T n)) atTop (nhds ((elen C).sb S)))
    (X : Sb Y) (hx : ∀ n, X ≤ T n) :
    X ≤ S := by
  have hl : (elen C).eGap X S + (elen C).sb S ≤ (elen C).sb S := by
    refine ge_of_tendsto' hv fun n => ?_
    have eq := (elen C).eGap_add_sb (T n) S
    rw [inf_of_le_right (h n)] at eq
    rw [← eq]
    exact add_le_add ((elen C).eGap_mono_left (hx n) S) le_rfl
  exact (elen_faithful C).eGap_eq_zero.mp
    (le_antisymm ((ENNReal.add_le_add_iff_right hf).mp (by simpa using hl)) zero_le)

variable {P : Type} [Add P]

/-- No gap under padding. -/
def Trim (w : P → Sb Y) (pad : ℕ → P) : Prop :=
  ∀ (u p : P) (X : Sb Y), (∀ n, X ≤ w (u + pad n + p)) → X ≤ w (u + p)

theorem trim_of_length [EMeasured C]
    (w : P → Sb Y) (pad : ℕ → P) (v : P → ℝ)
    (h : ∀ u p n, w (u + p) ≤ w (u + pad n + p))
    (hv : ∀ u p, Tendsto (fun n => v (u + pad n + p)) atTop (nhds (v (u + p))))
    (hlen : ∀ p, (elen C).sb (w p) = ENNReal.ofReal (v p)) :
    Trim w pad := by
  intro u p
  apply trim _ _ (h u p)
  · rw [hlen]
    exact ENNReal.ofReal_ne_top
  · simp only [hlen]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hv u p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
