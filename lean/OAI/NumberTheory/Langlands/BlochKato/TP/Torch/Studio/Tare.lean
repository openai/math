module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Flake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink

/-!
# Width obstruction, including speck slack
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly

/-- Product formula input. -/
class Balance : Prop where
  width_flake (a : K) : Pin.width (flake a) = 0

export Balance (width_flake)

def drift : ℝ := ∑' v, dust v

lemma drift_nonneg : 0 ≤ drift := tsum_nonneg (fun v => (dust_pos v).le)

variable {p : Pin} {r : ℝ}

lemma width_le_drift (hr : 0 ≤ r) (h : ∀ x, p x ≤ r * speck x) :
    Pin.width p ≤ r * drift := by
  classical
  obtain ⟨s,hs⟩ := support_pin p
  have he : p ≤ r • ∑ v ∈ s, dust v • Pin.base v := by
    intro x
    rw [Voice.smul_apply, Voice.sum_apply]
    simp only [Voice.smul_apply, Pin.base_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split
    · exact h _
    · rw [mul_zero, hs x ‹_›]
  refine (Pin.width_mono he).trans ?_
  simp only [map_smul, map_sum, Pin.width_base, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left
    (summable_dust.sum_le_tsum s fun _ _ => (dust_pos _).le) hr

variable [Balance] {n : ℕ} {a : K}

lemma cap_kills (hr : 0 ≤ r) (ha : ∀ x, x.abv a ≤ cap n p r x)
    (hp : Pin.width p + r * drift < 0) : a = 0 := by
  by_contra hn
  have hi : Pin.width (flake a - (n.factorial:ℝ) • p) ≤ n.factorial * r * drift := by
    apply width_le_drift (mul_nonneg (fac_pos _).le hr)
    intro x
    rw [Voice.sub_apply, Voice.smul_apply]
    have hx : flake a x ≤ n.factorial * (p x + r * speck x) :=
      Real.exp_le_exp.mp (by rw [flake_exp hn]; exact ha x)
    linarith
  rw [map_sub, width_flake, map_smul, smul_eq_mul] at hi
  linarith [mul_neg_of_pos_of_neg (fac_pos n) hp]

lemma dark {μ : Type} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F : GField} {l h : μ → ℝ} (hp : Pin.width p < 0) : book u F p l h = ⊥ := by
  have hd : 0 < drift + 1 := by linarith [drift_nonneg]
  obtain ⟨r,hr,h'⟩ := exists_between (div_pos (neg_pos.mpr hp) hd)
  rw [lt_div_iff₀ hd] at h'
  apply bot_unique
  intro z
  induction z using Germ.inductionOn
  intro hz
  refine Germ.coe_eq (g := 0) |>.mpr ?_
  filter_upwards [(mem_bound hu).mp (book_bound hz) r hr] with _ hn
  ext e
  rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero]
  exact cap_kills hr.le (fun _ => hn _ _) (by linarith)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
