module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seed

/-! # Probe readings on one normalized frame -/

@[expose] public noncomputable section

open Set Matrix
open scoped Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Placard

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {S ι J : Type} [Fintype S] [Fintype ι] [Fintype J]
    {X : S → C} (P : Placard X ι)
    (κ : Fin 2 → ℝ) {n : ℕ} (G : FlagChain (Sb (bipro X)) n)
    (D : Fin 2 → Matrix ι J ℝ)

def thumb : State (Test J) :=
  (len C (bipro X))⁻¹ • via D (P.chart.state κ P.e G)

theorem thumb_legal [EnergyTheory.{0}] (hp : P.Regular κ) (hg : P.chart.Good G) :
    Legal (tests _) (P.thumb κ G D) :=
  ((EnergyTheory.legal hp.ax hg).via D).smul
    (inv_nonneg.mpr ((len C).nonneg _))

theorem thumb_correct (hp : P.Regular κ) (hg : P.chart.Good G) :
    Correct κ (P.thumb κ G D) := by
  have h : Correct κ (P.chart.state κ P.e G) := by
    refine ⟨rfl, hp.ax.sym, ?_⟩
    change SeesSym (P.chart.g G)
    intro x y
    have hi (i) : P.chart.θ G i (sym x) = P.chart.θ G i x := by
      simp only [Chart.θ, LinearMap.smul_apply, LinearMap.sub_apply,
        FlagChain.hi, FlagChain.lo, P.chart.deg_sym (hg.reg _)]
    simp [Chart.g_apply, hi]
  exact (h.pull D).smul _


theorem thumb_w (a x) :
    (P.thumb κ G D).w (probe a x) =
      (P.chart.gW G (probe a (D a *ᵥ x))).toReal / len C (bipro X) := by
  rw [div_eq_inv_mul, thumb, via_def]
  change _ * ((P.chart.state κ P.e G).pull (tests J) (substitute D)).w (probe a x) = _
  rw [State.w_pull_formula, ite_eq_left (probe_mem _ _), substitute_probe]
  classical
  change _ * (if probe _ _ ∈ tests ι then _ else _) = _
  rw [ite_eq_left (probe_mem _ _)]

theorem thumb_g (a b x y) :
    (P.thumb κ G D).g (probe a x) (probe b y) =
      P.chart.g G (probe a (D a *ᵥ x)) (probe b (D b *ᵥ y)) / len C (bipro X) := by
  rw [div_eq_inv_mul, ← substitute_probe, ← substitute_probe]
  rfl

theorem thumb_r (a x) :
    (P.thumb κ G D).r (probe a x) =
      let y := probe a (D a *ᵥ x)
      ((P.chart.gW G y).toReal - P.chart.g G y y) / len C (bipro X) := by
  rw [State.r, thumb_w, thumb_g, ← sub_div]

theorem thumb_base_e (a b x y) :
    (P.thumb κ G D).e (probe a x) (probe b y) =
      P.e (probe a (D a *ᵥ x)) (probe b (D b *ᵥ y)) / len C (bipro X) := by
  rw [div_eq_inv_mul, ← substitute_probe, ← substitute_probe]
  rfl


theorem thumb_e_same (hp : P.Regular κ) (a x y) :
    (P.thumb κ G D).e (probe a x) (probe a y) =
      (∑ s, len C (X s) *
        (P.slope s (probe a (D a *ᵥ x)) * P.slope s (probe a (D a *ᵥ y)) -
          κ a * (P.slope s (mix a (D a *ᵥ x) (D a *ᵥ y)))^2)) / len C (bipro X) := by
  rw [thumb_base_e, hp.e_eq, Form.sub_app, cross_probe, ite_eq_left rfl, cov_apply, cov_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem thumb_e_zero (hp : P.Regular κ) {a b}
    (h : ∀ s, 0 < len C (X s) → ∀ z, P.slope s (probe b (D b *ᵥ z)) = 0)
    (x y) :
    (P.thumb κ G D).e (probe a x) (probe b y) = 0 := by
  by_cases hab : a = b
  · subst a
    rw [thumb_e_same _ _ _ _ hp]
    refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun s _ => ?_))
    rcases ((len C).nonneg (X s)).eq_or_lt with z|hs
    · rw [← z, zero_mul]
    have k := h s hs (x+y)
    rw [mulVec_add, probe_add, map_add, map_add, map_smul, h s hs, h s hs] at k
    simp at k
    simp [k, h s hs]
  rw [thumb_base_e, hp.e_eq, Form.sub_app, cross_probe, ite_eq_right hab, sub_zero, cov_apply]
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun s _ => ?_))

  rcases ((len C).nonneg (X s)).eq_or_lt with z|hs
  · rw [← z, zero_mul]
  simp [h s hs]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Placard
