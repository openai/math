module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy

/-! # Tallies from affine energy and edge-price limits -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open ArithmeticIntersections Packet Filter
open scoped Topology ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem tallies_of_energy {M : Age.Score G} {N : Profile G → ℝ → ℝ → ℝ} (n : Market N)
    {h : ℝ → Profile G → ℝ≥0∞} {D : (TimeGroup G → ℝ) → ℝ≥0∞}
    (a : HasAffineHeight h D)
    (s : ∀ f : Age G, D f.sig = ENNReal.ofReal (M.Q f))
    (p : ∀ {f : Profile G}, f.Jordan → ∀ d : ℝ, Tendsto
      (fun e => ENNReal.ofReal (N f e d - e * f.mass)) atTop (𝓝 (h d f))) :
    Tallies M N := by
  intro f hf hc d hd
  have h₀ := sub_nonneg.mpr hd.le
  have h₁ := mul_nonneg h₀ (Age.V_nonneg hf)
  have g : f.toProfile.mass < d := by rwa [Age.mass_toProfile hc hf]
  have t := p f.jordan_toProfile d
  rw [a _ _ g, energyHeight, (funext (Age.signal_toProfile_apply hc hf)),
    Age.moment_toProfile hc hf, Age.mass_toProfile hc hf, s,
    ← ENNReal.ofReal_add h₁ (M.Q_nonneg f)] at t
  have u := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp t
  rw [ENNReal.toReal_ofReal (add_nonneg h₁ (M.Q_nonneg f))] at u
  refine u.congr' ?_
  filter_upwards [eventually_ge_atTop (Age.V f)] with e he
  apply ENNReal.toReal_ofReal
  have b := n.lower f.jordan_toProfile e d
  rw [Age.moment_toProfile hc hf, Age.mass_toProfile hc hf,
    max_eq_left ((Age.V_nonneg hf).trans he),
    max_eq_left ((Age.H_nonneg hf).trans hd.le),
    max_eq_left (sub_nonneg.mpr he),
    max_eq_left h₀] at b
  linarith only [b, h₁]

end OAI.NumberTheory.Langlands.BlochKato.Square
