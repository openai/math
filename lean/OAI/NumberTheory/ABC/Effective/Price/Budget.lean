module

public import OAI.NumberTheory.ABC.Effective.Params
public import OAI.NumberTheory.ABC.Cost.MarkedSpec
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Effective.Primes
import OAI.NumberTheory.ABC.Cost.FinalNumbers
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ABC.ScaleLogs

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

/-- The jump scale itself, not merely its logarithm, fits. -/
private lemma mstar : p.σ.mstar ≤ p.X := by
  scl unfold [Scale.B] only [p.bounds, p.σ.mstar_le]

/-- Enough separation between cheap labels and target. -/
public lemma height_gap (ℓ : p.primes) :
    p.σ.separation * p.height (some ℓ) ≤ p.height none := by
  rw [Params.height, Params.height]
  scl unfold [Scale.separation, Scale.zeta] only [p.bounds, mstar p, p.σ.mstar_pos]

private lemma threshold : Cost.threshold p.σ ≤ p.X ^ 300 := by
  scl unfold [Cost.threshold, Cost.intercept, Scale.B, Scale.cmask, Scale.zeta]
    only [p.bounds, mstar p, p.σ.mstar_pos, p.σ.log_N_le, p.σ.N_pos]

/-- Layout dimensions meet the marked tensor height criterion. -/
public lemma tall_height (r c d : ℕ) (hr : log r ≤ p.X ^ 5) (hc : log c ≤ p.X ^ 5)
    (hd : log d ≤ p.H ^ 3) (i : p.Label) :
    Cost.threshold p.σ * (1 + log r + log c + log d) ≤ p.height i := by
  have lo : p.T * p.X ^ 995 ≤ p.height i := by
    cases i
    · rw [Params.height]
      scl only [p.bounds]
    · exact le_rfl
  scl only [p.bounds, threshold p, lo, hr, hc, hd,
    Real.log_natCast_nonneg r, Real.log_natCast_nonneg c, Real.log_natCast_nonneg d]

open OAI.NumberTheory.Transcendence.Tensor

/-- Enough primes for the price transfer. -/
public lemma transfer_cost_le_card_primes :
    (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar))) *
      (10 * p.height none) ≤ p.primes.card := by
  rw [Params.height]
  scl only [p.bounds, mstar p, p.σ.mstar_pos, Cost.Final.width p.σ, p.primes_card]

end OAI.NumberTheory.ABC.Effective.Price
