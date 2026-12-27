module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Lasso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Joint


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common P4 SampleSeed
open scoped _root_.Matrix

variable {E : EC ℚ} {n : ℕ} (hn : 0 < n)
    {R : Symbol ((ell E).obj n)}
    (hb : R.Backed) (hk : R.BK) (hne : star R.arch ≠ R.arch)

include hn hb hk hne

public theorem proportional {X : Symbol ((ell E).obj n)} (hx : X.Backed) (hxk : X.BK) :
    ∃ (a : ℚ) (w : ((ell E).obj n).ι → ℚ),
      ((ell E).obj n).conj.castInt ℚ *ᵥ w = w ∧ X = a • R + Symbol.loop _ w := by
  exact EC.line_prop hn hb hk hne hx hxk

omit hn hk in
public theorem arch (x : ((ell E).obj n).ι → ℂ)
    (hx : ((ell E).obj n).conj.castInt ℂ *ᵥ x = star x) :
    ∃! a : ℝ, star (x - (a : ℂ) • R.arch) = x - (a : ℂ) • R.arch := by
  exact EC.line_arch hb hne x hx

public theorem finite (p : Nat.Primes) (z : GalAbs ℚ → ((ell E).obj n).ι → ℚ_[p])
    (hz : Continuous z)
    (hc : ∀ g h, z (g*h) = z g + ((ell E).obj n).actQ p g *ᵥ z h)
    (hkz : z ∈ ((ell E).obj n).dwells p) :
    ∃! a : ℚ_[p], ∃ w, ∀ g, z g - a • R.z p g = ((ell E).obj n).actQ p g *ᵥ w - w := by
  exact EC.line_finite hn hb hk hne z hz hc hkz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span
