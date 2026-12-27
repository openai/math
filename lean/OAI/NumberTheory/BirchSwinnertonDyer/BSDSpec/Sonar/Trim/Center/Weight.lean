module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music.Tray

/-!
# Logarithmic weights in the prime band
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Trace.Sums (aggregate Rate)

lemma weighted {f : FinitePrime ℚ → ℂ} {z : ℂ} {x : ℝ} (h : Rate (aggregate q f) 0 0 z x) :
    Tendsto (fun R => ∑ p ∈ primes R, weight R p * f p) atTop (𝓝 z) := by
  exact Music.weighted h

lemma total_weight :
    Tendsto (fun R => ∑ p ∈ primes R, weight R p) atTop (𝓝 1) := by
  exact Music.total

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center
