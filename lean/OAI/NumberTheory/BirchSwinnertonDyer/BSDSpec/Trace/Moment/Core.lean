module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.CoreImpl.CoreImpl

/-! # Moment API -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar Sums Filter
open scoped BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

theorem mean_finite {D : Type} [Group D] [Fintype D]
    (π : Galois K →* D) (hs : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K))) (b : D → ℂ) :
    mean (fun g => b (π g)) = 𝔼 x, b x := by
  exact CoreImpl.mean_finite π hs ho b

theorem cost_lower (K : Type) [Field K] [NumberField K] {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    16 ≤ cost K d m := by
  exact CoreImpl.cost_lower K hd hm

open BSD BSD.Common in
theorem law [Places K] (A B : Points K) (hA : A.IsAV) (hB : B.IsAV) :
    Law (standard K) A B := by
  exact CoreImpl.law A B hA hB

theorem goal : Goal canonical :=
  ⟨fun K _ _ => by
      let := choices K
      exact law,
    elliptic⟩

theorem mixed_rate (A B : Points K) (hA : A.IsAV) (hB : B.IsAV)
    (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d) :
    Rate (aggregate q (mixed A B)) 0 0 (A.homDim B) (cost K d 1) := by
  exact CoreImpl.mixed_rate A B hA hB d hd ha hb

theorem twice_rate (A : Points K) (hA : A.IsAV)
    (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) :
    Rate (aggregate q (twice A)) 0 0 (-(A.tau : ℂ)) (cost K d 1) := by
  exact CoreImpl.twice_rate A hA d hd ha

theorem twice_rate_pi (A : Points K) (hA : A.IsAV)
    {ι : Type} [Fintype ι] (X : ι → Points K) (hX : ∀ i, (X i).IsAV)
    (hi : A.Isogenous (Points.pi X))
    (d : ℕ) (hd : 0 < d) (hx : ∀ i, (X i).dim ≤ d) :
    Rate (aggregate q (twice A)) 0 0 (-(A.tau : ℂ)) (cost K d 1) := by
  exact CoreImpl.twice_rate_pi A hA X hX hi d hd hx

theorem isogenous (A B : Points K) (hA : A.IsAV) (hB : B.IsAV)
    (h : ∀ᶠ v in cofinite, tones A.euler v 1 = tones B.euler v 1) :
    A.Isogenous B := by
  exact CoreImpl.isogenous A B hA hB h

theorem corner_one (A B : Points K) (hA : A.IsAV) (hB : B.IsAV) :
    A.corner B 1 1 = A.homDim B := by
  exact CoreImpl.corner_one A B hA hB

theorem projected_rate (A B : Points K) (e : A.Coeff) (f : B.Coeff) (D E : EulerProduct K)
    (hA : A.IsAV) (hB : B.IsAV) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hD : IsProj A e D) (hE : IsProj B f E) :
    ∃ Z, Rate (aggregate q (fun v => tones D v 1 * conj (tones E v 1) / q v)) 0 0
      (A.corner B e f) Z := by
  exact CoreImpl.projected_rate A B e f D E hA hB he hf hD hE

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
