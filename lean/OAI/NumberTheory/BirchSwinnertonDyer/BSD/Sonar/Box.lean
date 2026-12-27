module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal

/-!
# Sharp-cutoff internal interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Abelian
open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

def step (A : Points K) (y : ℝ) : ℝ :=
  ∑ᶠ i : FinitePrime K × ℕ, if time q i ≤ y then (atom q (tones A.euler) i).re else 0

/-- Remaining correction (after the power of 2) for going from prime-power
cutoffs to product cutoff, scaled for measuring the error. -/
def compensation (A : Points K) (y : ℝ) : ℂ :=
  let x := ∑ᶠ v : FinitePrime K,
    if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0
  y * ((x : ℂ) - stream q (tones A.euler) y - (A.tau : ℂ) / 2 * Real.log 2)

/-- Inputs for the sharp cutoff, without requiring power saving etc. -/
structure EarlyReady (A : Points K) (m : ℂ → ℝ) (d : ℝ) (X : Points ℚ) : Prop where
  good : A.IsAV
  euler : IsEuler A A.euler
  marks : Marks A.euler m
  left (z : ℂ) (hz : m z ≠ 0) : z.re ≤ 0
  center : m 0 = A.rank
  pos : 0 < A.B
  leading : A.euler.HasLeading A.rank A.B
  correction : Tendsto (compensation A) atTop (𝓝 0)
  taut : Cut.Taut m d
  goodX : X.IsAV
  eulerX : IsEuler X X.euler
  sameL (s : ℂ) (hs : 3/2 < s.re) : X.euler.L s = A.euler.L s

lemma Cut.marks_of_same {K' : Type} [Field K'] [NumberField K']
    {E : EulerProduct K} {E' : EulerProduct K'} {m : ℂ → ℝ}
    (same : ∀ s : ℂ, 3/2 < s.re → E'.L s = E.L s)
    (h : Marks E m) : Marks E' m := by
  obtain ⟨Q,hm,l,t⟩ := h
  refine ⟨Q,hm,l.trans ?_,t⟩
  intro z hz
  have e : (fun z => E.L (1+z)) =ᶠ[𝓝 z] (fun z => E'.L (1+z)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact (same _ (by simp; linarith [show 1/2 < w.re from hw])).symm
  rw [logDeriv_apply, logDeriv_apply, e.eq_of_nhds, e.deriv_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
