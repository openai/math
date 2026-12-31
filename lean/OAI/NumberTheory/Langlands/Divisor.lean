module

public import OAI.NumberTheory.Langlands.HarmonicLaw

public import OAI.NumberTheory.Langlands.FlowLine
public import OAI.NumberTheory.Langlands.FlowLaws
public import OAI.NumberTheory.Langlands.FromWave
public import OAI.NumberTheory.Langlands.EulerData.RegularizationAPI
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.TimeMultLemmas

/-!
# Harmonic multiplicity theorem, P3

The coefficient `E` is any finite-dimensional unitary continuous representation.
Each unitary class has such a representative (`URep.Class.coefficient`). The paper
indexes the same L-function by the dual representation X of E.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve Wave HeckeLFunctions EulerData Complex
open scoped ContDiff

namespace HilbRep

variable {V : HilbRep (Multiplicative ℝ)} {w : ℝ}

lemma HasWeight.exponent_eq (h : V.HasWeight w) (s : ℂ) :
    V.exponent s = if s.re = w then V.lineSpace w s.im else ⊥ := by
  split
  · subst w
    congr
    apply Complex.ext <;> simp
  · exact not_ne_iff.mp (mt h.re_eq ‹_›)

lemma HasWeight.finrank_exponent (h : V.HasWeight w) (s : ℂ) :
    Module.finrank ℂ (V.exponent s) =
      if s.re = w then V.lineDim w s.im else 0 := by
  rw [h.exponent_eq]
  by_cases e : s.re = w
  · rw [ite_eq_left e, ite_eq_left e]; rfl
  · rw [ite_eq_right e, ite_eq_right e]
    simp

end HilbRep

namespace Harmonic

open Analysis.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

section

variable (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

/-- Middle spectrum (with multiplicities). -/
def middle : ℝ → ℕ := (H.flow 1 B E).lineDim (weight 1)

/-- Divisor from actual flow eigenspaces (P3 eq:maindivisor). -/
def divisor (s : ℂ) : ℤ :=
  Module.finrank ℂ ((H.flow 1 B E).exponent s) -
    Module.finrank ℂ ((H.flow 0 B E).exponent s) -
    Module.finrank ℂ ((H.flow 2 B E).exponent s)

variable [MeasurableSpace K] [Wave K] [MassLaws H] (hu : E.Unitary)

include hu in
theorem finite_exponent (d) (s : ℂ) :
    FiniteDimensional ℂ ((H.flow d B E).exponent s) := by
  rw [(H.flow_hasWeight d B E hu).exponent_eq]
  by_cases e : s.re = weight d
  · rw [ite_eq_left e]
    exact (H.lineMass d B E hu _).finite
  · rw [ite_eq_right e]
    infer_instance

theorem even_dim (d) (hd : d ≠ 1) (t : ℝ) :
    (H.flow d B E).lineDim (weight d) t = (E.parameter hu).timeMult (-t) := by
  rw [H.lineDim_even d B E hu hd, URep.Class.timeMult_dual]

theorem middle_freq (t : ℝ) :
    freqSub B (E.parameter hu).dual {t} = H.middle B E t :=
  (H.lineDim_one B E hu t).symm

theorem divisor_eq :
    H.divisor B E = signedSpectrum (H.middle B E) (E.parameter hu).timeMult := by
  funext s
  rw [divisor, signedSpectrum,
    (H.flow_hasWeight 1 B E hu).finrank_exponent,
    (H.flow_hasWeight 0 B E hu).finrank_exponent,
    (H.flow_hasWeight 2 B E hu).finrank_exponent,
    H.even_dim B E hu 0 (by decide), H.even_dim B E hu 2 (by decide)]
  norm_num [weight, middle]
  by_cases h : s.re = 0
  · norm_num [h]
  by_cases h' : s.re = 1
  · norm_num [h']
  simp [h,h']

end

variable [GalCompact K] [Stabilizers K] [FullLocal K]
    [MeasurableSpace K] [Wave K] [CharacterLaw K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : HilbRep (ZF K ι)) [FiniteDimensional ℂ E] (hu : E.Unitary)

/-- P3 thm:trace. -/
theorem trace_formula [FlowLaws H] (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    H.supertrace (KF K ι) E h = (E.parameter hu).euler.trace h := by
  rw [FlowLaws.supertrace _ E hu hh hc, ← CharacterLaw.formula _ h hh hc]
  simp_rw [E.parameter_char_dual hu]

variable [MassLaws H] [FlowLaws H]

theorem spectrum :
    (E.parameter hu).euler.HasSpectrum (H.middle (KF K ι) E) (E.parameter hu).timeMult where
  b_finite := (E.parameter hu).finite_timeMult_support
  m_count := (FlowLaws.law (H := H) 1 _ E hu).count
  trace h hh hc := by
    have ht d := (FlowLaws.law (H := H) d _ E hu).trace hh hc
    rw [← H.trace_formula E hu h hh hc, supertrace, sub_add_eq_add_sub]
    congr 1
    · change _ = poleTerms _ _
      rw [← poleTerm_dual, ← ((ht 0).add (ht 2)).tsum_eq]
      refine tsum_congr (fun t => ?_)
      rw [H.lineDim_even 0 _ E hu (by decide), H.lineDim_even 2 _ E hu (by decide)]
      norm_num [weight]
      ring_nf
    · rw [← (ht 1).tsum_eq]
      norm_num [weight, middle, angFT]

variable [EulerBounds K]

/-- P3 ana:divisor and analytic consequences. -/
theorem analyticLaw (h : SpectralAnalyticTheorem) :
    (E.parameter hu).euler.AnalyticLaw (H.divisor (KF K ι) E) := by
  rw [H.divisor_eq (KF K ι) E hu]
  exact h (EulerBounds.tempered _) (H.spectrum E hu)

/-- The determinant and eta laws of the flow. The even multiplicities here
are those of `even_dim` (note the minus sign on time, canceled in frequencies). -/
theorem determinantEtaLaw (h : DeterminantEtaTheorem) :
    (E.parameter hu).euler.DeterminantEtaLaw (H.middle (KF K ι) E) (E.parameter hu).timeMult :=
  h (EulerBounds.tempered _) (H.spectrum E hu)

end Harmonic

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve Wave HeckeLFunctions FlowRep

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    (H : Harmonic K) [MassLaws H]

theorem twistedFrom_mass (B : OpenSubgroup K) (X : URep (TimeGroup B)) (t : ℝ) :
    Mass (H.twistedFrom B X t) (freqSub B X.cl {t}) := by
  obtain ⟨e⟩ := X.cl_iso.symm
  exact (MassLaws.formula (H := H) 1 B X.cl t).of_equiv (pre e)

variable [GalCompact K] [Stabilizers K] [FullLocal K] [CharacterLaw K] [FlowLaws H]

theorem harmonicLaw : HarmonicLaw H.toHilbRep where
  finite B X t := (H.twistedFrom_mass B X t).finite
  spectrum {_ _ _ ι} X := by
    let Y := X.cl.dual
    have he := H.spectrum Y.coefficient Y.coefficient_unitary
    rw [Y.parameter_coefficient] at he
    have heq : H.twistedMult (KF K ι) X = H.middle (KF K ι) Y.coefficient := by
      ext t
      apply Nat.cast_injective (R := ENNReal)
      rw [HilbRep.twistedMult, (H.twistedFrom_mass _ X t).eq_mass,
        ← H.middle_freq _ _ Y.coefficient_unitary, Y.parameter_coefficient]
      simp [Y]
    rw [heq]
    exact he

end OAI.NumberTheory.Langlands.Harmonic
