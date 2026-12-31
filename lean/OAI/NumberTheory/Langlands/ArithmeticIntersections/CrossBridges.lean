module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Contact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelCorr

/-!
# Extra cross-term bridges

Two supplementary comparisons for navigating Part III:
* mixed inequality (zero base) on signals on the line, in the scalar time-kernel notation;
* local contact cost recovered from the jump measure.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup Multiplicative
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

section Scalar

-- Lift to TimeGroup, forgetting label.
local notation "lineLift" => (fun u : ℝ → ℝ => fun z : TimeGroup G => u (toAdd (Prod.fst z)))

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
lemma isSignal_lineLift {u} (hu : IsSignal u) : IsSignal (lineLift u) := by
  refine hu.comp (φ := fun z : TimeGroup G => z.1.toAdd) (by fun_prop) ?_
  have ht : IsCompact (tsupport u : Set (Multiplicative ℝ)) := hu.hasCompactSupport
  refine (ht.prod (isCompact_univ (X := G))).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal
  · intro z hz
    exact ⟨subset_closure hz, Set.mem_univ _⟩
  · exact (isClosed_tsupport u).prod isClosed_univ

lemma rawCross_scalar [∀ p, IsProbabilityMeasure (h p)] {u v}
    (hu : IsSignal u) (hv : IsSignal v) :
    rawCross S h (lineLift u) (lineLift v) = scalarCross S u v := by
  rw [scalarCross, ← Complex.ofReal_re (rawCross ..),
      ← rawKernel_mulCorr S h (isSignal_lineLift hu) (isSignal_lineLift hv)]
  apply congrArg
  refine rawKernel_eq_scalar S h ?_ _ fun z => ?_
  · exact ((isSignal_lineLift hu).mulCorr (isSignal_lineLift hv)).map Complex.continuous_ofReal (by simp)
  rw [mulCorr_real]
  congr 1
  simpa only [probReal_univ, one_smul] using!
    integral_fun_fst (μ := volume) (ν := haarProb G)
      (fun y : Multiplicative ℝ => u y.toAdd * v (y.toAdd + z.1.toAdd))

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} (he : IsSpectralEnergy E S h)

include he

/-- `scalar:disjoint`, also for supports disjoint a.e. -/
lemma IsSpectralEnergy.scalar_disjoint {u v} (hu : IsSignal u) (hv : IsSignal v)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : ∀ᵐ x ∂volume, u x * v x = 0) :
    (E (lineLift (u + v)) : EReal) ≤ E (lineLift u) + (E (lineLift v) : EReal)
      + scalarCross S u v := by
  let := he.prob
  rw [← rawCross_scalar (h := h) hu hv]
  have hp : MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst
  have := he.mixed IsSignal.zero (isSignal_lineLift hu) (isSignal_lineLift hv)
    le_rfl (fun _ => hu0 _) (fun _ => hv0 _)
    (hp.quasiMeasurePreserving.tendsto_ae.eventually huv)
  rw [zero_add, zero_add, he.zero] at this
  simpa only [EReal.coe_ennreal_zero, add_zero] using! this

/-- Thus standalone scalar spectrum hypotheses. -/
lemma IsSpectralEnergy.scalar_energy :
    ScalarEnergy S (fun u => E (lineLift u)) ∧
    ∀ u, 0 < u → E (lineLift (pulse (1/2) u)) ≠ ∞ := by
  refine ⟨⟨he.zero, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu hu0 c hc
    rw [ENNReal.ofReal_pow hc, ENNReal.ofReal_eq_coe_nnreal hc]
    exact he.smul (isSignal_lineLift hu) (fun _ => hu0 _) ⟨c, hc⟩
  · intro u hu hu0 x
    exact he.mul_right (isSignal_lineLift hu) (fun _ => hu0 _) (ofAdd x, 1)
  · intro u v hu hu0 hv hv0 huv
    refine he.scalar_disjoint hu hv hu0 hv0 (Filter.Eventually.of_forall fun x => ?_)
    by_contra! hn
    exact Set.disjoint_left.mp huv
      (subset_tsupport u (left_ne_zero_of_mul hn)) (subset_tsupport v (right_ne_zero_of_mul hn))
  · intro u hu
    simpa only [pulse, one_div_mul_eq_div] using (he.cap u hu).ne

end Scalar

/-- Thus the local intersection term `transfer:B` (`bill`,
via `Tape.Label.bill_eq`) is read off from the positive slices of the jump measure
acting on signal correlations. -/
lemma IsLieWave.contact_slices {W} (hw : IsLieWave S h W) {p} (hp : p ∉ S) (f : Profile G) :
    let Ω (j : ℕ+) := W.Ω.restrict {z | z.1.toAdd = primeTime (p, j)}
    let C (a) (z) := f.signal z * f.signal (z * a)
    let c (a) := ∫ z, C a z ∂kappa G
    contactLaw p (h p) f = (∑' j, ∫ a, c a ∂Ω j) ∧
    (∀ a, Integrable (C a) (kappa G)) ∧
    (∀ j, Integrable c (Ω j)) ∧
    (Function.support fun j => ∫ a, c a ∂Ω j).Finite := by
  intro Ω C c
  let := hw.spectrum.prob
  have hf := f.signal.isSignal
  have ce : c = mulCorr (kappa G) f.signal f.signal := by
    funext a
    rw [mulCorr_real]
  have cs : IsSignal c := ce ▸ hf.mulCorr hf
  have e j : ∫ a, c a ∂Ω j = primeTerm S h f.signal f.signal (p, j) := by
    unfold Ω
    rw [hw.prime _ hp, integral_smul_measure, ENNReal.toReal_ofReal (primeWeight_pos _).le,
      mapOrZero_eq_map (by fun_prop), integral_map (by fun_prop) cs.measurable.aestronglyMeasurable, primeTerm,
      Set.indicator_of_mem (show (p, j).1 ∈ Sᶜ from hp), ce]
    rfl
  simp only [e]
  refine ⟨?_, fun a => ?_, fun j => ?_, ?_⟩
  · rw [tsum_primeTerm_eq, Set.indicator_of_mem (show p ∈ Sᶜ from hp)]
  · exact (hf.mul (hf.comp_homeomorph (Homeomorph.mulRight a))).integrable
  · unfold Ω
    rw [hw.prime _ hp]
    exact cs.integrable.smul_measure ENNReal.ofReal_ne_top
  · have i : Function.Injective fun j : ℕ+ => (p, j) := fun _ _ e => congrArg Prod.snd e
    exact (finite_support_primeTerm S h hf hf).preimage i.injOn

end OAI.NumberTheory.Langlands.ArithmeticIntersections
