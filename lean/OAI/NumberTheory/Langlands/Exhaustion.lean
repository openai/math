module

public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.IsotypicReal
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Spectral corollaries and reformulations

Across the full tower, exhaustion by mode pairs (equivalently, real isotypic
spaces) from the Lie levels. Also at a Lie level, the exact multiplicity
formula in extended reals without real conversion.
-/

public section

namespace OAI.NumberTheory.Langlands

open Function ED

theorem TimeMode.inflate_dual {K G : Type*} [Group K] [Group G]
    [TopologicalSpace K] [TopologicalSpace G] (π : K →ₜ* G) (hπ : Surjective π)
    (p : TimeMode G) :
    p.dual.inflate π hπ = (p.inflate π hπ).dual := by
  erw [dual, inflate, inflate, dual]
  refine Prod.ext (UDual.char_injective ?_) rfl
  ext1; simp

/-- Every mode comes from some Lie level. -/
theorem TimeMode.exists_lie {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (p : TimeMode K) :
    ∃ (q : LieQuotient K) (r : TimeMode q.G), r.inflate q.proj q.proj_surjective = p := by
  let q := p.1.urep.lieQuotient
  refine ⟨q, p.exists_inflate_of_ker _ _ (fun k he => ?_)⟩
  have hk : k ∈ p.1.urep.lieQuotient.kernel := (q.proj_eq_one k).mp he
  rw [URep.kernel_lieQuotient] at hk
  exact hk

namespace FundamentalCurve

variable [Division]

namespace Tower.HeightSpectrum

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Hilbert sum over conjugation orbits. -/
theorem pairs (h : T.HeightSpectrum) (L : T.Level) :
    L.heightRep.PairDecomp :=
  letI := h.realizes L
  (Wave.decomp L.heightRep).pairDecomp L.unitary_heightRep

variable [HaveWave] [B.Valid] [T.Valid]

/-- The global summands are precisely those at finite level, counted
once up to inflation (recall TimeMode.exists_lie). -/
theorem map_pair (h : T.HeightSpectrum) (L : T.Level) (p : TimeMode L.K) :
    (L.heightRep.pair p).map (Submodule.inclusion (h.mono L.le_full)) =
      T.heightRep.pair (p.inflate L.proj L.proj_surjective) := by
  have := h.realizes L
  have : Wave.Realizes T.heightRep := h.realizes .full
  let i : L.heightRep →ₗᵢ[ℂ] T.heightRep :=
    ⟨Submodule.inclusion (h.mono L.le_full), fun _ => rfl⟩
  have hi : HilbRep.LevelMap L.proj i := by
    intro z x
    exact Subtype.ext (h.intertwine L.le_full z x (i x) rfl).symm
  have mode (p : TimeMode L.K) :
      (L.heightRep.mode p).map i.toLinearMap =
        T.heightRep.mode (p.inflate L.proj L.proj_surjective) := by
    apply hi.map_mode_eq _ (Wave.decomp _) T.unitary_heightRep
      (Wave.decomp _) L.unitary_heightRep
    apply Nat.cast_injective (R := ENNReal)
    rw [← Wave.freq_eq_mult, ← Wave.freq_eq_mult,
        L.push.freq_eq (p.inflate L.proj L.proj_surjective).1 p.1 (p.1.char_comp _ L.proj_surjective)]
    rfl
  change (L.heightRep.pair p).map i.toLinearMap = _
  rw [HilbRep.pair, Submodule.map_sup, mode, mode, TimeMode.inflate_dual]

end Tower.HeightSpectrum

open ArithmeticIntersections _root_.MeasureTheory
open scoped Real

/-- Multiplicities directly in terms of the energy measure. -/
theorem MotionSpectrum.mass [HaveLevelWave] {R : Arith} [R.NeutralTensor]
    {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
    (h : MotionSpectrum m s close)
    (d : (m.heightRep s close).TimeDecomp) (p : TimeMode G) :
    ENNReal.ofReal ((p.dim : ℝ) / (2 * π)) * modeMeasure m.retainedᶜ m.law p.1 {p.2}
      = d.mult p := by
  let := m.toWave
  obtain ⟨d', hd'⟩ := h.realizes.exists_decomp
  have e : d.mult p = d'.mult p := by
    apply Nat.cast_injective (R := ℝ)
    rw [← h.mult, ← h.mult]
  rw [e, ← hd', HaveLevelWave.freq_level, modeZ, Measure.smul_apply]
  rfl

section Profile

open TimeGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [Division] in
/-- Side conditions for the integrals in spectralEnergy. -/
theorem sample_valid (f : Profile G) (ρ : UDual G) :
    (∀ (t : ℝ) i j, Integrable (fun z : TimeGroup G =>
        (f.signal z : ℂ) * ρ.ρ z.2⁻¹ i j * Complex.exp (Complex.I * t * z.1.toAdd)) (kappa G)) ∧
    Measurable (fun t => ENNReal.ofReal (hsSq (sample (fun z => f.signal z) ρ t))) := by
  constructor
  · intro t i j
    simp_rw [mul_assoc (f.signal _ : ℂ), ← Complex.real_smul]
    apply Profile.integrable_smul_continuous
    have h := ρ.urep.continuous_ρ
    fun_prop
  · have h := continuous_sample f.signal.integrable.ofReal ρ
    unfold hsSq
    fun_prop

end Profile
end FundamentalCurve
end OAI.NumberTheory.Langlands
