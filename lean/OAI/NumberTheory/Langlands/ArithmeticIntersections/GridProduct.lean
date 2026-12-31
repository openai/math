module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.RealGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.SkyExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Selectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyFinish

/-!
# Supplement: spectral inequality for two arrays

We only need squares in the proof of the energy theorem.
Here we also record the two-array inequality of modes:mass,
by the same argument as `Exact.q_mul`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory SpecSky
open scoped Analysis.Langlands.Frobenius Real Topology ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

/-- Spectral quadratic form restricted to a finite grid.
The weight uses Fourier matrices as coordinates, so includes dimension. -/
@[expose] public def gridForm (M : UDual G → Measure ℝ) (T : Finset (StarIndex G))
    (x : Grid G) : ℝ :=
  ∑ p ∈ T, (1 / (4*π) * p.1.dim * (M p.1).real {p.2}) * ‖x p‖ ^ 2

variable [T2Space G] [SecondCountableTopology G]
  {s : SpecSky E S h} {T : Finset (StarIndex G)} {x y : Grid G}

private lemma selected_mul (hx : s.Achievable x) (hy : s.Achievable y) :
    s.q (y * x) ≤ s.q x * s.q y := by
  obtain ⟨f,hf,fe,xf⟩ := hx.regularize
  obtain ⟨g,hg,ge,yg⟩ := hy.regularize
  refine le_of_tendsto_of_tendsto' (xf.mul_left yg.drifts).q (xf.q.mul yg.q) (fun n ↦ ?_)
  have le : (E (stir (f n) (g n)) : EReal) ≤ ↑(E (f n) * E (g n)) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (s.input.conv (f n).isSignal (f n).nonneg (fe n) (g n).isSignal (g n).nonneg (ge n))
  have h := s.exact_energy
  rw [h.bright ((hf n).stir_left _), spec_stir, EReal.coe_ennreal_mul,
    h.bright (hf n), h.bright (hg n), ← EReal.coe_mul] at le
  exact_mod_cast le

/-- Two-array inequality (modes:mass).
Convolution x then y gives matrix product y * x (y on the left). -/
public theorem IsSpectralEnergy.grid_mul (he : IsSpectralEnergy E S h)
    (hx : RealGrid x) (hy : RealGrid y) (sx : Supported x T) (sy : Supported y T) :
    gridForm (modeMeasure S h) T (y * x) ≤
      gridForm (modeMeasure S h) T x * gridForm (modeMeasure S h) T y := by
  let := signedTheory
  obtain ⟨s⟩ := he.sky
  -- Identify our measures, as in modesTheory.
  have pairs := (s.exact_energy.finish s.heavy).2.1
  have hM : modeMeasure S h = s.M :=
    funext fun X => (pairs X).eq_spectralMeasure.symm
  rw [hM]
  have form {a : Grid G} (ha : Supported a T) : gridForm s.M T a = s.q a :=
    (ha.sum_q s).symm
  have sp : Supported (y*x) T :=
    fun p hp ↦ by rw [Pi.mul_apply, sx p hp, mul_zero]
  rw [form sp, form sx, form sy]
  have select {a} (ha : RealGrid a) (sa : Supported a T) : s.Achievable a :=
    s.selects a _ ha
      (fun p hp ↦ sa p (fun h ↦ hp (subset_close T h))) (closed_close T)
  exact selected_mul (select hx sx) (select hy sy)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
