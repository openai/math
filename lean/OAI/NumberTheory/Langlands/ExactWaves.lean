module

public import OAI.NumberTheory.Langlands.LProfile.Coord
public import OAI.NumberTheory.Langlands.TimeMode.ModeCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum

/-!
# Exact waves

Input for the volume argument (P2 §44, exact-wave adaptation). Also
a positive null wave (for mixed slots).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open scoped ENNReal
open ArithmeticIntersections
open _root_.MeasureTheory TimeGroup Filter Topology
open scoped NNReal Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace LProfile

/-- Spectral cost on truncations, and its limit. -/
structure HasEnergy (P : LProfile G) (M : UDual G → Measure ℝ) (c : ℝ≥0∞) : Prop where
  lt_top (T : ℝ) : spectralEnergy M (fun z => (P.trunc T).signal z) < ∞
  tendsto : Tendsto (fun T => spectralEnergy M (fun z => (P.trunc T).signal z))
    atTop (𝓝 c)

end LProfile

namespace FundamentalCurve

/-- The geometric part of exact waves, excluding any reference to the spectrum. -/
structure ExactWaves (p : TimeMode G) (W : LProfile G → Prop) : Prop where
  zero : W 0
  add {P Q} : W P → W Q → W (P + Q)
  smul (r : ℝ≥0) {P} : W P → W (r • P)
  right {P} : W P → ∀ z, W (P.right z)
  rev {P} : W P → W P.rev
  continuous {P} : W P → Continuous P
  onto {X : p.Mat} : X ∈ p.alg → ∃ P, W P ∧ P.coord p = X
  slack {P} : W P → ∀ {ε : ℝ}, 0 < ε →
    ∃ N, W N ∧ N.coord p = 0 ∧ N.mass < ε ∧ N.moment < ε ∧ (∀ z, 0 < N z) ∧
      ∃ T : ℝ, ∀ z, T ≤ |z.1.toAdd| → P z < N z

/-- Cost of waves. Frobenius norm here is *unnormalized*. -/
def ExactEnergy (M : UDual G → Measure ℝ) (p : TimeMode G) (W : LProfile G → Prop) : Prop :=
  ∀ ⦃P⦄, W P → P.HasEnergy M
    (ENNReal.ofReal (p.cost M * (‖P.coord p‖ ^ 2 / p.dim)))

/-- Existence of a positive wave of zero limiting cost. -/
def NullEnergy (M : UDual G → Measure ℝ) : Prop :=
  ∃ N : LProfile G, Continuous N ∧ (∀ z, 0 < N z) ∧ N.HasEnergy M 0

/-- Waves for a spectrum. -/
structure Waves (M : UDual G → Measure ℝ) : Prop where
  nullEnergy : NullEnergy M
  waves (p : TimeMode G) : 0 < p.cost M → ∃ W, ExactWaves p W ∧ ExactEnergy M p W
  projection (p : TimeMode G) :
    ∃ X ∈ p.alg, star X = X ∧ X * X = X ∧
      (X.trace = 1 ∨ (p.SelfDual ∧ X.trace = 2))

class ExactWavesTheory : Prop where
  of_spectrum {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} :
    IsSpectrum S h → Waves (modeMeasure S h)

end FundamentalCurve

open scoped Real

lemma exists_pos_timeChar_eq_one (t : ℝ) :
    ∃ x : ℝ, 0 < x ∧ timeChar t (.ofAdd x) = 1 := by
  have aux (s : ℝ) (hs : 0 < s) : timeChar s (.ofAdd (2 * π / s)) = 1 := by
    rw [timeChar_apply, ← Complex.exp_two_pi_mul_I]
    congr 1
    change Complex.I * s * (↑(2 * π / s) : ℂ) = _
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact ⟨_, by positivity, aux t ht⟩
  · exact ⟨1, by norm_num, by simp⟩
  · replace ht := neg_pos.mpr ht
    refine ⟨2 * π / -t, by positivity, ?_⟩
    simpa using congrArg (starRingEnd ℂ) (aux _ ht)

lemma frequently_timeChar_eq_one (t : ℝ) :
    ∃ᶠ x in atTop, timeChar t (.ofAdd x) = 1 := by
  obtain ⟨x, hx, h⟩ := exists_pos_timeChar_eq_one t
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (a / x)
  exact ⟨n * x, ((div_lt_iff₀ hx).mp hn).le, by rw [← nsmul_eq_mul,
    ofAdd_nsmul, map_pow, h, one_pow]⟩

namespace FundamentalCurve.ExactWaves

variable {p : TimeMode G} {W : LProfile G → Prop}

theorem onto_tiny (h : ExactWaves p W) {X : p.Mat} (hX : X ∈ p.alg)
    {ε : ℝ} (hε : 0 < ε) : ∃ P, W P ∧ P.coord p = X ∧ P.mass < ε := by
  obtain ⟨P, hP, hX⟩ := h.onto hX
  have hl : Tendsto (fun x => √(Real.exp x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_exp_atTop
  obtain ⟨x, hx, hx'⟩ := ((frequently_timeChar_eq_one (-p.2)).and_eventually
    (hl.eventually (eventually_gt_atTop (P.mass / ε)))).exists
  let z : TimeGroup G := (.ofAdd x, 1)
  have hz : p.ρ z = 1 := by simp [p.ρ_apply, z, hx]
  let c := √(scale z)
  have hc : 0 < c := Real.sqrt_pos.2 (scale_pos z)
  let r : ℝ≥0 := ⟨c⁻¹, by positivity⟩
  refine ⟨r • P.right z, h.smul _ (h.right hP _), ?_, ?_⟩
  · rw [LProfile.coord_smul, LProfile.coord_right, p.S_apply, hz, mul_smul_comm,
      mul_one]
    exact (inv_smul_smul₀ hc.ne' _).trans hX
  · rw [LProfile.mass_smul, LProfile.mass_right]
    exact (inv_mul_lt_iff₀ hc).mpr ((div_lt_iff₀ hε).mp hx')

end FundamentalCurve.ExactWaves
end OAI.NumberTheory.Langlands
