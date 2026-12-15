module

public import OAI.NumberTheory.Beal.Calibration.SweepProtocol
public import OAI.NumberTheory.Beal.Calibration.SweepPrime
import OAI.NumberTheory.Transcendence.Arith.Place.Value

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open Sweep OAI.NumberTheory.Transcendence.Arith Filter

variable {g : Rate} {v : FinPlace K}

/-- We can insist on an unramified prime. -/
theorem prime_unramified (K : Type) [Field K] [NumberField K] :
    ∀ᶠ g in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ PrimeOK g v := by
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hb := (eventually_cofinite.mp h).image (fun v => v.resPrime.val)
  obtain ⟨N, hN⟩ := hb.bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  exact ⟨v, of_not_not fun h' => hv.not_ge (hN ⟨v, h', rfl⟩), hp⟩

/-- Tile noise: one residue class mod the square. -/
abbrev tile (v : FinPlace K) : Noise K where
  α := ModO K (v.resPrime.val ^ 2)
  fin := by
    have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
    infer_instance
  play := ModO.rep (RingOfIntegers.basis K)

/-- Containing band. -/
def span (g : Rate) : Band where
  lo := exp (-(g.r 70000))
  hi := exp (g.r 70000)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_self_iff.mpr (g.r_pos _))

theorem span_simple (hp : PrimeOK g v) :
    (span g).hi ≤ v.resPrime.val * (span g).lo := by
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}

theorem Valid.slot_le (hs : s.Valid g) (j : J) :
    (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr ⟨hs.freq_lo j, hs.freq_hi j⟩

theorem Valid.slot_disjoint (hs : s.Valid g) {j k : J} (hne : j ≠ k)
    (hσ : (s.reb j).slot.σ = (s.reb k).slot.σ) :
    Disjoint ((s.reb j).slot.band : Set ℝ) ((s.reb k).slot.band : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j k hne with h | h | h
  · exact h.2 hσ
  · exact hj.2.not_ge (h.trans hk.1)
  · exact hk.2.not_ge (h.trans hj.1)

theorem Valid.slot_injective (hs : s.Valid g) :
    Function.Injective (fun j => (s.reb j).slot) := by
  intro j k h
  change (s.reb j).slot = (s.reb k).slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne (congrArg Slot.σ h)
  rw [h, Set.disjoint_left] at hd
  exact hd (Band.lo_mem _) (Band.lo_mem _)

theorem Valid.spacious (hs : s.Valid g) : 4 * g.r 12000 ≤ s.top := by
  rw [hs.top]
  calc
    _ ≤ g.r 1 * g.r 12000 := by
      gcongr
      exact (by norm_num : (4 : ℝ) ≤ 10^30).trans g.big.le
    _ ≤ g.r 200000 := by rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)

theorem Valid.base_le_top (hs : s.Valid g) : s.base ≤ s.top := by
  rw [hs.top]
  exact hs.base.2.trans (g.r_strictMono.monotone (by decide))

theorem Valid.mix_norm (hs : s.Valid g) (hp : PrimeOK g v)
    (σ : K →+* ℂ) (i : Fin q) (y : s.Assign (tile v)) (a : A) :
    ‖σ (s.mix (tile v) i y a)‖ ≤
      exp (2 * (s.P.leaf a).width + (g.r 10 + 1)) := by
  set M := 2 * (s.P.leaf a).width + g.r 10
  have h : g.r 490000 ≤ M := by
    unfold M
    linarith [(hs.width a).1, g.r_pos 490000, g.r_pos 10]
  change ‖σ ((s.output i y.1 a : K) + ((tile v).vec i y.2 a : K))‖ ≤ _
  rw [map_add, ← add_assoc]
  refine (norm_add_le ..).trans ((add_le_add ((hs.tame a).output ..)
    ((hp.small ..).trans (exp_le_exp.mpr h))).trans ?_)
  change exp M + exp M ≤ exp (M + 1)
  rw [exp_add M 1, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_pos M).le

def error (s : SweepData K q A J) (g : Rate) (c e : ℝ) : ℝ :=
  g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
    (g.r 6000 + g.r (-9_000_000)) * c +
    Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
    e / s.P.angle.ω

/-- The entropy part of the estimate: noisy taps with acceptable errors. -/
def NoiseEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K} (_ : PrimeOK g v)
    {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u),
    ∃ c e : ℝ, 0 ≤ c ∧ s.error g c e ≤ g.r 7500 ∧ s.NoiseBound (tile v) L c e

end SweepData
end OAI.NumberTheory.Beal.Calibration
