module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Readout
public import OAI.NumberTheory.Langlands.PriceArchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsActive.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.ScalarMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.RatAPI
import Mathlib.Tactic.FieldSimp

/-!
# Derive scalar readouts from pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Price Hub TimeGroup _root_.MeasureTheory

private lemma mass_bound {F : GField} (B : Box 0.54) (s : Set F.G) :
    (B.colored s).mass ≤ B.mass := by
  rw [Box.colored, Box.mass_bar]
  exact mul_le_of_le_one_right B.mass_pos.le (measureReal_le_one)

private lemma moment {F : GField} (B : Box 0.54) (s : Set F.G) :
    (B.colored s).mass * (B.band.moment / B.band.len) = (B.colored s).moment := by
  have ne := B.band.len_pos.ne'
  rw [Box.colored, Box.moment_bar, Box.mass_bar, Box.mass, Box.moment]
  field_simp

private lemma band_bound (I : FBand 0.54) : I.moment ≤ I.len * I.upper := by
  have h := Real.add_one_le_exp (I.lo - I.hi)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  dsimp [FBand.len, FBand.upper, FBand.lower, FBand.moment]
  linarith

private lemma one_log (I : FBand 0.54) : 1 ≤ Real.log (2 / I.len) := by
  rw [← Real.exp_le_exp, Real.exp_log (div_pos (by norm_num) I.len_pos),
    le_div_iff₀ I.len_pos]
  exact (mul_le_mul Real.exp_one_lt_d9.le I.len_le I.len_pos.le (by norm_num)).trans
    (by norm_num)

private lemma to_strip {F : GField} (B : Box 0.54) (s : Set F.G) (w : ℝ) :
    (1 * (B.colored s).moment * (w + B.age * rate F B.band.len)) ≤
      w * (B.colored s).moment + stripConstant F * B.band.upper * B.age ^ 2 *
        B.band.len * Real.log (2 / B.band.len) := by
  let L := Real.log (2 / B.band.len)
  have lo : 1 ≤ L := one_log B.band
  have estimate : rate F B.band.len ≤ stripConstant F * L := by
    rw [stripConstant, add_mul]
    have bd : Real.log (NumberField.rootDiscr F) / 2 ≤
        |Real.log (NumberField.rootDiscr F)| * L :=
      le_trans (by
          linarith [le_abs_self (Real.log (NumberField.rootDiscr F)),
            abs_nonneg (Real.log (NumberField.rootDiscr F))])
        (le_mul_of_one_le_right (abs_nonneg _) lo)
    rw [rate, add_comm]
    exact add_le_add le_rfl bd
  rw [one_mul, mul_add, mul_comm _ w]
  refine add_le_add le_rfl ?_
  have hm : (B.colored s).moment ≤ B.age * (B.band.len * B.band.upper) := by
    rw [Box.colored, Box.moment_bar]
    exact (mul_le_of_le_one_right B.moment_pos.le (measureReal_le_one)).trans
      (mul_le_mul_of_nonneg_left (band_bound _) B.pos.le)
  calc
    _ ≤ (B.age * (B.band.len * B.band.upper)) * (B.age * (stripConstant F * L)) :=
      mul_le_mul_of_nonneg hm (mul_le_mul_of_nonneg_left estimate B.pos.le)
        (by rw [Box.colored, Box.moment_bar]
            exact mul_nonneg B.moment_pos.le measureReal_nonneg)
        (mul_nonneg B.pos.le (mul_nonneg (by unfold stripConstant; positivity)
          (zero_le_one.trans lo)))
    _ = _ := by unfold L; ring

private lemma exp_int_mul (j : ℤ) (x : ℝ) :
    Real.exp (j * x) = Real.exp x ^ j := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_intCast]
    using Complex.exp_int_mul (x : ℂ) j

variable {R : Arith} {w : ℝ} {x : Hub R}
variable [ApertureTheory]

private theorem fieldReads [PricingTheory] [ArchPriceTheory] [R.Ambient]
    {F : GField} {a : Palette R F} (ha : a.Good) (hx : IsActive a x.X 1 w (x.slot F)) :
    FieldReads x F a w where
  slot := hx.toIsSlots
  height f hf := by simpa using (hx.priced ha).exact_price f hf
  spectrum := hx.spectrum ha one_pos
  aperture := hx.aperture ha
  rational B s := by
    rw [← Arith.Bundle.d_ne_bot]
    intro h
    have bd := hx.colored_upper ha B s (B.band.len_le.trans (by norm_num))
    rw [h, EReal.neg_bot] at bd
    exact not_lt_of_ge bd (EReal.coe_lt_top _)
  strip B s := (hx.colored_upper ha B s (B.band.len_le.trans (by norm_num))).trans
    (EReal.coe_le_coe_iff.mpr (to_strip _ _ _))
  color_cost B s hw := by
    rw [hx.slot_rank, min_eq_right ((mass_bound B s).trans hw), one_mul, moment]
    simpa using hx.colored_upper ha B s (B.band.len_le.trans (by norm_num))

private theorem sectorReads
    {F : GField} {a : Palette R F} (ha : a.Good) (hx : IsActive a x.X 1 w (x.slot F))
    (v : FinPlace F) (l r : ℝ) :
    SectorReads x F a w v l r := by
  have K := hx.cluster ha v
  have sl (B : Box 0.54) : B.band.len ≤ logPrime v.p :=
    B.band.len_le.trans (tapeBandwidth_lt_logPrime _).le
  constructor
  · intro B hw ι keys s h
    exact ((K.orbitSplit l r).colors keys s B (sl _) h ((mass_bound ..).trans hw)).1
  · intro B C j s t g hw hw' hs ht hb thin d
    refine K.cluster (j := -j) ?_ (sl _) ((mass_bound ..).trans hw') ((mass_bound ..).trans hw)
    refine ClusterCross.mk_clusters hb thin ?_ ?_
    · intro α hα β hβ
      have a₀ : Matched v 0 g α := (matched_zero ..).mpr (hs hα)
      have b₀ : Matched v 0 (g * v.arFrob ℚ ^ j) β := (matched_zero ..).mpr (ht hβ)
      simpa only [neg_zero, zero_add, add_zero] using
        (a₀.symm.trans (matched_frob v j g)).trans b₀
    · rw [exp_int_mul, exp_logPrime]
      exact d.trans_eq (by ring)

  · intro B C g τ hτ hw hw' hb thin d
    refine K.cluster (j := -0) ?_ (sl _) ((mass_bound ..).trans hw') ((mass_bound ..).trans hw)
    refine ClusterCross.mk_neg (by simpa using hb) (by simpa using thin) ?_
    intro α hα β hβ
    rw [Set.mem_singleton_iff] at hα hβ
    rw [hα, hβ]
    rintro (k|k)
    · exact absurd rfl k
    · have mat : Matched v 0 g (g * τ) := (matched_zero ..).mpr (by simpa using hτ)
      rw [mat.coeff_zero]
      simpa only [inv_mul_cancel_left, Set.ncard_singleton, Nat.cast_one, mul_one, mul_assoc]
        using d (fun h => k (by rw [h, mul_one]))

variable {A : Palettes R} {K : Set GField}

private theorem read_core [PricingTheory] [ArchPriceTheory] [R.Ambient]
    (ha : A.Good K) (hx : x.Works A K 1 w) : x.Readout A K w := by
  have cluster (p : Nat.Primes) :=
    (hx.active ha.bot).cluster (ha.good ha.bot) (botPrime p)
  constructor
  · exact hx
  · exact fun hF => fieldReads (ha.good hF) (hx.active hF)
  · exact fun hF => sectorReads (ha.good hF) (hx.active hF)
  · intro p l r _ _ _ _ hb part len fit
    exact (((cluster p).orbitSplit l r).partition hb part (by rw [p_botPrime]; exact len) fit).1
  · intro p l r B C j hw hb ht le d
    apply (cluster p).cross (j := j) _ (C.band.len_le.trans (tapeBandwidth_lt_logPrime _).le) hw
    rw [p_botPrime]
    refine ⟨hb, ht, le, d.trans_eq ?_⟩
    have eq : C.band.lower = B.band.lower * (p.val : ℝ)^j := by
      rw [hb, FBand.lower, FBand.shift_lo, Real.exp_add, exp_int_mul, exp_logPrime]
      rfl
    have eqm : min B.band.lower C.band.lower =
        B.band.lower * min 1 ((p.val : ℝ)^j) := by
      rw [eq, mul_min_of_nonneg _ _ B.band.lower_pos.le, mul_one]
    rw [crossDepth, eqm]
    ring

  · intro p l r t B ht hw le d y ρ link
    have : (A.P.spec p).Good := ha.spec ha.bot (botPrime p)
    refine (hx.increment ht hw le d).trans ?_
    have k : (x.X.map y.X ρ).push (x.L (Finsupp.single p t)) ≤ ⊥ := by
      rw [← link.ker]
      simp
    have K := (A.P.spec p).push_sp_le l r x.X y.X ρ k
    rw [Arith.Specialization.sp_bot, Mor.push_le_iff, Mor.pull_bot] at K
    exact K

theorem readoutAPI [PricingTheory] [ArchPriceTheory] : ReadoutAPI where
  read := read_core

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
