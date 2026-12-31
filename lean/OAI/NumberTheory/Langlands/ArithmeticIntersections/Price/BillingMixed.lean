module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Billed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeRows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureFormula
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Profile.StepApprox

/-!
# Energy criterion

After stabilization we have the common height law. We only need
the thin aperture tests at finitely many places at a time. The
mixed inequality follows from the arithmetic bonus in the
**original tape**, through sufficiently thin vertical scaling.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {R : Arith} {F : GField} {X : R.Bundle} {A : Palette R F} {r w : ℝ}
  {P : Profile F.G → X.Cut} {E : (TimeGroup F.G → ℝ) → ℝ≥0∞}

namespace Preprice

variable {f a b : Profile F.G}

lemma dis_scale (hd : (a ⊓ b).mass = 0) (c : ℝ≥0) :
    (c • a ⊓ c • b).mass = 0 := by
  have e : c • a ⊓ c • b = c • (a ⊓ b) := by
    ext z
    exact (mul_min_of_nonneg _ _ c.2).symm
  rw [e, Profile.mass_smul, hd, mul_zero]

variable [Arith.EvalRank]
  (h : Preprice A X r w P) (hg : A.Good) (hr : 0 < r) (hw : 0 < w)
include h hg hw

lemma thin_bonus (hd : (a ⊓ b).mass = 0)
    (v : FinPlace F) (hv : v.ramIdx ℚ = 1) :
    ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, ∀ᶠ H in atTop,
      (A.spec v).excess 0 H X (P (c • f + c • a)) (P (c • f + c • b)) =
        r * (c^2 * overlap v a b) := by
  obtain ⟨x,y,N,hxy,hN,hle⟩ := (f+a+b).exists_slab
  obtain ⟨M,hM,hap⟩ := h.thin v hv (y-x) (sub_pos.mpr hxy)
  filter_upwards [exists_small_scale (f+a+b).mass hw, exists_small_scale N
    (show 0 < M / 4 by positivity)] with c hc hN'
  have fit : FitsThin w x (y-x) (M/4) (c • f + c • a + c • b) := by
    rw [← smul_add, ← smul_add]
    refine ⟨by rwa [Profile.mass_smul], fun z => ?_⟩
    rw [Profile.smul_apply, add_sub_cancel]
    exact ⟨(mul_le_mul_of_nonneg_left ((hle z).trans (Profile.slab_le hN.le z)) c.2).trans hN'.le,
      fun hz => Profile.in_slab hle z (right_ne_zero_of_mul hz)⟩
  filter_upwards [eventually_ge_atTop 0, h.toIsSlots.aperture_thin (hg.spec v) hM
    (hap x) (dis_scale hd c) fit] with H hH e
  have hf := Profile.mass_le_mass (show c • f ≤ c • f + c • a + c • b from
    (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  rw [Arith.Specialization.excess, h.toIsSlots.slot_diamond_inf (dis_scale hd c) fit.1.le, h.slot_rank,
    min_eq_right (hf.trans fit.1.le), Arith.width,sub_zero,max_eq_left hH]
  change crossLen A X P v H _ _ - _ = _
  rw [e,add_sub_cancel_left,overlap_smul_left,overlap_smul_right,sq,mul_assoc]

include hr

lemma profile_mixed (hb : Billed X r w P E) (hd : (a ⊓ b).mass = 0) :
    (E (f+a+b).signal : EReal) + E f.signal ≤
      (E (f+a).signal : EReal) + E (f+b).signal +
        rawCross (ramPrimes F) (frobLaw F) a.signal b.signal := by
  obtain ⟨s,hs,e⟩ := rawCross_overlap a b
  obtain ⟨c,hc,fit,hc'⟩ := (eventually_mem_nhdsWithin.and
    ((exists_small_scale (f+a+b).mass hw).and ((eventually_all_finset s).mpr
      (fun v hv => thin_bonus (f := f) h hg hw hd v (hs v hv))))).exists
  obtain ⟨H,hH⟩ := ((eventually_all_finset s).mpr hc').exists
  rw [← Profile.mass_smul] at fit
  rw [e]
  apply hb.bonus hr f a b hc _ fit
  · simp only [smul_add] at fit ⊢
    rw [← h.toIsSlots.slot_diamond_sup (dis_scale hd c),
      ← h.toIsSlots.slot_diamond_inf (dis_scale hd c) fit.le]
    have := hg.spec
    apply le_trans _ (h.neutral.height_pays hg.coprime A.spec s (fun _ => 0) (fun _ => H) _ _)
    apply le_of_eq
    congr 2
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hH v hv, hg.weight]
    change r * (_ * ((Place.finite v).weight * _)) = _
    ring
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Place.weight_pos _).le (overlap_nonneg ..)

lemma mixed (hb : Billed X r w P E) :
    HasMixed (TimeGroup.kappa F.G) E (rawCross (ramPrimes F) (frobLaw F)) := by
  intro W U V hs ht hr' s t r' hd
  let f := (⟨W,hs,s⟩ : Profile F.G).profile
  let a := (⟨U,ht,t⟩ : Profile F.G).profile
  let b := (⟨V,hr',r'⟩ : Profile F.G).profile
  have he : (a ⊓ b).mass = 0 := by
    rw [Profile.mass_eq_zero_iff]
    filter_upwards [hd] with x hx
    refine le_antisymm ?_ ((a ⊓ b).nonneg _)
    change min (a x) (b x) ≤ 0
    simp [a,b, Profile.profile]
    rcases mul_eq_zero.mp hx with hz|hz <;> simp [hz]
  simpa only [f,a,b,Profile.signal_add,Profile.coe_add,Profile.signal_profile] using
    profile_mixed (f := f) h hg hr hw hb he

variable [R.Ambient] [R.GroupingKit]
variable [EpochTheory] [Packet.Energization] [HaveHorizonFrob]

public theorem spectrum_billing :
    ∃ E, Billed X r w P E ∧ IsSpectralEnergy E (ramPrimes F) (frobLaw F) := by
  obtain ⟨E,hb,hE,hcap⟩ := h.preliminary.billing hg hr hw
  refine ⟨E,hb,hE,?_,prob_frobLaw,h.mixed hg hr hw hb,hcap⟩
  let := (HaveHorizonFrob.finite F).fintype
  exact fun _ => (hasSum_fintype _).summable

variable [ModesTheory.{0}]

lemma gives_spectrum : IsSpectrum (ramPrimes F) (frobLaw F) := by
  obtain ⟨_,_,hE⟩ := h.spectrum_billing hg hr hw
  exact hE.spectrum

omit hr hw in
lemma gives_exact (f : Profile F.G) (fit : f.mass < w) :
    -X.d (P f) = (r : EReal) * Price.price F w f := by
  rcases h.mult_nonneg.eq_or_lt with hz|hp
  · have top : P f = ⊤ := by
      refine eq_of_le_of_rk_ge le_top ?_
      rw [h.toIsSlots.rk_top, h.toIsSlots.rk_slot, ← hz, zero_mul, zero_mul]
    rw [top,Arith.Bundle.d_top,h.neutral.deg,← hz,EReal.coe_zero,zero_mul,neg_zero]
  · obtain ⟨E,hb,hE⟩ := h.spectrum_billing hg hp (f.mass_nonneg.trans_lt fit)
    rw [← h.neutral.coe_height,hb.pays _ fit,energyHeight,
      hE.eq_spectralEnergy f.signal.isSignal f.signal.nonneg,
      EReal.coe_ennreal_mul,EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_ofReal,max_eq_left hp.le,
      max_eq_left (mul_nonneg (sub_nonneg.mpr fit.le) f.moment_nonneg)]
    rfl

end Preprice

public theorem pricingTheory_of [Arith.EvalRank] [EpochTheory] [Packet.Energization]
    [HaveHorizonFrob] [ModesTheory.{0}] [ArchPriceTheory]
    (g : ∀ R : Arith, R.GroupingKit) :
    PricingTheory where
  preprice h := h.preprice
  price {R} _ {_ _ _ _ _ _} h hg :=
    letI := g R
    ⟨priced_of_exact h.mult_nonneg
      (fun hr hw => ArchPriceTheory.formula _ (h.gives_spectrum hg hr hw)) (h.gives_exact hg),
      fun hr hw => h.gives_spectrum hg hr hw⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
