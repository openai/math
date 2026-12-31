module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PriceFuse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Echo

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.GroupTheory.Langlands.FiniteCentral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateArch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.CorrStep
import OAI.NumberTheory.Langlands.IsCorrInput.CorrWeight

/-!
# Second tape price theorems

Readout of Paper 1 `price:ordinary` and `price:active`.

- From paired ramps (as obtained by fixed restriction), get the second
  slots: determined by pairing and rank continuity. They satisfy the
  activation criterion.
- On any active slots, pricing and aperture conclusions in full.
- For smooth profiles, the price is also given by the completed Artin
  explicit formula evaluated at the autocorrelation.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open GroupTheory.Langlands

open First

/-- Wave distribution on the autocorrelation (`price:wave`):
pole-minus-zero side conventions. Apply on profiles with good tracks. -/
def echoTrace {F : GField} (f : Profile F.G) : ℂ :=
  ∑' ρ : UDual F.G, (artinExplicit ρ.char).trace (modeTest (echo f) ρ)

/-- Claims at active tapes. -/
structure TapeLaws {R : Arith} {F : GField} (A : Palette R F)
    (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut) : Prop where
  prices : Priced F X r w P
  aperture (v) : Aperture A X r w P v
  cluster (v) : ClusterLaw A X w P v
  spectrum : 0 < r → 0 < w → IsSpectrum (ramPrimes F) (frobLaw F)


structure SecondPrices : Prop where
  second {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
      {B : Base} [B.Regular] [B.R.Full] {n} {m : o.Axes} {W : o.Width}
      {X : B.R.Bundle} {P : ScorePair (M.Slab (T.K n) m W) X.Cut} :
    M.Full → 0 < m.ρ → 0 < W.w → X.Neutral →
    (M.reed (T.K n) m W).Admits P → P.Resonant (M.ar n) _ (B.pal (T.K n)) X →
      B.R.Ambient ∧ (B.pal (T.K n)).Good ∧
        ∃ E : Reed (T.K n) X.Cut,
          (M.reed (T.K n) m W).Sync E P ∧ E.Full (P.ratio * m.r (T.K n)) W.w ∧
          IsActive (B.pal (T.K n)) X (P.ratio * m.r (T.K n)) W.w E.slot

  active {R : Arith} [R.Ambient] {F : GField} {A : Palette R F}
      {X : R.Bundle} {r w : ℝ} {P : Profile F.G → X.Cut} :
    A.Good → IsActive A X r w P → TapeLaws A X r w P

  smooth {F : GField} (f : Profile F.G) :
    (∀ g, ContDiff ℝ ∞ (fun x => f (Multiplicative.ofAdd x,g))) → TrackGood f
  comparison : ArtinComparison
  wave {F : GField} (w : ℝ) {f : Profile F.G} :
    IsSpectrum (ramPrimes F) (frobLaw F) → TrackGood f →
      (echoTrace f).im = 0 ∧
      price F w f = ((w * f.moment - (echoTrace f).re / 2 : ℝ) : EReal)


open Arith Set Multiplicative

private lemma corr_of_smooth {f : ℝ → ℝ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) : IsCorrInput f := by
  obtain ⟨r,hr⟩ := Metric.isBounded_iff_subset_ball (0:ℝ) |>.mp hc.isBounded
  let g := (Ioc (-r) r).indicator (fun _ => (1:ℝ))
  have hg : IsCorrInput g := by
    apply IsCorrInput.of_step _ ((Step.mem_Ioc ..).extend_indicator (.const _))
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((support_indicator_subset ..).trans Ioc_subset_Icc_self)
  have e : (fun x => f x • g x) = f := by
    funext x
    by_cases h : f x = 0
    · simp [h]
    have : |x| < r := by simpa using hr (subset_closure (show x ∈ Function.support f from h))
    simp [g,indicator_of_mem (show x ∈ Ioc (-r) r from ⟨(abs_lt.mp this).1,(abs_lt.mp this).2.le⟩)]
  exact e ▸ hg.weight (ContDiff.locallyLipschitz (hf.of_le (by simp)))


theorem second_prices_of [PricingTheory] [ApertureTheory] [ArtinComparison]
    [HaveTiltTrick] [HaveCanSpec] [HaveGroupingKit] [Win.RoomAPI] [FirstTests] :
    SecondPrices where
  second hf hm hw hn ha hr := by
    obtain ⟨E,he,hs⟩ := ha.exists_sync (hf.toSlots.valid hm hw)
    exact ⟨ambient, standardGood _, E, hs, he,
      Relay.active ⟨hf.toMedium,hm,hw,hn,hr,he,hs⟩ hf le_rfl⟩
  active hg h := ⟨h.priced hg,h.aperture hg,h.cluster hg,h.spectrum hg⟩
  smooth {F} f hf g := by
    have hc : HasCompactSupport (fun x => f (ofAdd x,g)) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (f.hasCompactSupport.image (show Continuous
          (fun z : TimeGroup F.G => z.1.toAdd) from continuous_fst))
      exact fun x hx => ⟨(ofAdd x, g), subset_closure hx, rfl⟩
    exact ((corr_of_smooth hc (hf g)).exp_weight (1/2)).lipschitz_comp
      Complex.isometry_ofReal.lipschitzWith Complex.ofReal_zero
  comparison := inferInstance
  wave {F} w {f} hs hf := by
    have hb := bills_echo hf hs
    have : Finite (UDual F.G) := finiteUDual_of_finite
    let := Fintype.ofFinite (UDual F.G)
    rw [echoTrace,
      ← tsum_congr (fun ρ => ArtinComparison.wave hs matches_frob ρ
        (isWeilTest_modeTest (weil_echo hf) ρ)),
      sum_wave_echo hb, price_eq _ _ hb.finite, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by congr 1; ring⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
