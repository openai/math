module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Priced.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.PriceArchAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Bounds going into and coming out of pricing

* Full apex tests imply the weaker tests for pricing.
* Exact pricing with spectrum gives the more detailed statements,
  including the uniform strip bound, via archimedean pricing.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real _root_.NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "G" => Gal(K/ℚ)

private lemma short_len : 0.54 ≤ log 2 := by linarith [log_two_gt_d9]

lemma PairApex.distant {v : FinPlace K} {m : ℝ → Profile G → Profile G → ℝ} {r w : ℝ}
    (hp : PairApex r (logPrime v.p) (coeff v) (Fits w) m)
    (hv : v.ramIdx ℚ = 1) (hc : ∀ H f g, m H f g = m H g f)
    {a b ℓ : ℝ} (hl : 0 < ℓ) (hs : ℓ ≤ logPrime v.p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hw : b * ℓ ≤ w) :
    DistantTest r (logPrime v.p) (v.arFrob ℚ) ℓ a b 0 m := by
  intro x g H hH hu
  dsimp only
  rw [zero_mul, sub_zero]
  have hb := ha.trans hab
  have fa (y : ℝ) (h : G) : Fits w (leg y ℓ h a) :=
    (mass_leg_le _ _ hl.le ha).trans ((mul_le_mul_of_nonneg_right hab hl.le).trans hw)
  have fb (y : ℝ) (h : G) : Fits w (leg y ℓ h b) :=
    (mass_leg_le _ _ hl.le hb).trans hw
  set h := g * v.arFrob ℚ
  have hm : Matched v 1 g h := by simpa [h] using matched_frob v 1 g
  have hc₁ : coeff v 1 g h = logPrime v.p := by
    simp [hm.coeff_pos_shift (by decide), hv]
  constructor
  · have ht := hp.depth x ℓ g h 1 a b hl hs (.inl (by decide)) ha hab
    rw [Int.cast_one, one_mul, hc₁] at ht
    simpa only [mass_leg _ _ hl.le ha] using ht.base (fa ..) (fb ..) hH hu
  · have ht := hp.depth (x + logPrime v.p) ℓ h g (-1) a b hl hs (.inl (by decide)) ha hab
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, add_neg_cancel_right, exp_add,
      mul_assoc] at ht
    rw [coeff_swap] at hc₁
    rw [Int.cast_one, one_mul] at hc₁
    rw [hc₁] at ht
    rw [hc]
    simpa only [mass_leg _ _ hl.le ha] using ht.base (fa ..) (fb ..) hH hu

/-- Band evaluation from the general formula. -/
lemma intercept_leg_of_arch {φ : K →+* ℂ} {c : G} (hc : ComplexEmbedding.IsConj φ c)
    (h : ∀ f : Profile G, TrackGood f →
      intercept K f + (∑' v : FinPlace K, (Place.finite v).weight * overlap v f f) / 2 =
        archCost K c f)
    (x ℓ t : ℝ) (g : G) (hl : 0 < ℓ) (hs : ℓ ≤ log 2) (ht : 0 ≤ t) :
    intercept K (leg x ℓ g t) = (leg x ℓ g t).moment * t * bandRate K ℓ := by
  have hv (v : FinPlace K) : overlap v (leg x ℓ g t) (leg x ℓ g t) = 0 :=
    (thinOrbits_leg (hs.trans (log_two_le_logPrime v.p))).overlap_self
  have e := h _ (step_leg x ℓ g t).trackGood
  simp only [hv, mul_zero, tsum_zero, zero_div, add_zero] at e
  exact e.trans (archCost_colored hc g x hl ht)

lemma price_eq (w : ℝ) (f : Profile G) (hf : energy K f.signal ≠ ⊤) :
    price K w f = ((w * f.moment + intercept K f : ℝ) : EReal) := by
  rw [price, ← EReal.coe_ennreal_toReal hf]
  rw [← EReal.coe_add, intercept]
  congr 1
  ring

variable {R : Arith} {F : GField} {A : Palette R F}
  {X : R.Bundle} {P : Profile F.G → X.Cut} {r w : ℝ}

lemma crossLen_comm (A : Palette R F) (X : R.Bundle) (P : Profile F.G → X.Cut)
    (v : FinPlace F) (H : ℝ) (f g : Profile F.G) :
    crossLen A X P v H f g = crossLen A X P v H g f := by
  rw [crossLen, crossLen, inf_comm]

lemma IsSlots.preprice (h : IsSlots X r w P) (hc : WeakCheap X r w P)
    (ha : ∀ v : FinPlace F, PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    Preprice A X r w P where
  toIsSlots := h
  weakCheap := hc
  thin v _ _ _ := ⟨1, one_pos, fun _ => (ha v).mono (fun _ hf => hf.1.le)⟩
  distant _ _ _ hl hs hp hab hw :=
    ⟨0, fun v hv => (ha v).distant hv (crossLen_comm A X P v) hl
      ((hs.trans short_len).trans (log_two_le_logPrime _)) hp.le hab.le hw.le⟩

private lemma height_leg (hr : 0 ≤ r) (ha : 0 < r → 0 < w → ArchPrice F)
    (hp : ∀ f : Profile F.G, f.Step → f.mass < w →
      -X.d (P f) = ((r * (w * f.moment + intercept F f) : ℝ) : EReal))
    (x ℓ t : ℝ) (g : F.G) (hl : 0 < ℓ) (hs : ℓ ≤ log 2) (ht : 0 ≤ t)
    (hm : (leg x ℓ g t).mass < w) :
    -X.d (P (leg x ℓ g t)) =
      ((r * (leg x ℓ g t).moment * (w + t * bandRate F ℓ) : ℝ) : EReal) := by
  rw [hp _ (step_leg ..) hm]
  congr 1
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · have hw := (Profile.mass_nonneg _).trans_lt hm
    unfold leg
    rw [(ha h hw).band x ℓ t g hl hs ht]
    ring

lemma Priced.band (h : Priced F X r w P) (hr : 0 ≤ r)
    (ha : 0 < r → 0 < w → ArchPrice F)
    (x ℓ t : ℝ) (g : F.G) (hl : 0 < ℓ) (hs : ℓ ≤ log 2) (ht : 0 ≤ t)
    (hm : (leg x ℓ g t).mass < w) :
    -X.d (P (leg x ℓ g t)) =
      ((r * (leg x ℓ g t).moment * (w + t * bandRate F ℓ) : ℝ) : EReal) :=
  height_leg hr ha h.affine x ℓ t g hl hs ht hm

lemma priced_of_exact (hr : 0 ≤ r) (ha : 0 < r → 0 < w → ArchPrice F)
    (hp : ∀ f : Profile F.G, f.mass < w → -X.d (P f) = (r : EReal) * price F w f) :
    Priced F X r w P := by
  have he (f : Profile F.G) (hf : f.Step) (hm : f.mass < w) :
      -X.d (P f) = ((r * (w * f.moment + intercept F f) : ℝ) : EReal) := by
    rw [hp f hm, EReal.coe_mul]
    rcases hr.eq_or_lt with h | h
    · simp [← h]
    · rw [price_eq w f ((ha h (f.mass_nonneg.trans_lt hm)).finite hf.trackGood)]
  refine ⟨hp, he, ?_⟩
  intro ℓ hl hs x t g ht hw
  have hm := (mass_leg_le x g hl.le ht.le).trans_lt hw
  set f := leg x ℓ g t
  change -X.d (P f) ≤ ((r * f.moment * (w + t * rate F ℓ) : ℝ) : EReal)
  rw [height_leg hr ha he x ℓ t g hl (hs.trans short_len) ht.le hm, EReal.coe_le_coe_iff]
  have hnn : 0 ≤ r * f.moment :=
    mul_nonneg hr (MeasureTheory.integral_nonneg fun _ => mul_nonneg (exp_pos _).le (f.nonneg _))
  gcongr
  exact bandRate_upper F hl (by linarith)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
