module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Settlement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Station.Ticket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Funds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Roster.Insure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Losses

/-!
# Travel with the bank

We can settle between scales summing to the appropriate amount, at the
cost of insurance. We also obtain the price identity. This finishes the
clearing argument, assuming elementary arithmetic facts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

namespace Station

variable (S : Station X) [Finite L] [Nontrivial N]

set_option backward.isDefEq.respectTransparency.types false in
lemma blend_play (x : Play B N L)
    {ι : Type} [Finite ι] (w : Weight ι) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    S.samples.Blend w (S.play x (w.bary s)) (fun i => S.play x (s i)) := by
  intro p i
  have h := (X.localD p i).blend_dilated ⟨_,_,_,_,_,specialize_play x p⟩ w s hs
    (((w.bary_const 0).symm.trans_le (w.bary_mono hs)))
  simp only [Scene.ofTrial_eq] at h
  exact h

variable [Desk B]

lemma travel {x : Play B N L} (h : x.Integral) {t : ℝ} (ht : 0 ≤ t)
    {γ : Nat.Primes → ℝ} (hg : ∀ p ∈ r.E, 0 ≤ γ p)
    (sum : ∑ p ∈ r.E, γ p = r.rate * t) :
    ∃ d : Settlement X r L,
      d.voucher = X.generic.ofTrial ((x.dilated ht).paint r.tint) ∧
      ∀ p ∈ r.E, d.payment S p = S.play x (γ p) p := by
  obtain ⟨P,z,hz,rfl⟩ := x.exists_motion
  have eq : r.rate • (t • z) = ∑ p ∈ r.E, γ p • z := by
    rw [smul_smul, ← sum, Finset.sum_smul]
  obtain ⟨d,vd,pd⟩ := S.free P _ _ (P.valid_smul hz ht)
    (fun p hp => P.valid_smul hz (hg p hp)) h eq
  refine ⟨d,by rw [← P.trial_smul hz ht]; exact vd,fun p hp => ?_⟩
  erw [← render_dilated _ _ (hg p hp), ← P.trial_smul]
  exact pd p hp

lemma roundtrip {x : Play B N L} (h : x.Integral) :
    ∃ c : ℝ, ∀ (r : Account) {a : ℝ} (ha : 0 ≤ a),
      ∃ d : Settlement X r L,
        (X.generic.ofTrial ((x.dilated ha).paint 0)).shift (-(c / r.rate) : ℝ) ≤ d.voucher ∧
        ∀ p ∈ r.E, d.payment S p = S.play x (r.t * a) p := by
  obtain ⟨c,_,hc⟩ := X.insure x
  refine ⟨c, fun r a ha => ?_⟩
  obtain ⟨d,vd,pd⟩ := S.travel (r := r) h ha (fun _ _ => mul_nonneg r.pos.le ha)
    (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,mul_comm _ r.t]; rfl)
  have e : (r.tint : ℝ) * c = c / r.rate := by
    rw [Account.tint, Real.coe_toNNReal _ (inv_nonneg.mpr r.rate_pos.le), div_eq_inv_mul]
  exact ⟨d,by rw [vd, ← e]; exact hc ha _,pd⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem bank_background (x : Play B N L) (h : x.Integral) :
    S.bank.Background (S.play x) where
  safe ha := S.shelter_render (g := x.dilated ha) h
  blend w s _ hs := (S.blend_play x w s hs).vert rfl
  funds := by
    obtain ⟨c,hc⟩ := S.roundtrip h
    refine ⟨c,fun r a ha => ?_⟩
    obtain ⟨d,vd,pd⟩ := hc r ha
    rw [← render_dilated _ _ ha, ← render_shift]
    intro p
    refine Backed.le_draw ⟨.of_integral h p,d,?_,fun q hq => (pd q hq).le⟩
    apply le_trans _ vd
    rw [Scene.ofTrial_eq, Scene.ofTrial_eq]
    exact (X.generic.token_shift ((x.dilated ha).paint 0).legal _).le

theorem bank_link {Z : ℝ} (x y : Play B N L) (hz : 0 < Z)
    (hx : x.Integral) (hy : y.Integral)
    (h : X.generic.ofTrial (x.paint 0) ≤ X.generic.ofTrial (y.paint (Z⁻¹).toNNReal)) :
    S.bank.Link Z (S.play x) (S.play y) where
  left := S.bank_background x hx
  right := S.bank_background y hy
  funds {E} he γ hg sum := by
    let r := Account.standard he
    have hp : 0 < (E.card : ℝ) := r.card_pos
    let t : ℝ≥0 := ⟨Z / E.card,(div_pos hz hp).le⟩
    have eq : ∑ p ∈ r.E, γ p = r.rate * t :=
      sum.trans (by simp only [r, Account.standard_rate]; exact (mul_div_cancel₀ Z hp.ne').symm)
    obtain ⟨d,vd,pd⟩ := S.travel (r := r) hy t.prop hg eq
    have e : t * (Z⁻¹).toNNReal = r.tint := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Account.tint, Real.coe_toNNReal _ (inv_nonneg.mpr hz.le),
        Real.coe_toNNReal _ (inv_nonneg.mpr r.rate_pos.le)]
      simp only [r, Account.standard_rate]
      change Z / E.card * Z⁻¹ = _
      rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hz.ne', mul_one]
    have k := X.generic.stretch_le X.law.homogeneous h (show 0 < t from div_pos hz hp)
    erw [Trial.stretch_paint, Trial.stretch_paint, mul_zero, e, ← vd] at k
    intro p
    exact Backed.le_draw (g := x.dilated t.prop) ⟨.of_integral hx p,d,k,fun q hq => (pd q hq).le⟩

theorem price_render (x : Play B N L) (h : x.Integral) :
    S.samples.price (S.render x) = (X.generic.ofTrial (x.paint 0)).price := by
  refine le_antisymm
    (S.samples.price_le fun p i => S.price_render_le x p i (.of_integral h p)) ?_
  obtain ⟨c,hc⟩ := S.roundtrip h
  refine of_many (c := c) (Set.infinite_univ) fun E he _ => ?_
  let r := Account.standard he
  obtain ⟨d,vd,pd⟩ := hc r zero_le_one
  erw [Trial.dilated_one, Probe.shift_le_iff, EReal.coe_neg, neg_neg] at vd
  have pos := EReal.coe_nonneg.mpr r.rate_pos.le
  have v := mul_le_mul_of_nonneg_left (Probe.price_mono vd) pos
  rw [Probe.price_shift, EReal.left_distrib_of_nonneg_of_ne_top pos (by simp),
    ← EReal.coe_mul, mul_div_cancel₀ _ r.rate_pos.ne'] at v
  have k := v.trans (add_le_add
    ((d.funded S (S.render x) (by
      simp only [r, Account.standard_t, mul_one, play_one] at pd
      exact fun p hp => (pd p hp).le)).trans (S.samples.sum_av_le ..)) le_rfl)
  simpa only [r, Account.standard_rate, Account.standard_E, EReal.coe_natCast] using k

theorem clearing : ∃ R : Regulator S.samples, R.Law ∧ Clearing S R := by
  refine ⟨S.bank, S.bank_law,
    { neutral := ?_
      settle := S.draw_settle
      background := S.bank_background
      link := S.bank_link
      price := S.price_render }⟩
  intro _ _ r d p hn hi
  obtain ⟨K,h,k⟩ := X.insure d.play
  apply S.draw_settle d d.play p hi
  specialize k zero_le_one r.tint
  erw [Trial.dilated_one, h hn, mul_zero, neg_zero, EReal.coe_zero, Probe.shift_zero] at k
  exact k

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
