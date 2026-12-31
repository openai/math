module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wallet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Vanishing germ loss

If the return-window wallet can be made arbitrarily small on nearby
cuts, specialization at a good germ preserves incidence (even after
applying a morphism). The pointwise losses on nearby cuts are close,
so any positive germ loss would cost a nonvanishing amount of the
wallet, by the defining measure property of return germs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Topology Ac ENNReal

variable {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P)
    (b : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj)
    (X : ℝ → A.Cut) (Y : ℝ → B.Cut)

/-- Full incidence. -/
def Exchange : Prop :=
  gap (γ.forward A B b f (γ.bar A b X)) (γ.bar B b Y) =
    max b 0 * γ.lim fun i => gap ((A.map B f).push (X i.1)) (Y i.1)

private lemma avoids {s : Sample P Unit} (hs : s.IsMeasurable)
    (W : ℝ → Finset Nat.Primes) (hw : ∀ᶠ i in γ.filter, i.2 ∈ s.win (W i.1))
    (E : ℝ → Set (PPoint P))
    (h : Tendsto (fun n => (s.weight (W n)).real (E n)) γ.base.toFilter (𝓝 0)) :
    ∀ᶠ i in γ.filter, i.2 ∉ E i.1 := by
  have hr : ∀ᶠ i in γ.filter, i.2 ∉ E i.1 ∩ s.win (W i.1) := by
    apply Eventually.filter_mono γ.good
    rw [inMeasureFilter.eventually_iff]
    have hr := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hr
    simp only [not_not, Set.ofPred_mem_eq, ← hs.weight_apply]
    exact hr.congr (fun _ => ofReal_measureReal (measure_ne_top _ _))
  exact (hw.and hr).mono fun _ ⟨hi, hn⟩ he => hn ⟨he, hi⟩

section

variable [Arith.EvalRank]

private lemma loss_lt {s : Sample P Unit} (hs : s.Sound)
    (W : ℝ → Finset Nat.Primes) (hw : ∀ᶠ i in γ.filter, i.2 ∈ s.win (W i.1))
    (h : ∀ δ > (0 : ℝ), ∀ᶠ n in γ.base.toFilter, ∃ U V,
      dist (X n) U + dist (Y n) V ≤ δ ∧ s.walletMap (W n) b A B f U V ≤ δ)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in γ.filter, i.2.lossMap b A B f (X i.1) (Y i.1) < t := by
  let E (n : ℝ) := {q : PPoint P | t ≤ q.lossMap b A B f (X n) (Y n)}
  simp_rw [← not_le]
  apply γ.avoids hs.toIsMeasurable W hw E
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  have hb : 0 ≤ max b 0 := le_max_right ..
  let δ := min ((t/2)/(max b 0 + 1)) (ε/2 * (t/2))
  have hd : 0 < δ := by unfold δ; positivity
  have hbd : max b 0 * δ ≤ t/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_left ..))
  filter_upwards [h δ hd] with n hn
  obtain ⟨U, V, hd', hw'⟩ := hn
  have hi := hs.integrable_lossMap (W n) b A B f U V
  have hg := hs.ae_good (W n)
  apply lt_of_mul_lt_mul_left _ (half_pos ht).le
  rw [mul_comm _ ε]
  refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_right (half_lt_self hε) (half_pos ht)))
  refine le_trans ?_ (hw'.trans (min_le_right ..))
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (hg.mono fun q hq => q.lossMap_nonneg b A B f hq U V) hi (t/2))
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (half_pos ht).le
  exact hg.mono fun q hq hge => by
    have := (q.lossMap_sub_le b A B f hq ..).trans ((mul_le_mul_of_nonneg_left hd' hb).trans hbd)
    change t ≤ q.lossMap b A B f (X n) (Y n) at hge
    change t/2 ≤ q.lossMap b A B f U V
    linarith only [this, hge]

variable [GermSpecAPI]

lemma exchange_of_wallet (hg : γ.Good)
    (h : ∀ s : Sample P Unit, s.Sound → ∀ K : Set ℝ, BddBelow K →
      ∀ δ > (0 : ℝ), ∀ᶠ n in γ.base.toFilter, ∃ U V,
        dist (X n) U + dist (Y n) V ≤ δ ∧ s.walletMap (returnWindow n K) b A B f U V ≤ δ) :
    γ.Exchange b A B f X Y := by
  classical
  have hz : Tendsto (fun i : PIndex P => i.2.lossMap b A B f (X i.1) (Y i.1)) γ.filter (𝓝 0) := by
    refine tendsto_order.2 ⟨fun t ht => hg.eventually_spec.mono (fun i hi =>
      ht.trans_le (i.2.lossMap_nonneg b A B f hi ..)), fun t ht => ?_⟩
    obtain ⟨S, hv, hi⟩ := hg
    let s : Sample P Unit := ⟨fun _ _ => (), fun p => {_x | p ∈ S}⟩
    have hs : s.Sound := {
      measurable_h := fun _ => measurable_const
      measurable_sel := fun p => MeasurableSet.const (p ∈ S)
      valid := hv.mono (fun _ ⟨_, h⟩ => h)
    }
    obtain ⟨l, hl⟩ := exists_lt γ.time
    obtain ⟨u, hu⟩ := exists_gt γ.time
    refine γ.loss_lt b A B f X Y hs _ ?_ (h s hs (Set.Icc l u) bddBelow_Icc) ht
    filter_upwards [hi, γ.tendsto_time.eventually (Icc_mem_nhds hl hu)] with i hi' ht'
    exact ⟨hi', (mem_returnWindow bddAbove_Icc).mpr ht'⟩
  unfold Exchange
  rw [forward, bar, bar, specialize, specialize, (γ.depthValid A b).push_cutOf (γ.depthValid B b)]
  apply Eq.symm
  rw [← sub_eq_zero]
  apply tendsto_nhds_unique
    (((γ.tendsto_gap (fun i => (A.map B f).push (X i.1)) (fun i => Y i.1)).const_mul _).sub
      ((γ.depthValid B b).tendsto_gap ..))
  exact hz.congr (fun _ => PPoint.lossMap_eq ..)

end

namespace Exchange

variable [GermSpecAPI] {γ b A B f X Y}

lemma sup (h : γ.Exchange b A B f X Y) (hg : γ.Good) :
    γ.bar B b (fun n => (A.map B f).push (X n) ⊔ Y n) =
      γ.forward A B b f (γ.bar A b X) ⊔ γ.bar B b Y := by
  symm
  have hu : γ.forward A B b f (γ.bar A b X) ≤
      γ.bar B b (fun n => (A.map B f).push (X n)) := hg.forward_sp_le ..
  refine eq_of_le_of_rk_ge (sup_le (hu.trans (hg.bar_mono B b (fun _ => le_sup_left)))
    (hg.bar_mono B b (fun _ => le_sup_right))) ?_
  apply sub_le_sub_iff_right (rk (γ.bar B b Y)) |>.mp
  rw [← gap_eq, h, hg.rk_bar, hg.rk_bar, ← mul_sub]
  simp_rw [gap_eq]
  exact congrArg (max b 0 * ·) ((γ.tendsto_rk _).sub (γ.tendsto_rk _)).limUnder_eq.symm |>.le

lemma inf (h : γ.Exchange b A B f X Y) (hg : γ.Good) :
    γ.bar A b (fun n => X n ⊓ (A.map B f).pull (Y n)) =
      γ.bar A b X ⊓ γ.backward A B b f (γ.bar B b Y) := by
  have hu : γ.bar A b (fun n => (A.map B f).pull (Y n)) ≤
      γ.backward A B b f (γ.bar B b Y) := hg.sp_le_backward ..
  refine eq_of_le_of_rk_ge (le_inf (hg.bar_mono A b (fun _ => inf_le_left))
    ((hg.bar_mono A b (fun _ => inf_le_right)).trans hu)) ?_
  apply sub_le_sub_iff_left (rk (γ.bar A b X)) |>.mp
  rw [← gap, ← γ.forward_gc A B b f, h, hg.rk_bar, hg.rk_bar, ← mul_sub]
  simp_rw [Mor.gap_gc, γ.lim_gap]
  exact le_rfl

lemma push (h : γ.Exchange b A B f X (fun _ => ⊥)) (hg : γ.Good) :
    γ.bar B b (fun n => (A.map B f).push (X n)) = γ.forward A B b f (γ.bar A b X) := by
  simpa only [sup_bot_eq, hg.bar_bot] using h.sup hg

lemma pull (h : γ.Exchange b A B f (fun _ => ⊤) Y) (hg : γ.Good) :
    γ.bar A b (fun n => (A.map B f).pull (Y n)) = γ.backward A B b f (γ.bar B b Y) := by
  simpa only [top_inf_eq, hg.bar_top] using h.inf hg

private lemma forward_id (U : γ.Cut A b) : γ.forward A A b (aid _) U = U := by
  obtain ⟨Z, rfl⟩ := γ.surjective_cutOf U
  rw [forward, (γ.depthValid A b).push_cutOf (γ.depthValid A b)]
  simp only [AF.map_aid, Mor.aid_push]

private lemma backward_id (U : γ.Cut A b) : γ.backward A A b (aid _) U = U := by
  obtain ⟨Z, rfl⟩ := γ.surjective_cutOf U
  rw [backward, (γ.depthValid A b).pull_cutOf (γ.depthValid A b)]
  simp only [AF.map_aid, Mor.aid_pull]

lemma bar_inf {Z : ℝ → A.Cut} (h : γ.Exchange b A A (aid _) X Z) (hg : γ.Good) :
    γ.bar A b (fun n => X n ⊓ Z n) = γ.bar A b X ⊓ γ.bar A b Z := by
  simpa only [backward_id, Arith.Bundle.map_aid, Mor.aid_pull] using h.inf hg

lemma bar_sup {Z : ℝ → A.Cut} (h : γ.Exchange b A A (aid _) X Z) (hg : γ.Good) :
    γ.bar A b (fun n => X n ⊔ Z n) = γ.bar A b X ⊔ γ.bar A b Z := by
  simpa only [forward_id, Arith.Bundle.map_aid, Mor.aid_push] using h.sup hg

end Exchange

variable [Arith.EvalRank] [GermSpecAPI]

section

variable [Arith.Excess R] {γ}

lemma Good.exchange_visible (hg : γ.Good) {x : A.Cut} {y : B.Cut}
    (hx : A.Visible x) (hy : B.Visible y) :
    γ.Exchange b A B f (fun _ => x) (fun _ => y) := by
  apply γ.exchange_of_wallet b A B f _ _ hg
  intro s hs K hK δ hδ
  obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hδ)
  obtain ⟨v, hv, hdv⟩ := Metric.mem_closure_iff.mp hy _ (half_pos hδ)
  filter_upwards [((hs.tendsto_walletMap b A B f hu hv hK).mono_left γ.base_le).eventually
    (ge_mem_nhds hδ)] with n hn
  exact ⟨u, v, (add_le_add hdu.le hdv.le).trans (add_halves δ).le, hn⟩

variable {X Y}

lemma Good.exchange_base (hg : γ.Good) (ha : A.Neutral) (hb : B.Neutral)
    (hx : ∀ ε > (0 : ℝ), ∀ᶠ n in γ.base.toFilter,
      ∃ U, dist (X n) U ≤ ε ∧ ↑(0-ε) ≤ A.d U)
    (hy : ∀ ε > (0 : ℝ), ∀ᶠ n in γ.base.toFilter,
      ∃ V, dist (Y n) V ≤ ε ∧ ↑(0-ε) ≤ B.d V) :
    γ.Exchange b A B f X Y := by
  apply γ.exchange_of_wallet b A B f _ _ hg
  intro s hs K _ δ hδ
  filter_upwards [hx _ (half_pos hδ), hy _ (half_pos hδ)] with n hx' hy'
  obtain ⟨u, hdu, hu⟩ := hx'
  obtain ⟨v, hdv, hv⟩ := hy'
  refine ⟨u, v, (add_le_add hdu hdv).trans (add_halves δ).le, ?_⟩
  have ru := Arith.Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hu).ne'
  have rv := Arith.Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hv).ne'
  apply (hs.walletMap_neutral_le _ b A B f ha hb ru rv).trans
  rw [ru.d_eq] at hu ⊢
  rw [rv.d_eq] at hv ⊢
  rw [EReal.toReal_coe, EReal.toReal_coe]
  linarith only [EReal.coe_le_coe_iff.mp hu, EReal.coe_le_coe_iff.mp hv]

lemma Good.exchange_cheap (hg : γ.Good) (ha : A.Neutral) (hb : B.Neutral)
    (hx : A.Cheap X) (hy : B.Cheap Y) :
    γ.Exchange b A B f X Y :=
  hg.exchange_base b A B f ha hb (fun _ h => γ.base_le (hx _ h))
    (fun _ h => γ.base_le (hy _ h))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

private lemma cheap_constant {R : Arith} {A : R.Bundle} {x : A.Cut} (h : A.d x = 0) :
    A.Cheap (fun _ => x) :=
  fun ε hε => .of_forall fun _ => ⟨x, (dist_self _).le.trans hε.le, by
    rw [h, EReal.coe_nonpos]; exact sub_nonpos.mpr hε.le⟩

theorem GermExactAPI.of_spec [Arith.EvalRank] [∀ R : Arith, Arith.Excess R] [GermSpecAPI] :
    GermExactAPI where
  bar_inf hg b A _ _ hx hy := (hg.exchange_visible b A A _ hx hy).bar_inf hg
  bar_sup hg b A _ _ hx hy := (hg.exchange_visible b A A _ hx hy).bar_sup hg
  bar_push hg A B b f _ hx := (hg.exchange_visible b A B f hx B.rational_bot.visible).push hg
  bar_pull hg A B b f _ hy := (hg.exchange_visible b A B f A.rational_top.visible hy).pull hg
  cheap_inf hg b A ha _ _ hx hy := (hg.exchange_cheap b A A _ ha ha hx hy).bar_inf hg
  cheap_sup hg b A ha _ _ hx hy := (hg.exchange_cheap b A A _ ha ha hx hy).bar_sup hg
  cheap_push hg b A B ha hb f _ hx :=
    (hg.exchange_cheap b A B f ha hb hx (cheap_constant B.d_bot)).push hg
  cheap_pull hg b A B ha hb f _ hy :=
    (hg.exchange_cheap b A B f ha hb (cheap_constant (by rw [A.d_top, ha.deg, EReal.coe_zero])) hy).pull hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections
