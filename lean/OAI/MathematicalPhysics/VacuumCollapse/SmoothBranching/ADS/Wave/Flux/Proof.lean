module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux.Sources
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MomentVec.Tests
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The torque flux computation

Reflecting proof; cf. ADS torque flux lemma.
Sum at a cut, using exchange to keep only the crossing pairs.
Freeze profiles and spacings. The resulting sum can be done exactly:
counting by offsets cancels the inverse-distance, and the missing
zero-offset term gives the answer via axial averaging.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux

set_option autoImplicit false

noncomputable section
open scoped KArith

/-!
# Pole grid

Reflecting proof; cf. ADS torque flux lemma.
Split the cotangent into a window and a slow remainder.
Approximate its value on close pairs using slow gaps.
-/

section
open ZoomCalc Set

variable [Request] [Design] [Block] [Loom]

variable {i j k : Site} {n : K}

/-! ## Smooth mask -/

section
omit [Loom]

def stamp (u : K) := K.smoothTransition (1 - u)

def mask (n : K) := stamp (mon span * n) * stamp (-(mon span * n))

theorem mask_neg (n : K) : mask (-n) = mask n := by
  rw [mask, mask, mul_neg, neg_neg, mul_comm]

theorem mask_one (h : High (-span) n) : mask n = 1 := by
  have a : High 0 (mon span * n) := add_neg_cancel span ▸ (Price.mon span).mul_high h
  rw [mask, stamp, stamp, K.smoothTransition.one_of_small (by rwa [sub_sub_cancel]),
    K.smoothTransition.one_of_small (by rw [sub_sub_cancel]; exact a.neg), one_mul]

theorem mask_zero : mask 0 = 1 := mask_one High.zero

theorem price_mask (n : K) : Price 0 (mask n) :=
  zero_add (0 : ℝ) ▸ (Price.smoothTransition _).mul (.smoothTransition _)

theorem mask_ne (h : mask n ≠ 0) : Price (-span) n := by
  have b {x} (hx : stamp x ≠ 0) : x ≤ 1 :=
    le_of_not_gt fun e => hx (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le))
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  have p := Price.one.of_abs_le ((abs_le.mpr ⟨neg_le.mp (b hb), b ha⟩).trans (le_abs_self _))
  simpa only [mul_div_cancel_left₀ _ (mon_pos span).ne', zero_sub] using
    p.div (ExactPrice.mon span).low

theorem lifts_mask : Lifts mask :=
  let h : Lifts (fun n => mon span * n) := .mul (.const _) .id
  .mul (.smoothTransition (.sub (.const _) h)) (.smoothTransition (.sub (.const _) h.neg))

variable [ElemTheory] [PlayLaw]

private theorem mask_plays (x : K) : Plays pace (fun n => mask (x + n)) := by
  let f n := mon span * (x + n)
  have g : Plays pace f := .mul (.const _) (.add (.const _) .id)
  have h {t} (ht : t ∈ delta) : Price 0 (playArc pace f t - playArc pace f 0) := by
    rw [g.zero]
    refine g.price_center pace_pos (fun _ _ hn => ?_) ht
    simp only [f, ← mul_sub, add_zero, add_sub_cancel_left]
    exact ((Price.mon _).mul hn.price).mono (by price [])
  refine g.map (fun a => stamp a * stamp (-a)) (.mul ?_ ?_)
  · refine Arc.smoothTransition (.sub (.const _) g.arc) (fun _ ht => ?_)
    rw [sub_sub_sub_cancel_left]
    exact (h ht).sub_symm
  · refine Arc.smoothTransition (.sub (.const _) g.arc.neg) (fun _ ht => ?_)
    rw [sub_sub_sub_cancel_left, neg_sub_neg]
    exact h ht

end

def window (i j : Site) := mask ((j : K) - i)

theorem lifts_window : Lifts (Function.uncurry window) :=
  ((LiftsOn.site_val (.snd .id)).sub (.site_val (.fst .id))).post lifts_mask

theorem window_symm (i j : Site) : window i j = window j i := by
  rw [window, ← mask_neg, neg_sub, window]

theorem window_local (h : window k i ≠ 0) : Local k i := mask_ne h

variable [Loft] [Vapor] [Through] [Script] [PlayedAD]

theorem inner (hk : Active k) : Site.Inner slowRate k := by
  have p := PlayedAD.pane hk
  have e : mon (-slowRate) ≤ mon (-Jj+c 69) := mon_strictAnti.antitone (by price [])
  apply Site.inner_of_le
  rw [Site.steps_zero]
  exact e.trans (le_min p.far₁ (by karith [p.far₂]))

section
variable [ElemTheory] [PlayLaw]

theorem weight_window (i : Site) : Weight (window i) where
  lifts := (LiftsOn.pair (.const _) .id).post lifts_window
  plays {j} hj := by
    refine (mask_plays ((j : K)-i)).congr fun n hn hh => ?_
    rw [window, ((inner hj).weaken pace_slow).offset hn hh, add_sub_right_comm]

theorem fan (hk : Active k) : Fan k (window k) where
  toWeight := weight_window k
  pos := by rw [window, sub_self, mask_zero]; exact one_pos
  nonneg _ := mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)
  active h := (window_local h).active hk

end

section
variable [RawAD] [LoftLaws] [HullLaw]
variable {r : ℝ} {x : Sh} (hx : Sh.Coast r x)
include hx

omit [PlayedAD] [Script] in
theorem dial : Dial x.q := hx.near.ledger.output.dial

omit [Script] [PlayedAD] in
theorem lifts_cot : Lifts (fun p : Site × Site => cot (τ x p.1 p.2)) := by
  refine (LiftsOn.site_eq (.fst .id) (.snd .id)).split ?_ ?_
  · exact (LiftsOn.const (cot 0)).congr fun _ hp => by rw [τ, hp.2, sub_self]
  · have h : Lifts (Function.uncurry (τ x)) :=
      (LiftsOn.id.fst.post (dial hx).lifts).sub (LiftsOn.id.snd.post (dial hx).lifts)
    exact (h.cos.restrict _).div (h.sin.restrict _) (fun _ hp => ((dial hx).apart hp.2).ne_zero)

variable [ArcTheory]

private theorem delay_q : Delay x.q where
  lifts := (dial hx).lifts
  plays hi := (hx.waft.q _ hi).weaken pace_slow
  move hi n hn hh := by
    have g := hh.mono (neg_le_neg pace_slow)
    rw [← hx.waft.q.read hi hn g]
    exact (hx.waft.q_clock hi _ (by
      change High 0 _
      simpa only [add_neg_cancel] using (Price.mon slowRate).mul_high g)).mono (by price [])

omit hx [ArcTheory] [Script] [Vapor] [Through] [PlayedAD] [LoftLaws] [HullLaw] [RawAD] in
private theorem Delay.sub {d e} (h : Delay d) (g : Delay e) : Delay (fun i => d i - e i) where
  lifts := h.lifts.sub g.lifts
  plays hi := (h.plays hi).sub (g.plays hi)
  move hi n hn hh := by
    rw [sub_sub_sub_comm]
    exact (h.move hi n hn hh).sub (g.move hi n hn hh)

theorem delay (i : Site) : Delay (τ x i) := (Delay.const _).sub (delay_q hx)

theorem delay_rev (i : Site) : Delay (fun j => τ x j i) := (delay_q hx).sub (.const _)

variable [PlayLaw] [ElemTheory]

private theorem plays_cot (hj : Active j) (h : ¬ Site.Touch pace i j) :
    PlaysAt pace j (fun k => cot (τ x i k)) := by
  have g := (delay hx i).plays hj
  let f n := τ x i (j.offset n)
  have hp : ∀ t ∈ delta, Price 0 (playArc pace f t - playArc pace f 0) := by
    rw [g.zero, Site.offset_zero]
    exact fun _ ht => (g.price_center pace_pos ((delay hx i).move hj) ht).mono (by norm_num)
  change Low _ _ at h
  obtain ⟨p,b⟩ := exists_exact h.ne_zero
  have le := b.price.le h
  have s := MomentVec.Tests.sin_price (dial hx) b
  refine (g.map K.cos (g.arc.cos hp)).div (g.map K.sin (g.arc.sin hp)) pace_pos ?_
    (by rw [Site.offset_zero]; exact s.low)
  intro n hn hh
  have t := ((inner hj).weaken pace_slow).touch_offset hn hh
  have e : ExactPrice p (i.steps (j.offset n)) := by
    have a := (t.mono le)
    constructor
    · exact (b.price.add a.price).of_le (Site.steps_nonneg ..) (Site.steps_triangle ..)
    · intro H
      rw [Site.steps_comm] at a
      exact b.low ((H.add a).of_abs_le (by
        rw [abs_of_nonneg (Site.steps_nonneg _ _)]
        exact (Site.steps_triangle ..).trans (le_abs_self _)))
  exact (MomentVec.Tests.sin_price (dial hx) e).price

theorem weight_cot (i : Site) : Weight (fun j => (1 - window i j) * cot (τ x i j)) where
  lifts := .mul (.sub (.const _) (weight_window i).lifts)
    ((LiftsOn.pair (.const _) .id).post (lifts_cot hx))
  plays {j} hj := by
    by_cases h : Site.Touch pace i j
    · refine (Plays.const 0).congr fun n hn hh => ?_
      have a := (inner hj).weaken pace_slow
      have b := (a.touch h.symm).high (h.trans (a.touch_offset hn hh))
      dsimp only
      rw [window, mask_one (b.mono (by price [])), sub_self, zero_mul]
    · exact .mul (.sub (.const _) ((weight_window i).plays hj)) (plays_cot hx hj h)

end

/-! ## Crossing a cut -/

section
omit [Loft] [Vapor] [Through] [Script] [PlayedAD]

def gate (k i : Site) : K := if i ≤ k then 1 else 0

theorem price_gate (k i : Site) : Price 0 (gate k i) := by
  unfold gate
  split
  · exact .one
  · exact .zero

theorem lifts_gate : Lifts (Function.uncurry gate) :=
  (LiftsOn.site_le (.snd .id) (.fst .id)).if_then_else (.const _) (.const _)

theorem Local.trans (hi : Local k i) (hj : Local i j) : Local k j :=
  Price.sub_trans hj hi

theorem Local.gate (h : Local i j) (s : gate k i ≠ gate k j) : Local k i := by
  refine Price.of_abs_le h (abs_le.mpr ?_)
  unfold Flux.gate at s
  split at s
  next hi =>
    split at s
    · exact (s rfl).elim
    next hj =>
      have a : (i : K) ≤ k := hi
      have b : (k : K) < j := lt_of_not_ge hj
      rw [abs_of_nonneg (sub_nonneg.mpr (a.trans b.le))]
      exact ⟨by karith [b], by karith [a,b]⟩
  next hi =>
    split at s
    next hj =>
      have a : (k : K) < i := lt_of_not_ge hi
      have b : (j : K) ≤ k := hj
      rw [abs_of_nonpos (sub_nonpos.mpr (b.trans a.le))]
      exact ⟨by karith [a,b], by karith [b]⟩
    · exact (s rfl).elim

private theorem gate_past (i j k : Site) (u : K) :
    (gate k j - gate k i) * u =
      (if k < i then u else 0) - (if k < j then u else 0) := by
  simp only [gate, ← not_le, ite_not]
  split <;> split <;> simp

theorem sum_local [GenericTheory] [SiteTheory] (k : Site)
    {p : ℝ} {f : Site → K} (hf : Lifts f)
    (hp : ∀ i, f i ≠ 0 → Local k i ∧ Price p (f i)) :
    Price (p - span) (integralZ siteZ f) := by
  apply price_siteZ_steps_add k hf
  intro i
  by_cases h : f i = 0
  · rw [h, smul_zero]; exact .zero
  obtain ⟨hl, hi⟩ := hp i h
  have s := (show Price _ _ from hl.symm).abs.of_le (Site.steps_nonneg ..) (Site.steps_le_abs k i)
  rw [smul_eq_mul, mul_comm, sub_eq_add_neg]
  exact hi.mul (s.add (Price.one.mono (by price [])))

end

def pitch (x : Sh) (k : Site) := x.Δ * x.gap k

section
variable [SiteTheory] [RawAD] [LoftLaws] [HullLaw]
variable {r : ℝ} {x : Sh} (hx : Sh.Coast r x)
include hx

omit [SiteTheory] [Script] [PlayedAD] in
theorem exact_pitch (k : Site) : ExactPrice Jj (pitch x k) :=
  add_zero Jj ▸ hx.near.ledger.Δ.mul (hx.near.ledger.gap _)

omit [Script] [PlayedAD] in
private theorem phase_error (i j k : Site) :
    τ x i j - pitch x k * ((i : K) - j) =
      x.Δ * ∫ᶻ l, (gate l j - gate l i) * (x.gap l - x.gap k) ∂siteZ := by
  have h (i : Site) : x.q i =
      x.Δ * ∫ᶻ l, (if l < i then x.gap l else 0) ∂siteZ :=
    hx.near.ledger.output.position i
  simp only [mul_sub (gate _ j - gate _ i)]
  rw [integralZ_sub, integralZ_mul_const]
  have a : (∫ᶻ l, gate l j - gate l i ∂siteZ) = (i : K) - j := by
    simp only [show ∀ l, gate l j - gate l i = _ from
      fun l => (mul_one _).symm.trans (gate_past i j l 1), integralZ_sub, siteZ_past_one]
  simp only [a, gate_past, integralZ_sub, τ, h, pitch]
  ring

variable [ArcTheory] [PlayLaw] [GenericTheory]

private theorem pitch_error (hk : Active k) (hi : Local k i) (hj : Local k j) :
    Price (1.21 * Jj) (τ x i j - pitch x k * ((i : K) - j)) := by
  rw [phase_error hx]
  have g (i : Site) : Lifts (fun l => gate l i) :=
    (LiftsOn.pair .id (.const _)).post lifts_gate
  have m := hx.near.ledger
  refine (m.Δ.price.mul (sum_local (p := 0.26 * Jj) k
    (((g j).sub (g i)).mul (m.output.gap_lifts.sub (.const _))) ?_)).mono (by price [])
  intro l hn
  have a : gate l j ≠ gate l i := sub_ne_zero.mp (mul_ne_zero_iff.mp hn).1
  have hl := hj.trans ((hj.symm.trans hi).gate a).symm
  have p := (hx.waft.gap _ hk).price_sub_zero (by price []) (fun _ _ _ => (m.gap _).price)
    (l.int.sub k.int) hl.high hl
  simp only [Site.offset_sub, Site.offset_zero] at p
  exact ⟨hl, (((price_gate ..).sub (price_gate ..)).mul p).mono (by price [])⟩

omit hx [SiteTheory] [GenericTheory] [ArcTheory] [PlayLaw] [Loft] [LoftLaws] [Vapor]
    [Through] [Script] [PlayedAD] [HullLaw] [RawAD] [Loom] in
private theorem trig_error {t a : K} (ha : Price (Jj - span) a)
    (h : Price (1.21 * Jj) (t - a)) :
    Price (1.21 * Jj) (a * K.cos t - K.sin t) := by
  have ht : Price (Jj - span) t := sub_add_cancel t a ▸ (h.mono (by price [])).add ha
  have c : Price (Jj - span) (K.cos t - 1) := by
    rw [← K.cos_zero]
    exact Price.cos_sub (by rwa [sub_zero])
  apply Price.sub_trans (b := a)
  · rw [← mul_sub_one]
    exact (ha.mul c).mono (by price [])
  refine h.sub_symm.sub_trans ((ht.abs.pow 3).mono (by price []) |>.of_abs_le ?_)
  exact (K.abs_sub_sin_le _).trans ((div_le_self (pow_nonneg (abs_nonneg _) 3) (by norm_num)).trans
    (le_abs_self _))

theorem near_pole (hk : Active k) (hi : Local k i) (hj : Local k j) (hne : i ≠ j) :
    Price (0.21 * Jj) (pitch x k * cot (τ x i j) - ((i : K)-j)⁻¹) := by
  have d : Low 0 ((i : K)-j) := (Site.low_steps hne).of_abs_le (by
    rw [abs_of_nonneg (Site.steps_nonneg ..)]
    exact Site.steps_le_abs ..)
  have s : Low Jj (K.sin (τ x i j)) := (dial hx).apart hne
  have p := trig_error ((exact_pitch hx k).price.mul (hj.symm.trans hi))
    (pitch_error hx hk hi hj)
  rw [cot, ← mul_div_assoc, ← one_div, div_sub_div _ _ s.ne_zero d.ne_zero,
      mul_one, mul_right_comm (pitch x k)]
  exact (p.div (s.mul d)).mono (by price [])

omit [SiteTheory] [ArcTheory] [PlayLaw] [GenericTheory] [Script] [PlayedAD] in
theorem price_pole (k : Site) (hne : i ≠ j) :
    Price 0 (pitch x k * cot (τ x i j)) :=
  ((exact_pitch hx k).price.mul ((Price.cos _).div ((dial hx).apart hne))).mono (by price [])

end

end

/-! # Crossing and freezing -/

section
open ZoomCalc Set

variable [Request] [Design] [Block] [Loom]

variable {i j k : Site} {n : K}

section

abbrev Kernel := Site → Site → K
abbrev LiftK (f : Kernel) := Lifts (Function.uncurry f)

/-- Sum over pairs crossing the cut, with orientation and window. -/
def flow (k : Site) (f : Kernel) :=
  ∫ᶻ i, ∫ᶻ j, (gate k i - gate k j) * window i j * f i j ∂siteZ ∂siteZ

variable [SiteTheory]

private theorem hit (hk : Site.Inner slowRate k) (i : Site)
    (hn : IntK n) (hp : Price (-span) n) :
    (∫ᶻ j, (if (j : K)-i = n then gate k i - gate k j else 0) ∂siteZ)
      = gate k i - gate (k.offset (-n)) i := by
  have h : High (-slowRate) n := hp.high (by price [])
  let u := k.offset (-n)
  have e : (u : K) = (k : K)-n := by rw [sub_eq_add_neg]; exact hk.offset hn.neg h.neg
  have e' (j : Site) (hj : (j : K)-i = n) : gate k j = gate u i := by
    have b : j ≤ k ↔ i ≤ u := by
      change (j : K) ≤ _ ↔ (i : K) ≤ _
      rw [e, le_sub_iff_add_le, ← hj, add_sub_cancel]
    simp only [gate,b]
  by_cases hi : gate k i = gate u i
  · change _ = gate k i - gate u i
    rw [show gate k i - gate u i = 0 from sub_eq_zero.mpr hi]
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro j _
    split
    next hj => rw [e' _ hj, hi, sub_self]
    · rfl
  have hi' : High (-slowRate) ((i : K)-k) := by
    apply h.of_abs_le
    unfold gate at hi
    split at hi
    next h₁ =>
      split at hi
      · exact (hi rfl).elim
      next h₂ =>
        rw [abs_of_nonpos (sub_nonpos.mpr (show (i : K) ≤ k from h₁))]
        exact le_trans (by karith [e, show (u : K) < i from lt_of_not_ge h₂]) (le_abs_self _)
    next h₁ =>
      split at hi
      next h₂ =>
        rw [abs_of_pos (sub_pos.mpr (show (k : K) < i from lt_of_not_ge h₁))]
        exact le_trans (by karith [e, show (i : K) ≤ u from h₂]) (neg_le_abs _)
      · exact (hi rfl).elim
  have a := (hk.touch (Site.touch_of_high hi')).offset hn h
  have g : ((i.offset n) : K)-i = n := by rw [a, add_sub_cancel_left]
  rw [siteZ_single (i.offset n), ite_eq_left g, e' _ g]
  intro j hj
  exact ite_eq_right (fun b => hj (Site.coe_injective (sub_left_inj.mp (b.trans g.symm))))

private theorem count (hk : Site.Inner slowRate k)
    (hn : IntK n) (hp : Price (-span) n) :
    (∫ᶻ i, ∫ᶻ j, (if (j : K)-i = n then gate k i - gate k j else 0) ∂siteZ ∂siteZ) = n := by
  have h : High (-slowRate) n := hp.high (by price [])
  simp only [hit hk _ hn hp]
  unfold gate
  rw [integralZ_sub, siteZ_through_one, siteZ_through_one, hk.offset hn.neg h.neg]
  abel

/-- Resolve the offset of a pair in a sum indexed by sites `l`, where
`l-k = j-i`. This works on the support of the window. -/
private theorem resolve (hk : Site.Inner slowRate k) (i j : Site) (H : K → K) :
    (gate k i - gate k j) * window i j * H ((j : K)-i) =
      ∫ᶻ l, (if (j : K)-i = (l : K)-k then gate k i - gate k j else 0) *
        (window k l * H ((l : K)-k)) ∂siteZ := by
  by_cases h : window i j = 0
  · rw [h, mul_zero, zero_mul]
    refine ((integralZ_congr' ?_).trans (integralZ_zero _)).symm
    intro l _
    split
    next e =>
      unfold window at *
      rw [← e,h,zero_mul,mul_zero]
    · rw [zero_mul]
  let l := k.offset ((j : K)-i)
  have e : (j : K)-i = (l : K)-k := by
    unfold l
    rw [hk.offset (j.int.sub i.int) (window_local h).high, add_sub_cancel_left]
  rw [siteZ_single l, ite_eq_left e, window, window, e, mul_assoc]
  intro l' hl
  rw [ite_eq_right (fun h => hl (Site.coe_injective (sub_left_inj.mp (h.symm.trans e)))), zero_mul]

variable [GenericTheory]

private theorem swap_three (F : Site → Site → Site → K)
    (h : Lifts (fun p : Site × Site × Site => F p.1 p.2.1 p.2.2)) :
    (∫ᶻ i, ∫ᶻ j, ∫ᶻ l, F i j l ∂siteZ ∂siteZ ∂siteZ) =
      ∫ᶻ l, ∫ᶻ i, ∫ᶻ j, F i j l ∂siteZ ∂siteZ ∂siteZ := by
  rw [integralZ_swap_finite (μ := siteZ) (ν := siteZ)
    (f := fun l i => ∫ᶻ j, F i j l ∂siteZ)]
  · exact integralZ_congr' fun i _ =>
      integralZ_swap_finite ((LiftsOn.pair (.const i) .id).post h)
  exact .integralZ_finite ((LiftsOn.id.fst.snd.pair (LiftsOn.id.snd.pair (.fst (.fst .id)))).post h)

omit [GenericTheory] [SiteTheory] in
private theorem lifts_gate' (k : Site) : Lifts (gate k) :=
  (LiftsOn.pair (.const k) .id).post lifts_gate

/-- Frozen pair sum, for a kernel depending only on the offset. -/
private theorem flow_offset (hk : Site.Inner slowRate k) {H : K → K}
    (h : Lifts (fun l : Site => H ((l : K)-k))) :
    flow k (fun i j => H ((j : K)-i)) =
      ∫ᶻ l, ((l : K)-k) * (window k l * H ((l : K)-k)) ∂siteZ := by
  unfold flow
  simp only [resolve hk _ _ H]
  rw [swap_three]
  · simp only [integralZ_mul_const]
    refine integralZ_congr' fun l _ => ?_
    by_cases hl : window k l = 0
    · rw [hl, zero_mul, mul_zero, mul_zero]
    rw [count hk (l.int.sub k.int) (window_local hl)]
  refine LiftsOn.mul (LiftsOn.if_then_else ?_
    ((LiftsOn.id.fst.post (lifts_gate' k)).sub (LiftsOn.id.snd.fst.post (lifts_gate' k)))
    (.const _))
    (((LiftsOn.pair (.const k) LiftsOn.id.snd.snd).post lifts_window).mul
      (LiftsOn.id.snd.snd.post h))
  exact (LiftsOn.id.snd.fst.site_val.sub LiftsOn.id.fst.site_val).int_eq
    (LiftsOn.id.snd.snd.site_val.sub (.const _))
    (fun _ _ => (Site.int _).sub (Site.int _)) (fun _ _ => (Site.int _).sub k.int)

omit [GenericTheory] [SiteTheory] in
private theorem lifts_idist : LiftK (fun i j => (-((j : K)-i))⁻¹) := by
  refine (LiftsOn.site_eq (.fst .id) (.snd .id)).split ?_ ?_
  · exact (LiftsOn.const 0).congr fun _ hp => by
      simp only [Function.uncurry, hp.2, sub_self, neg_zero, inv_zero]
  · exact (LiftsOn.id.snd.site_val.sub LiftsOn.id.fst.site_val).neg.inv fun _ hp =>
      neg_ne_zero.mpr (sub_ne_zero.mpr (Site.coe_injective.ne hp.2).symm)

def frost (H : K → K) : Kernel := fun i j => (-((j : K)-i))⁻¹ * H ((j : K)-i)

omit [GenericTheory] [SiteTheory] in
private theorem lifts_frost {H} (h : Lifts H) : LiftK (frost H) :=
  lifts_idist.mul ((LiftsOn.id.snd.site_val.sub LiftsOn.id.fst.site_val).post h)

private theorem flow_frost (hk : Site.Inner slowRate k) {H} (h : Lifts H)
    (a : (∫ᶻ l, window k l * H ((l : K)-k) ∂siteZ) = 0) :
    flow k (frost H) = H 0 := by
  have e : flow k (frost H) = _ :=
    flow_offset hk (H := fun n => (-n)⁻¹ * H n)
      ((LiftsOn.pair (.const k) .id).post (lifts_frost h))
  rw [← add_zero (flow _ _), e, ← a, ← integralZ_add, siteZ_single k]
  · rw [sub_self, zero_mul, zero_add, window, sub_self, mask_zero, one_mul, a]
  · intro l hl
    have ne := sub_ne_zero.mpr (Site.coe_injective.ne hl)
    rw [mul_left_comm (window _ _), inv_neg, ← mul_assoc, mul_neg, mul_inv_cancel₀ ne,
      neg_one_mul, neg_add_cancel]

/-- Exchange to a sum supported on crossings. -/
private theorem flow_exchange (k : Site) {f} (hf : LiftK f) :
    (∫ᶻ i, gate k i * (∫ᶻ j, window i j * (f i j - f j i) ∂siteZ) ∂siteZ)
      = flow k f := by
  simp only [flow, ← integralZ_const_mul]
  simp only [mul_sub, sub_mul, mul_assoc, integralZ_sub]
  congr 1
  symm
  rw [integralZ_swap_finite]
  · exact integralZ_congr' fun _ _ => integralZ_congr' fun _ _ => by rw [window_symm]
  exact ((LiftsOn.id.snd.post (lifts_gate' k)).mul (lifts_window.mul hf)).restrict _

private theorem sum_local₂ (k : Site) {p : ℝ} {f} (hf : LiftK f)
    (h : ∀ i j, f i j ≠ 0 → Local k i ∧ Local k j ∧ Price p (f i j)) :
    Price (p - span - span) (∫ᶻ i, ∫ᶻ j, f i j ∂siteZ ∂siteZ) := by
  refine sum_local k (.integralZ_finite (hf.restrict _)) fun i hi => ⟨?_, ?_⟩
  · by_contra g; apply hi
    exact (integralZ_congr' fun j _ => by_contra fun e => g (h i j e).1).trans (integralZ_zero _)
  · exact sum_local k ((LiftsOn.pair (.const i) .id).post hf) (fun _ e => (h _ _ e).2)

private theorem flow_compare {p} {f g} (hf : LiftK f) (hg : LiftK g)
    (h : ∀ i j, Local k i → Local k j → i ≠ j → Price p (f i j - g i j)) :
    Price (p - span - span) (flow k f - flow k g) := by
  simp only [flow, ← integralZ_sub, ← mul_sub]
  have l := lifts_gate' k
  refine sum_local₂ k ((((LiftsOn.id.fst.post l).sub (LiftsOn.id.snd.post l)).mul
    lifts_window).mul (hf.sub hg)) ?_
  intro i j hn
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1
  have c := sub_ne_zero.mp a
  have hi := (window_local b).gate c
  have hj := hi.trans (window_local b)
  refine ⟨hi,hj,?_⟩
  rw [← zero_add p, ← zero_add (0:ℝ)]
  exact (((price_gate ..).sub (price_gate ..)).mul (price_mask _)).mul
    (h _ _ hi hj (ne_of_apply_ne _ c))

end

/-! ## Actual and frozen kernels -/

variable [Loft] [Through] [Vapor]

def pole (x : Sh) (k : Site) : Kernel :=
  fun i j => pitch x k * cot (τ x i j) * D x i j

def frozen (x : Sh) (k : Site) (n : K) :=
  shear (massF x k) (rot (turnStep * n) (dipF x k))

omit [Vapor] in
private theorem frozen_offset (x : Sh) (k i j : Site) :
    frozen x k ((j : K)-i) = shear (massF x k) (rot (j.spin-i.spin) (dipF x k)) := by
  rw [frozen, mul_sub]
  rfl

variable [RawAD] [LoftLaws] [HullLaw] [SingleTheory] [KmanTheory]

section
variable {x : Sh} {r : ℝ} (hx : Sh.Coast r x)
include hx

private theorem stress_value [ThroughTheory] (k : Site) :
    D x k k = Loft.beta k * Through.stress (x.ρ k) (budImpact (x.lam k) (x.X k)) := by
  have g := source_good hx.near k
  rw [D, dipF, shear_smul _ _ (Through.gradAdj_regular band_ok g.third),
    shear_stress g.first.reg g.third]
  rfl

variable [FitTheory] [PlayLaw] [ArcTheory]

section
variable [ElemTheory]

private theorem no_flux (hi : Loft.tilt i = 0) (j : Site) : D x i j = 0 := by
  have g := (mass_profile hx).ensemble
  rw [D, shear, test, axial_R (g.band i) (g.quiet hi)]
  simp only [Pi.zero_apply, zero_mul, integralZ_zero]

private theorem flow_zero [Script] [PlayedAD] (hk : Loft.tilt k = 0) :
    flow k (pole x k) = 0 := by
  unfold flow
  refine (integralZ_congr' fun i _ => ?_).trans (integralZ_zero _)
  refine (integralZ_congr' fun j _ => ?_).trans (integralZ_zero _)
  by_contra e
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp e).1
  have hi := (window_local b).gate (sub_ne_zero.mp a)
  have zi : Loft.tilt i = 0 := by_contra fun h => hi.symm.active h hk
  exact e (by rw [pole, no_flux hx zi, mul_zero, mul_zero])

end

variable [ThroughTheory] [GenericTheory] [KBridgeTheory] [Script] [PlayedAD]

private theorem lifts_pole (k : Site) : LiftK (pole x k) :=
  (LiftsOn.mul (.const _) (lifts_cot hx)).mul
    (lifts_shear ((mass_profile hx).toFamily.pre (.fst .id))
      ((dip_profile hx).toFamily.pre (.snd .id)))

private theorem lifts_frozen (k : Site) : Lifts (frozen x k) :=
  lifts_shear (.const ((mass_profile hx).band k))
    ((Family.const ((dip_profile hx).band k)).rot (.mul (.const _) .id))

variable [SiteTheory] [SpinFar] [ElemTheory] [KPolarAPI] [IntegrationTheory]

private theorem flow_frozen (hk : Active k) :
    flow k (frost (frozen x k)) = D x k k := by
  rw [flow_frost (inner hk) (lifts_frozen hx _), frozen, mul_zero, rot_zero, D]
  simp only [frozen_offset]
  exact (fan hk).average ((mass_profile hx).band k) ((dip_profile hx).band k)

private theorem price_flow (k : Site) {b} (hp : Price b (Loft.tilt k)) :
    Price (2*b + 0.12*Jj) (flow k (pole x k) - D x k k) := by
  by_cases h : Loft.tilt k = 0
  · rw [flow_zero hx h, no_flux hx h, sub_self]
    exact Price.zero
  rw [← flow_frozen hx h]
  refine (flow_compare (p := 2*b + 0.20*Jj) (lifts_pole hx k)
    (lifts_frost (lifts_frozen hx k)) ?_).mono (by price [])
  intro i j hi hj ne
  have w := fan h
  have m := mass_profile hx
  have d := dip_profile hx
  rw [pole, frost, neg_sub, frozen_offset, D]
  apply Price.sub_trans (b := pitch x k * cot (τ x i j) *
    shear (massF x k) (rot (j.spin-i.spin) (dipF x k)))
  · rw [← mul_sub]
    exact ((price_pole hx k ne).mul (w.freeze m d hi hj h hp)).mono (by price [])
  · rw [← sub_mul]
    exact ((near_pole hx h hi hj ne).mul
      (w.bound (m.charge hp) ((d.charge hp).rot _))).mono (by price [])

end

/-! ## Normalized flux -/

abbrev fullCut (x : Sh) (k : Site) := ∫ᶻ i, gate k i * x.stroke i ∂siteZ
abbrev cut (x : Sh) (k : Site) := ∫ᶻ i, (if i ≠ 0 ∧ i ≤ k then x.stroke i else 0) ∂siteZ

variable [FitTheory] [PlayLaw] [ArcTheory] [ElemTheory] [Script] [PlayedAD]
  [ThroughTheory] [GenericTheory] [KBridgeTheory] [SiteTheory] [SpinFar]
  [KPolarAPI] [IntegrationTheory]
  [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [TruncTheory]

section
variable {x : Sh} {r : ℝ} (hx : Sh.Coast r x)
include hx

private theorem full_eq (k : Site) :
    pitch x k * fullCut x k = -2 * width x * flow k (pole x k) := by
  rw [← flow_exchange _ (lifts_pole hx k), fullCut, ← integralZ_const_mul, ← integralZ_const_mul]
  refine integralZ_congr' fun i _ => ?_
  rw [stroke_localize hx i (delay hx _) (delay_rev hx _) _ (weight_cot hx i)]
  simp only [← integralZ_const_mul]
  refine integralZ_congr' fun j _ => ?_
  rw [pole, pole, τ_swap x j i, cot_neg]
  ring

private theorem full_zero (hk : Loft.tilt k = 0) : fullCut x k = 0 := by
  have e := full_eq hx k
  rw [flow_zero hx hk, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (exact_pitch hx k).low.ne_zero

private theorem cut_eq (k : Site) : cut x k = fullCut x k := by
  have h (i : Site) : 0 ≤ i := by change ((0 : Site) : K) ≤ _; rw [Site.coe_zero]; exact i.nonneg
  trans fullCut x k - fullCut x 0
  · unfold fullCut cut
    rw [← integralZ_sub]
    refine integralZ_congr' fun i _ => ?_
    by_cases e : i = 0
    · simp [e,gate,h k]
    · have ne : ¬ i ≤ 0 := fun g => e (le_antisymm g (h i))
      by_cases a : i ≤ k <;> simp [gate,ne,e,a]
  rw [full_zero hx LoftLaws.tilt_zero, sub_zero]

private theorem norm_eq (k : Site) :
    -x.Δ * x.gap k / (2 * x.u k) * cut x k -
      Through.stress (x.ρ k) (budImpact (x.lam k) (x.X k)) =
    (Loft.beta k)⁻¹ * (flow k (pole x k) - D x k k) := by
  have u : width x ≠ 0 := mul_ne_zero hx.near.ledger.Δ_pos.ne' (mon_pos _).ne'
  rw [cut_eq hx, neg_mul, ← pitch, div_mul_eq_mul_div, neg_mul, full_eq hx, Sh.u, ← width,
    stress_value hx, mul_sub, inv_mul_cancel_left₀ (LoftLaws.beta_pos k).ne']
  congr 1
  rw [neg_mul, neg_mul, neg_neg, ← mul_assoc 2, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero u)]
  rw [div_eq_mul_inv, mul_comm]

end

public theorem makeFluxLaw : FluxLaw where
  axial hx k _ hk := (cut_eq hx k).trans (full_zero hx hk)
  across hx k hk := by
    rw [norm_eq hx]
    by_cases h : Loft.tilt k = 0
    · rw [h, pow_two, zero_mul, priceTilt_zero_iff, flow_zero hx h, no_flux hx h,
        sub_self, mul_zero]
    rw [priceTilt_iff (pow_ne_zero _ h)]
    obtain ⟨b,hb⟩ := exists_exact h
    exact ((hb.pow 2).low.inv.smul ((LoftLaws.beta_inv hk).mul (price_flow hx k hb.price))).mono
      (by price [])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Flux.makeFluxLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux
