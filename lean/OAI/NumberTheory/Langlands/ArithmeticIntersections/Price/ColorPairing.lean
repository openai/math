module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ToyIndex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.FirstDetect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC

/-!
# Price law available given only pairing for the colored ramps

Use with SecondPrices.active, applying in particular on any trimmed
ultrapower and pairing as in fixed:restriction (after First results,
not used to prove them). No assumption here that this particular
pairing includes tests on digit-index cuts.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory Mixed First
open scoped BigOperators NNReal

set_option autoImplicit false

section restrict

variable {o : OrdFrame} {T : PlaceTower} {G : Engine o T} {X : o.plan.rows}
  {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]

private theorem const_gt {M : Type} [CompleteLattice M] (a t : ℝ) :
    (Score.constant a : Score M).gt t = if t < a then ⊤ else ⊥ := by
  split_ifs with h
  · exact top_unique (le_trans (by simp) ((Score.constant a).ge_le_gt h))
  · rw [Score.gt]
    exact bot_unique (iSup₂_le fun s hs => by simp [((not_lt.mp h).trans_lt hs).not_ge])

theorem constant_of_rank_gt
    {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    {a r : ℝ} {y : Score N} (ht : rk (⊤ : N) = r * rk (⊤ : M))
    (h : ∀ t, rk (y.gt t) = r * rk ((Score.constant a : Score M).gt t)) :
    y = Score.constant a := by
  apply Score.ext_gt
  intro t
  specialize h t
  rw [const_gt] at *
  split_ifs at *
  · exact eq_of_le_of_rk_ge le_top (by rw [ht,h])
  · exact (eq_of_le_of_rk_ge bot_le (by simp [h])).symm

private theorem const_finite (a t : ℝ) :
    G.h (X := X) ((Score.constant a).gt t) < ⊤ := by
  rw [G.finite_iff, const_gt]
  split_ifs
  · exact G.d_top_ne_bot X
  · simp [G.d_bot]

theorem scale_eq_zero {a : ℝ} (ha : a ≤ 0) (x : Score N) : x.scale a = 0 := by
  trans x.scale 0
  · simp [Score.scale, max_eq_right ha]
  · exact x.scale_zero

/-- Restrict to pairs where the source has finite-height strict levels. -/
private def fin (P : ScorePair (Sb (G.gen X)) N) : ScorePair (Sb (G.gen X)) N where
  ratio := P.ratio
  pos := P.pos
  rel x y := P.rel x y ∧ ∀ t, G.h (x.gt t) < ⊤
  const a := ⟨P.const a,const_finite a⟩
  shift_rel h a := ⟨P.shift_rel h.1 a, fun t => by rw [Score.gt_addConst]; exact h.2 _⟩
  scale_rel h a := by
    refine ⟨P.scale_rel h.1 a, fun t => ?_⟩
    rcases le_or_gt a 0 with ha|ha
    · rw [scale_eq_zero ha]
      exact const_finite 0 t
    · rw [Score.gt_scale _ ha]
      exact h.2 _
  sup_rel h h' := ⟨P.sup_rel h.1 h'.1,
    fun t => by rw [Score.gt_sup]; exact G.finite_sup (h.2 t) (h'.2 t)⟩
  rank_gt h := P.rank_gt h.1
  bounded_left h := P.bounded_left h.1

private theorem fin_cut {P : ScorePair (Sb (G.gen X)) N} {u v} (h : (fin P).cut u v) :
    P.cut u v ∧ G.h u < ⊤ := by
  obtain ⟨_,_, hxy,rfl,rfl⟩ := h
  exact ⟨⟨_,_,hxy.1,rfl,rfl⟩, hxy.2 _⟩

end restrict

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Arith} [R.Ambient] {n : ℕ} {m : o.Axes} {W : o.Width}
  {X : R.Bundle} {P : ScorePair (M.Slab (T.K n) m W) X.Cut}
  {A : Palette R (T.K n)}

/--
Hypotheses on one level of pairing. More economical than the pairing
outputs for fixed:restriction: we need colored ramps and constants
in the domain, basic operations and one-test laws; and on strict levels
when the source has finite height we need pairing for costs and bills.
-/
structure ColorPairing (M : Machine o T) (A : Palette R (T.K n))
    (P : ScorePair (M.Slab (T.K n) m W) X.Cut) : Prop where
  colors : PairsColors (M.reed (T.K n) m W) W.w P
  costs {u v} : P.cut u v → M.h u < ⊤ → X.d v = P.ratio * M.d _ u
  bills (w) {x y u v} : P.rel x y → 0 ≤ x → 0 ≤ y → P.cut u v → M.h u < ⊤ →
    (A.spec w).bill X y v = P.ratio * (M.ar n).bill w _ x u

private theorem res (hc : ColorPairing M A P) :
    (fin P).Resonant (M.ar n) _ A X where
  costs := fun _ _ h =>
    ⟨M.finite_iff.mp (fin_cut h).2, hc.costs (fin_cut h).1 (fin_cut h).2⟩
  bills := fun w _ _ _ _ hr h0 h => hc.bills w hr.1 h0 ((P.zero.le hr.1).mp h0)
    (fin_cut h).1 (fin_cut h).2

theorem colorPairing_of (ha : (M.reed (T.K n) m W).Admits P)
    (hr : P.Resonant (M.ar n) _ A X) : ColorPairing M A P where
  colors b _ := ha.ramp b.step
  costs h _ := (hr.costs h).2
  bills w _ _ _ _ hp h0 _ h _ := hr.bills w hp h0 h

local notation "D" => M.reed (T.K n) m W

private theorem col (hc : ColorPairing M A P)
    (hf : M.Full) (hd : (D).Valid (m.r (T.K n)) W.w) : PairsColors D W.w (fin P) := by
  intro b hb
  obtain ⟨_,h⟩ := hc.colors b hb
  refine ⟨_, h, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · have e : ((D).ramp b.profile).gt t = ⊤ :=
      top_unique ((le_trans (by change ⊤ ≤ (Score.constant 0).ge 0; simp)
        ((D).ramp_nonneg b.profile 0)).trans
        (Score.ge_le_gt _ ht))
    rw [e]
    exact M.finite_iff.mpr (M.d_top_ne_bot _)
  · rw [hd.gt_ramp b.step ht]
    exact hf.slot_fin (b.step.smul _)

variable {E : Reed (T.K n) X.Cut}
local notation "r₂" => P.ratio * m.r (T.K n)

/- Same argument as Relay.weakCheap using toy sync. -/
private theorem cheap (hd : (toy D).Valid (m.r (T.K n)) W.w)
    (hf : M.Full) (hs : (toy D).Sync E P) (he : E.Full r₂ W.w)
    (hr : P.Resonant (M.ar n) _ A X) :
    WeakCheap X r₂ W.w E.slot := by
  have cost {f : Profile (T.K n).G} (h : f.Step) :
      -X.d (E.slot f) = P.ratio * M.h (M.slot (T.K n) m W f) := by
    rw [(hr.costs (hs.slot hd he.toValid h)).2, Engine.h, mul_neg]
    rfl
  intro ℓ hl hℓ
  refine ⟨M.C (T.K n) / ℓ^2, fun x c g hc hw => ?_⟩
  let b : Bin (T.K n) := ⟨x,x+ℓ,g,c,by simpa using hl, by simpa using hℓ,hc⟩
  have eb : b.ℓ = ℓ := add_sub_cancel_left ..
  have hfee : W.w + c * (M.C (T.K n) / ℓ^2) = b.fee (M.C (T.K n)) W.w := by
    rw [Bin.fee, eb]
    dsimp [b]
    ring
  have hb : b.profile.mass ≤ W.w := (mass_leg_le x g hl.le hc.le).trans hw.le
  change -X.d (E.slot b.profile) ≤ ↑(r₂ * b.profile.moment * _ : ℝ)
  rw [cost b.step, hfee, mul_assoc P.ratio, OrdFrame.Axes.r, mul_assoc m.ρ]
  rw [show (Module.finrank ℚ (T.K n) : ℝ) * b.profile.moment = b.ω from b.moment,
    mul_assoc, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (hf.slot_cost b hb) (EReal.coe_nonneg.mpr P.pos.le)

variable [PricingTheory] [Win.RoomAPI] [FirstTests]

private theorem active_toy (hg : A.Good) (hf : M.Full)
    (hm : 0 < m.ρ) (hw : 0 < W.w) (hn : X.Neutral)
    (hs : (toy D).Sync E P) (he : E.Full r₂ W.w)
    (hr : P.Resonant (M.ar n) _ A X) :
    IsActive A X r₂ W.w E.slot := by
  have sl : IsSlots X r₂ W.w E.slot :=
    { neutral := hn
      rank := (Sb.rk_top _).symm.trans he.rank_top
      mult_nonneg := he.toValid.r_pos.le
      width_nonneg := hw.le
      slot_rank := he.slot_rank
      slot_sup := he.slot_sup }
  have hd : (toy D).Valid _ _ := toy_valid (hf.toSlots.valid hm hw)
  suffices ∀ v, PairApex r₂ (logPrime v.p) (coeff v) (Fits W.w) (sector2 E A v) ∧
      BlocksMatch r₂ (logPrime v.p) (coeff v) (Fits W.w) (sector2 E A v) from
    sl.isActive hg (cheap hd hf hs he hr) (fun v => (this v).1) (fun v => (this v).2)
  intro v
  have := hg.spec v
  let Q := (M.ar n).rooms (M.shift n) v (tape (T.K n) m W)
  have t : Transmits Q.prism ((A.spec v).prism X) (toy D) E P (m.r (T.K n)) r₂ W.w :=
    ⟨hd, he.toValid, rfl, hs, hr.prism_bills v Q⟩
  have h := FirstTests.thick le_rfl hf hm hw v
  have ev : v.restrict (GField.incl le_rfl) = v := by
    rw [GField.incl, LField.incl_refl, FinPlace.restrict_id]
  rw [ev] at h
  exact ⟨(blend₂ A v E).apex (fun _ => t.apex_full ((blend₁ Q).apex fun _ => h.1)),
    (blend₂ A v E).blocks (fun _ => t.blocks_full ((blend₁ Q).blocks fun _ => h.2))⟩

/-- Active slots from any pairing just on colors. -/
theorem ColorPairing.active (hc : ColorPairing M A P)
    (hf : M.Full) (hg : A.Good)
    (hm : 0 < m.ρ) (hw : 0 < W.w) (hn : X.Neutral) :
    ∃ E : Reed (T.K n) X.Cut,
      (∀ f : Profile (T.K n).G, f.Step → P.rel ((D).ramp f) (E.ramp f)) ∧
      E.Full r₂ W.w ∧ IsActive A X r₂ W.w E.slot := by
  have hd : (D).Valid _ _ := hf.toSlots.valid hm hw
  obtain ⟨E,he,hs⟩ := (toy_admits hd (col hc hf hd)).exists_sync (toy_valid hd)
  exact ⟨E, fun _ h => (hs.ramp h).1, he, active_toy (P := fin P) hg hf hm hw hn hs he (res hc)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
