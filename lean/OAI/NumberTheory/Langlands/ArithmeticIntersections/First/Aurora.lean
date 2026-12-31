module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.EarlyEnergyTheory.EarlyEnergyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BillingMixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay
public import OAI.NumberTheory.Langlands.BaseAmbient

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI

/-!
# Price bootstrap

Medium digit tests + pairing give a spectral energy; the modes theorem
gives spectrum. Pricing then applies to that same pair and gives affine
dependence on width. So if the affine-upgrade implication is available,
one gets full slots.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith Price

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {n : ℕ} {m : o.Axes} {W : o.Width}
  {B : Base} [B.R.Full]

lemma Machine.Paired.relay (hp : M.Paired B n m W)
    (h : M.Medium) (hm : 0 < m.ρ) (hw : 0 < W.w) :
    ∃ (Y : B.R.Bundle) (E : Reed (T.K n) Y.Cut)
      (P : ScorePair (M.Slab (T.K n) m W) Y.Cut), Relay E P (B.pal (T.K n)) := by
  obtain ⟨Y,P,hn,ha,hr⟩ := hp
  obtain ⟨E,he,hs⟩ := ha.exists_sync (h.toSlots.valid hm hw)
  exact ⟨Y,E,P,h,hm,hw,hn,hr,he,hs⟩

lemma standardGood [HaveCanSpec] [B.Regular] (K : GField) :
    (B.pal K).Good :=
  Base.Regular.pal_good _ _ (fun _ => inferInstance)

lemma ambient [HaveTiltTrick] [B.Regular] : B.R.Ambient :=
  HaveTiltTrick.ambient (fun n => B.prime (Infinite.natEmbedding _ n))
    (fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e)))

theorem aurora [ScoutTheory] [FirstTests] [Win.RoomAPI] [HaveCanSpec] [HaveTiltTrick]
    [EvalRank] [HaveGroupingKit] [EpochTheory] [Packet.Energization] [HaveHorizonFrob] :
    EarlyEnergyTheory where
  energy {_ T _ B} _ _ {n _ _} h hm hw hp := by
    have : B.R.Ambient := ambient
    obtain ⟨Y,E,P,r⟩ := hp.relay h hm hw
    have hg := standardGood (B := B) (T.K n)
    obtain ⟨U,_,hU⟩ := (r.preprice hg (ScoutTheory.distantGap h)).spectrum_billing
      hg r.full.toValid.r_pos hw
    exact ⟨U,hU⟩

theorem sunrise [EarlyEnergyTheory] [ModesTheory.{0}] : EarlyTheory :=
  ⟨fun h hm hw hp =>
    let ⟨_, he⟩ := EarlyEnergyTheory.energy h hm hw hp
    he.spectrum⟩

namespace Machine

variable {F : GField} {f : Profile F.G}

lemma relay_height {R : Arith} [R.Coherent] [R.Complete]
    {Y : R.Bundle} {E : Reed F Y.Cut} {P : ScorePair (M.Slab F m W) Y.Cut}
    {A : Palette R (T.K n)} (h : Relay E P A)
    (hp : Priced F Y (P.ratio * m.r F) W.w E.slot)
    (hf : f.Step) (hw : f.mass < W.w) :
    M.h (M.slot F m W f) = ↑(m.r F * (W.w * f.moment + intercept F f) : ℝ) := by
  have := (h.height hf).symm.trans (hp.affine f hf hw)
  apply_fun (fun t : EReal => ((P.ratio⁻¹ : ℝ) : EReal) * t) at this
  rwa [← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ P.pos.ne', EReal.coe_one, one_mul, one_mul] at this

lemma Slots.full_height (h : M.Slots) (hf : f.Step) (hw : W.w ≤ f.mass) :
    M.h (M.slot F m W f) = 0 := by
  rw [h.slot_top hf hw, Engine.h]
  exact (congrArg Neg.neg ((M.flat 0).d_top _)).trans (neg_zero)

lemma Slots.height_zero (h : M.Slots) (hf : f.Step) (hz : m.ρ = 0) :
    M.h (M.slot F m W f) = ↑(m.r F * (W.w * f.moment + intercept F f) : ℝ) := by
  have hr : m.r F = 0 := by rw [OrdFrame.Axes.r, hz, zero_mul]
  have he : (⊥ : M.Slab F m W) = M.slot F m W f :=
    eq_of_le_of_rk_ge bot_le (by rw [h.slot_rank hf, hr, zero_mul, rk_bot])
  rw [← he, Engine.h, M.d_bot, hr, zero_mul, EReal.coe_zero, neg_zero]

variable [ScoutTheory] [FirstTests] [Win.RoomAPI] [HaveCanSpec] [HaveTiltTrick]
  [B.Regular] [PricingTheory]

lemma Supplied.level_height (h : M.Medium) (hs : M.Supplied B)
    {f : Profile (T.K n).G} (hf : f.Step) (hw : f.mass < W.w) :
    M.h (M.slot (T.K n) m W f) =
      ↑(m.r (T.K n) * (W.w * f.moment + intercept (T.K n) f) : ℝ) := by
  rcases m.nonneg.eq_or_lt with hz|hm
  · exact h.toSlots.height_zero hf hz.symm
  have wp := f.mass_nonneg.trans_lt hw
  obtain ⟨Y,E,P,r⟩ := (hs n m W hm wp).relay h hm wp
  have : B.R.Ambient := ambient
  have hg := standardGood (B := B) (T.K n)
  exact relay_height r ((r.preprice hg (ScoutTheory.distantGap h)).priced hg) hf hw

lemma Supplied.upgrade (h : M.Medium) (hp : M.Primed) (hs : M.Supplied B) :
    M.Full := by
  apply hp
  intro n m U W f hf hu hw
  rw [hs.level_height h hf hu, hs.level_height h hf hw, ← EReal.coe_add]
  congr 1
  ring

end Machine

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
