module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Offer
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Stamp
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Stack
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Winning nearly full surplus

Quote an offer quiet enough; use the low-system flag of that offer, at threshold τ + δ.
`prize_step` estimates mixed readings at each ω (of the threshold cut and of the
transformed flag). `finance` relates the latter reading to the cost of the cut:
pairing against projected pin. `pay` shows that the objective in the premise
of Tier's flattening lemma approaches full event probability.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
  {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]
variable {J : Joint H L Ω} {j : B.Emb L} {i : B.Emb H}

namespace Offer

variable (o : Offer J j) (τ : ℝ) {δ : ℝ}

lemma prize_step (hd : 0 < δ) {η} (he : 0 < η) (ω) (hn : o.variance ω ≤ η ^ 2) (f : ℝ) :
    f + δ * prize τ δ f ≤ J.pair ω o.pin (stamp τ δ o.F) +
      (if τ < f then 2 * δ else 0) * J.pair ω o.pin (.ind (o.F.ge (τ + δ))) +
      3 * (max (f - o.bid ω) 0 + η) := by
  rw [o.bid_rate, o.quote_rate, o.quote_rate, RankHom.mapScore_ind,
    stamp, RankHom.mapScore_map]
  exact prize_rate τ (o.flag_bd ω) o.nn (o.mass_cut ω) f hd he hn

variable [TierKit] [B.Attained] [B.HasTransverse]
variable [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]

lemma finance (hd : 0 < δ) (ha : J.Agree i j) (hm : J.Test i m) :
    (∫ ω, J.pair ω o.pin (stamp τ δ o.F) ∂m) +
      δ * ((j.rankHom o.X).mapScore (proj i o.pin)).pair (.ind (o.F.ge (τ + δ))) ≤ 0 := by
  have hp := TierKit.l2 i o.pin_bd.l2
  have n := TierKit.nonneg i o.pin_bd.l2.l1 o.pin_nn
  have n' := (j.rankHom o.X).mapScore_mono n
  rw [RankHom.mapScore_zero] at n'
  have cover := TierKit.single hm ha o.pin_bd (stamp_bounded τ o.bd δ)
  refine (add_le_add cover le_rfl).trans ((bill τ o.bd (hp.mapScore _) n' hd).trans ?_)
  rw [Score.pair_comm, (o.bd.l2.pair_by_layer (hp.mapScore _)).2]
  refine integral_nonpos fun t => show _ ≤ (0 : ℝ) from ?_
  rw [Score.pairLayer]
  split
  · rename_i h
    rw [(Score.ge_eq_top ..).mpr ((Score.constant_mono h).trans n'), Score.pair_ind_top]
    exact sub_nonpos.mpr le_rfl
  · rw [sub_zero, RankHom.ge_mapScore, WireSys.Emb.rankHom_apply]
    simpa only [zero_mul] using o.thin ((proj i o.pin).ge t)

end Offer

variable [TierKit] [B.Attained] [B.HasTransverse]
variable [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]
variable [H.Independent] [L.Independent]

lemma pay (τ : ℝ) {f} (t : Tilt m f) (s : Sums j) (b : Bids (pool J j) m f)
    (ha : J.Agree i j) (hm : J.Test i m) (ε) (he : 0 < ε) :
    ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ k * rk x = 1 ∧
      let F := (Score.ind x).scale k
      m.real (gain τ f) - ε ≤ 2 * (∫ ω in gain τ f, J.pair ω F (.ind y) ∂m) -
        ((j.rankHom X).mapScore (proj i F)).pair (.ind y) := by
  obtain ⟨p, hp, δ, hd, η, hη, h⟩ := t.threshold τ b he
  obtain ⟨o, rfl, v⟩ := quiet s hp (pow_pos hη 2)
  have i := J.integrable_pair (μ := m) o.pin_bd.l2 o.bd.l2
  have j' := J.integrable_pair (μ := m) o.pin_bd.l2 (stamp_bounded τ o.bd δ).l2
  have z := J.integrable_pair (μ := m) o.pin_bd.l2 (Score.bounded_ind (o.F.ge (τ + δ))).l2
  exact ⟨_, o.x, o.F.ge (τ + δ), o.k, o.nn, o.mass,
    h _ _ _ i j' z (fun ω => o.prize_step τ hd hη ω (v ω) _) (o.finance τ hd ha hm)⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
