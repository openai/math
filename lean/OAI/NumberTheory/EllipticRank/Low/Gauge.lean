module
public import OAI.NumberTheory.EllipticRank.Low.Auction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

theorem offered (u : b.C.Zone a) {v : b.C.Zone a} {x} (h : b.Bid v x) :
    b.ht u ≤ x + b.τ * rink u v :=
  let ⟨_,cheap,e,s⟩ := h
  (b.ht_le u cheap e).trans (add_le_add (Tune.clip_le_of (b.total_nonneg _) s) le_rfl)

theorem below (u : b.C.Zone a) : b.ht u < b.limit a := by
  have bot : b.Bid (⊥ : b.C.Zone a) 0 := ⟨_,b.s.spool.cheap_bot,Screens.bot, by
    rw [total_bot]; exact b.t.zero⟩
  apply (b.offered u bot).trans_lt
  rw [zero_add,rink,Zone.leak_bot,Zone.bot_leak,add_zero]
  exact (mul_le_mul_of_nonneg_left (Zone.dim_mono (Spool.roof_all u))
    b.τ_nonneg).trans_lt (lt_add_of_pos_right _ zero_lt_one)

abbrev pool : Pool b.bar b.τ b.pct where
  Bid := b.Bid
  ht := b.ht
  legal_ht := b.legal_ht
  lip_nn := b.τ_nonneg
  pct_nn := b.pct_nonneg
  minimum u :=
    let ⟨V,v,cheap,e,w⟩ := b.sold u
    have h : b.cost V < b.limit _ :=
      (le_add_of_nonneg_right (mul_nonneg b.τ_nonneg (rink_nonneg u v))).trans_lt
        (w.ge.trans_lt (b.below u))
    ⟨v, b.cost V, ⟨V,cheap,e,Tune.clip_span (b.total_nonneg _) h⟩,w⟩
  offered := b.offered
  nonneg := b.bid_nonneg
  prod := b.bid_prod
  grade := b.bid_grade

abbrev gauge : QGauge b.L b.P b.labels b.d b.reel.sig :=
  b.pool.gauge (max b.pct (b.L.res b.L.v)⁻¹) (le_max_left ..) (by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) b.τ_nonneg)
    rw [τ,mul_comm (factor _),← mul_assoc,inv_mul_cancel₀ b.v_pos.ne',one_mul])

theorem ht_vs (U : Film b.cold a) (hU : b.s.spool.Cheap U)
    {u : b.C.Zone a} (e : Screens U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total U / b.t.unit).val := by
  have h := b.ht_le u hU e
  rw [ask,rink_self,mul_zero,add_zero] at h
  exact le_trans' h (Tune.clip_le (b.total_nonneg _))
where
  le_trans' {x y : b.L.R} {z : ℝˢ} (h : x ≤ y)
      (k : y.val ≤ₐ[b.L.v] z) : x.val ≤ₐ[b.L.v] z := by rtrop

end Booth
