module

public import OAI.NumberTheory.EllipticRank.Inv.API.Fusion
public import OAI.NumberTheory.EllipticRank.Inv.API.Empty
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α : Shape P.g} {ι : Type} [Fintype ι]

/-- Exposure of a reference split, before projection credit. See `Execution.delta`. -/
def risk (w : P.Wallet) {K I : Shape P.g} (b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) :=
  2 * w.q.minusK b k + 2 * w.wire b i - wr b - wr k - wr i

/-- Discrepancy growth through one split is bounded by risk on reference bundles,
less twice reference input projection price in alternative wallet, plus errors. -/
theorem Execution.delta {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I} {w' alt : P.Wallet} {s : P.Stamp}
    (e : w.Execution a b k i w' alt s) :
    w'.delta (s.one _) (k.prod i) ≤
      w.delta a b + (w.risk b k i - 2 * alt.q.proj b) +
      (P.s.G : ℝ)^2 * (we a + we b + we (k.prod i) + P.s.fee (K.prod I).vol) := by
  unfold Wallet.delta risk
  rw [wr_one,we_one,wr_prod,we_prod]
  pay [e.rate,e.err,e.diff,we_nn a,we_nn b,we_nn k,we_nn i,(K.prod I).vol_nonneg]

namespace Sound

variable (hw : Sound E w)
include hw

theorem proj_empty (a : Bundle P.W (α.prod (.empty _))) (h : w.Has a.slots) :
    w.q.proj a = 0 :=
  (hw.cold_same (a.proj_empty 1)).trans ((hw.core a.ctx h).zero none)

theorem risk_stub (a b : Bundle P.W α) (h : w.Has a.slots) :
    w.risk a.stub b (.nil _) ≤ w.delta a b := by
  have g : w.q.minusK a.stub b = w.q.diff a b :=
    hw.cold_same (a.minusK_stub b)
  unfold risk delta
  rw [g,wr_nil,show wr a.stub = wr a from rfl]
  cash only [hw.wire_nil a.stub h,we_nn a,we_nn b]

/-- Subadditivity of discrepancy. -/
theorem delta_pi {X : ι → Shape P.g} (a b : ∀ j, Bundle P.W (X j))
    (h : w.Has ((Bundle.pi a).slots.prod (Bundle.pi b).slots)) :
    w.delta (.pi a) (.pi b) ≤ ∑ j, w.delta (a j) (b j) := by
  let same := Bundle.diff_pi (P := Clock.dry) a b
  have g : w.q.diff (.pi a) (.pi b) ≤ ∑ j, w.q.diff (a j) (b j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.of_bag
      (by rw [← same.bag,Bundle.slots_diff])))
  simp only [delta,wr_pi,we_pi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  cash only [g]

variable {K I : ι → Shape P.g} (b : ∀ j, Bundle P.W ((K j).prod (I j)))
  (k : ∀ j, Bundle P.W (K j)) (i : ∀ j, Bundle P.W (I j))

/-- Risk subadditive for batch of splits. -/
theorem risk_pi
    (h : w.Has ((Bundle.fuse b).slots.prod ((Bundle.pi k).prod (Bundle.pi i)).slots)) :
    w.risk (.fuse b) (.pi k) (.pi i) ≤ ∑ j, w.risk (b j) (k j) (i j) := by
  rw [Bundle.slots_prod] at h
  let same := Bundle.minusK_fuse (P := Clock.dry) b k
  have g : w.q.minusK (.fuse b) (.pi k) ≤ ∑ j, w.q.minusK (b j) (k j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.sub (by
      rw [← same.bag,Bundle.slots_minusK]
      simp only [SlotList.bag_prod]
      exact add_le_add le_rfl le_self_add)))
  have t := hw.wire_pi b i (h.sub (by
    simp only [SlotList.bag_prod]; exact add_le_add le_rfl le_add_self))
  simp only [risk,show wr (.fuse b) = wr (.pi b) from rfl,wr_pi,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  cash only [g,t]

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
