module

public import OAI.NumberTheory.Langlands.BlochKato.World.Exchange
import OAI.NumberTheory.Langlands.BlochKato.World.PoiseContinuity

/-!
# The adjusted fee of a sail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable [Fintype T.Bad] {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

namespace Sail

variable (S : b.Sail i)

def premium (z : Cash) : ℝ :=
  Classical.epsilon fun a => ∀ Q, S.Ok Q → (∀ p, Apart (z p) Q.wire) →
    a = S.fee Q - W.poise z (S.sail Q) - (Q.width - S.aim) * S.drift

/-- Negative premium plus spectral score of the underlying mean stitch. -/
def revenue (z : Cash) := T.score.Q S.m.mean - S.premium z

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e

variable {S}

theorem premium_eq {Q z} (q : S.Ok Q) (a : ∀ p, Apart (z p) Q.wire) :
    S.premium z = S.fee Q - W.poise z (S.sail Q) - (Q.width - S.aim) * S.drift := by
  refine Classical.epsilon_spec (p := fun c => ∀ P, S.Ok P → (∀ p, Apart (z p) P.wire) →
    c = S.fee P - W.poise z (S.sail P) - (P.width - S.aim) * S.drift)
    ⟨S.fee Q - W.poise z (S.sail Q) - (Q.width - S.aim) * S.drift, ?_⟩ Q q a
  intro P p d
  have h := e.across z q p a d
  unfold bid at h
  linarith only [h]

theorem revenue_eq {Q z} (q : S.Ok Q) (a : ∀ p, Apart (z p) Q.wire) :
    S.revenue z = S.bid z Q := by
  have sq : T.score.Q S.m.mean = T.score.Q S.l.mean := by
    rw [Stitches.motif_mean]
    cases !i
    · rfl
    · exact b.stagePayload.sound.Q_check _
  rw [revenue,sq,premium_eq e q a,bid]; abel

end Sail

omit [HaveMarker] [LMS.CompletionTheory] [BasicAPI] in
theorem pack_round {u} (l : Local u) {d : ℝ} (nd : 0 ≤ d) :
    ∃ P : Pack, P.wire ∉ u ∧ d < P.size ∧ P.size ≤ d + 1 := by
  obtain ⟨⟨_,c⟩,rfl,a⟩ := l.exists_notMem (.inl (⌊d⌋₊+1))
  refine ⟨⟨⌊d⌋₊+1,c⟩,a,?_⟩
  change d < ((⌊d⌋₊+1 : ℕ):ℝ) ∧ ((⌊d⌋₊+1 : ℕ):ℝ) ≤ _
  push_cast
  exact ⟨Nat.lt_floor_add_one d, by gcongr; exact Nat.floor_le nd⟩

def _root_.OAI.NumberTheory.Langlands.BlochKato.World.Basket.Based (z : Cash) (u) := ∀ p, Supports u (z p)

omit [HaveMarker] [BasicAPI] [Fintype T.Bad] in
theorem _root_.OAI.NumberTheory.Langlands.BlochKato.World.Basket.exists_based (z : Cash) :
    ∃ u, Local u ∧ z.Based u := by
  choose u l t using fun p => Mega.Ref.supported (z p)
  exact ⟨_,Local.iUnion_countable l,fun p => (t p).mono (Set.subset_iUnion u p)⟩

omit [HaveMarker] [BasicAPI] [Fintype T.Bad] in
theorem _root_.OAI.NumberTheory.Langlands.BlochKato.World.Basket.Based.fresh {z : Cash} {u} (s : z.Based u)
    (l : Local u) {w} (a : w ∉ u) : ∀ p, Apart (z p) w :=
  fun p => apart_wire.mpr ⟨_,l,s p,a⟩

namespace Sail

variable (S : b.Sail i)

omit [BasicAPI] [Fintype T.Bad] in
theorem round (z w : Cash) :
    ∃ P : Pack, S.Ok P.chart ∧ P.size ≤ S.d+1 ∧
      (∀ j, Apart (z j) P.wire) ∧ ∀ j, Apart (w j) P.wire := by
  obtain ⟨_,l,s⟩ := z.exists_based
  obtain ⟨_,r,t⟩ := w.exists_based
  obtain ⟨P,a,d,h⟩ := pack_round ((S.near.union l).union r) S.nonneg
  refine ⟨P, ⟨fun e => a (.inl (.inl e)),by simpa using d⟩, h, ?_, ?_⟩
  · exact s.fresh l fun e => a (.inl (.inr e))
  · exact t.fresh r fun e => a (.inr e)

variable [LMS.JTheory.{0}]
variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e

theorem dist_premium (z w : Cash) :
    dist (S.premium z) (S.premium w) ≤ (S.d+1) * ∑ p, dist (z p) (w p) := by
  obtain ⟨P,q,n,a,r⟩ := S.round z w
  rw [premium_eq e q a,premium_eq e q r,dist_sub_right,dist_sub_left,poise,poise,Finset.mul_sum]
  have g : S.sail P.chart ≤ Cut.axis P.keys := by
    have t := (has q).2
    rwa [Slots.obj_hi] at t
  refine (dist_sum_sum_le ..).trans (Finset.sum_le_sum fun p _ =>
    (W.dist_tip_le _ _ _ g).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg))
  rwa [Pack.card_keys]
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
