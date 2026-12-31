module

public import OAI.NumberTheory.Langlands.BlochKato.World.Premium
import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCap

/-!
# A sail as a convolution track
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

abbrev tariff (z : Cash) :=
  Price.adjust (W.stage.gauge 0) (W.poise z)

namespace Sail

open Analysis.Langlands

def track (S : b.Sail i) (z : Cash) : Track G W.mega.space where
  u := S.u
  X P := S.sail P.young
  p := tariff z
  d₀ := S.d
  d := S.d + 1
  t := S.aim
  b := S.premium z
  μ := S.drift

variable {S : b.Sail i}

omit [LMS.CompletionTheory] [BasicAPI] [Fintype T.Bad] in
theorem cap_cut [(W.stage.slots).DivisorAlgebra] {P} (p : S.Ok P) :
    ∃ D : (A).Divisor, D.deg ≤ S.d ∧ S.sail P ≤ D P.dawn := by
  let D := S.H.cap
  let F := (A).slotDivisor (.single 0 S.m.cap.toProfile)
  refine ⟨D+F, ?_, sup_le ?_ ?_⟩
  · rw [Slots.Divisor.deg_add]
    unfold F
    rw [Slots.deg_slotDivisor, MP.mass_single, Age.mass_toProfile S.requests.fits.cap_compact
      S.requests.fits.cap_nonneg]
    exact S.sum_cap
  · have m : F ≤ D + F := le_add_self
    apply le_trans _ (Slots.Divisor.monotone P.dawn m)
    dsimp [F]
    rw [Slots.slotDivisor_apply]
    exact Motif.slot_le_cap _ _ b.stagePayload.mds S.requests.fits S.requests.partition
  · have m : D ≤ D + F := le_self_add
    exact (encloses p).below.trans (Slots.Divisor.monotone _ m)

omit [LMS.CompletionTheory] [BasicAPI] [Fintype T.Bad] in
theorem ok_young {u j} (su : S.u ⊆ u)
    {P : Chart (C.G k) ℝ} (p : Good j u P) (d : S.d < P.width) :
    S.Ok P.young :=
  ⟨fun r => p.away (su r), by simpa [Chart.young] using d⟩

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e

theorem tariff_eq {P z} (p : S.Ok P) (a : ∀ j, Apart (z j) P.wire) :
    tariff z (S.sail P) = (↑(S.premium z + (P.width - S.aim) * S.drift) : EReal) := by
  rw [premium_eq e p a, sub_add_cancel, tariff, Price.adjust, EReal.coe_sub]
  congr 1
  exact (EReal.coe_ennreal_toReal (finite e.motif p).ne).symm

theorem valid_track [W.stage.slots.DivisorAlgebra] {u} (su : S.u ⊆ u)
    {z : Cash} (s : z.Based S.u) (j) :
    Track.Valid (A) (S.track z) j u where
  support := su
  nonneg := S.nonneg
  wide := lt_add_one _
  gen p q d d' := by
    have t := gen (ok_young su p d) (ok_young su q d')
    rwa [Chart.dawn_young p.fresh,Chart.dawn_young q.fresh] at t
  cap p d := by
    have t := cap_cut (ok_young su p (d.symm ▸ lt_add_one _))
    rwa [Chart.dawn_young p.fresh] at t
  size p d := by
    have t := size e.motif (ok_young su p d.1)
    rwa [Chart.dawn_young p.fresh] at t
  price p d := by
    have q := ok_young su p d.1
    have t := tariff_eq e q (s.fresh S.near q.1)
    rw [Chart.young,Chart.width_reindex] at t
    exact t

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
