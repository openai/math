module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Triangle rank from an auction on actual raw words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup
open scoped Topology

namespace Station

open scoped ENNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

def Slice.chart (p : Slice G ι) (c : Copy) : Chart G ι := ⟨⟨p.level, c⟩, p.base⟩

omit [LinearOrder ι] in
theorem Slice.width_chart (p : Slice G ι) (c : Copy) :
    (p.chart c).width = p.width := by
  rw [Chart.width, size_high _ p.high]; rfl

variable (p q : Slice G ι)

local notation "P" => p.chart ∅
local notation "Q" => q.chart univ

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
theorem wire_ne : (P).wire ≠ (Q).wire :=
  fun e => empty_ne_univ (congrArg Wire.copy e)

private def place : (p.w.pair q.w).Placement where
  wire := Sum.elim (fun _ => (P).wire) (fun _ => (Q).wire)
  injective := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (wire_ne p q h).elim
    · exact (wire_ne p q h.symm).elim
    · rfl
  tag := by rintro (_|_) <;> rfl

open scoped Pointwise
open scoped Classical

variable (T : K.Stabilization)

private def liftPot (z : Corner.P K (p.w.pair q.w)) : Cut T.space :=
  Cut.copies ((P).pack.keys + (Q).pack.keys) (T.put (place p q) z)

private theorem lift_rk (z) :
    (liftPot p q T z).rk =
      stationSize p.level * stationSize q.level * (K.sys _).len z := by
  rw [liftPot, Cut.rk_copies, Pack.card_add_keys (wire_ne p q), T.len_put, Nat.cast_mul]
  exact congrArg₂ (fun x y => x * y * _)
    (size_high (P).pack p.high) (size_high (Q).pack q.high)

private theorem lift_sup (x y) :
    liftPot p q T (x ⊔ y) = liftPot p q T x ⊔ liftPot p q T y := by
  rw [liftPot, RawPP.Hom.app_sup, Cut.copies_sup]
  rfl

end

variable (A : Station G ι K) (T : K.Stabilization) (m : A.MDS)
local notation "F" => PreForum.slots (Forum.toPreForum (A.forum T m))
open scoped Classical

private theorem vault_lo :
    liftPot p q T (A.vault p q) = ((F).box P Q).lo := by
  rw [Slots.box, Ivl.tensor_lo, Slots.obj_hi, Slots.obj_hi, Slots.obj_lo, Slots.obj_lo,
    Slots.atPack, Slots.atPack, Cut.axis_copies, Cut.axis_copies, Cut.tensor_copies,
    Cut.tensor_copies, inf_top_eq, top_inf_eq, PreForum.core_slots,
    A.slot_forum_high _ _ _ p.high, A.slot_forum_high _ _ _ q.high]
  rw [vault, lift_sup, liftPot, liftPot, T.put_cyl, T.put_cyl]
  rfl

private theorem plus_tile (i : ι) (s t : Strip G) :
    liftPot p q T (A.box p q ⟨i, s.profile, t.profile⟩) ⊔ ((F).box P Q).lo =
      (F).tile P Q i s t := by
  rw [Slots.tile, Slots.rect, Ivl.rect, Slots.slot_eq, Slots.slot_eq, Slots.atPack, Slots.atPack,
    Cut.tensor_copies, PreForum.core_slots,
    A.slot_forum_high _ _ _ p.high, A.slot_forum_high _ _ _ q.high]
  rw [box, liftPot, Corner.pair, RawPP.Hom.app_inf, T.put_cyl, T.put_cyl]
  rfl

private theorem payout_eq (s) :
    A.payout p q s = ((F).box P Q).size (liftPot p q T (A.pot p q s)) := by
  rw [Ivl.size, ← vault_lo, lift_rk, lift_rk, ← mul_sub]
  rfl

private theorem lift_le {s : Finset (Bid G ι)} {w} :
    liftPot p q T (A.pot p q s) ≤ w ↔
    ((F).box P Q).lo ≤ w ∧ ∀ b ∈ s, liftPot p q T (A.box p q b) ≤ w := by
  induction s using Finset.induction_on with
  | empty => simp [pot, vault_lo p q A T m]
  | @insert b s _ ih =>
    have : A.pot p q (insert b s) = A.box p q b ⊔ A.pot p q s := by
      rw [pot, pot, Finset.sup_insert, sup_left_comm]
    rw [this, lift_sup, sup_le_iff, ih, and_left_comm, Finset.forall_mem_insert]

/-- With no independent-width hypotheses, identify a triangle in the stabilized
coordinate calculus with finite suprema on the raw pair. -/
theorem small_isLUB (f : Profile G) :
    IsLUB (A.payouts p q (Bid.Small f)) (((F).box P Q).size ((F).tri P Q f)) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    rw [payout_eq p q A T m]
    refine Ivl.size_mono _ ((lift_le p q A T m).mpr ⟨((F).has_tri ..).1, ?_⟩)
    rintro ⟨i, x, y⟩ hb
    obtain ⟨u, v, hx, hy, ht⟩ := hs _ hb
    dsimp only at hx hy
    rw [hx, hy]
    apply le_trans le_sup_left
    exact (plus_tile p q A T m i u v).trans_le ((F).tile_le_tri P Q i ht)
  · intro z hz
    apply Slots.size_tri_le
    intro κ _ i u v ht
    let b (k : κ) : Bid G ι := ⟨i k, (u k).profile, (v k).profile⟩
    let s := Finset.univ.image b
    have h : A.payout p q s ≤ z := by
      refine hz ⟨s, ?_, rfl⟩
      exact Finset.forall_mem_image.mpr (fun k _ => ⟨_, _, rfl, rfl, ht k⟩)
    rw [payout_eq p q A T m] at h
    obtain ⟨lo, hr⟩ := (lift_le p q A T m (s := s)).mp le_rfl
    refine le_trans (Ivl.size_mono _ (((F).menu_le P Q).mpr ⟨lo, ?_⟩)) h
    intro k
    have := hr (b k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    exact (plus_tile p q A T m (i k) (u k) (v k)).symm.trans_le (sup_le this lo)

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
