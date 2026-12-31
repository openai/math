module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Thread
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Splits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Auction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Invoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Reading two-wire slots and draw on raw system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open _root_.Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

open scoped Pointwise Classical

variable (p q : Slice G ι)
local notation "P" => p.chart ∅
local notation "Q" => q.chart univ
local notation "word" => p.w.pair q.w

variable (T : K.Stabilization)
local notation "keys" => Pack.keys (Chart.pack P) + Pack.keys (Chart.pack Q)

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]

def both : (word).Placement where
  wire := Sum.elim (fun _ => (P).wire) (fun _ => (Q).wire)
  injective := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (wire_ne p q h).elim
    · exact (wire_ne p q h.symm).elim
    · rfl
  tag := by rintro (_|_) <;> rfl

def carry (x : (K.sys word).pred Mat.one) : Cut T.space :=
  Cut.copies (keys) (T.put (both p q) x)

variable (x y : (K.sys (p.w.pair q.w)).pred Mat.one)

theorem carry_join : carry p q T (x ⊔ y) = carry p q T x ⊔ carry p q T y :=
  Duet.blow_join

theorem carry_meet : carry p q T (x ⊓ y) = carry p q T x ⊓ carry p q T y :=
  Duet.blow_meet

theorem carry_rk :
    (carry p q T x).rk = (keys).card * (K.sys word).len x :=
  Duet.blow_rk

theorem lower : dist x y ≤ dist (carry p q T x) (carry p q T y) := by
  rw [Cut.dist_eq, ← carry_join, ← carry_meet, carry_rk, carry_rk, ← mul_sub, ← pdist]
  apply le_mul_of_one_le_left dist_nonneg
  rw [Pack.card_add_keys (wire_ne p q)]
  exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (P).pack.width_pos (Q).pack.width_pos)

end

variable (A : Station G ι K) (h : A.MDS)
local notation "F" => PreForum.slots (Forum.toPreForum (A.forum T h))

def sublevel (p : Slice G ι) (c : Copy) (x : MP G ι) : Chart G ι :=
  {(p.chart c) with base := x}

def absFoot (x y : MP G ι) :=
  K.cyl (p.w.inl q.w) (A.slot p.level x) ⊔ K.cyl (p.w.inr q.w) (A.slot q.level y)

theorem foot (x y : MP G ι) :
    carry p q T (absFoot p q A x y) =
      ((F).box (sublevel p ∅ x) (sublevel q univ y)).lo := by
  rw [Slots.box, Ivl.tensor_lo, Slots.obj_hi, Slots.obj_hi, Slots.obj_lo, Slots.obj_lo,
    Slots.atPack, Slots.atPack, Cut.axis_copies, Cut.axis_copies, Cut.tensor_copies,
    Cut.tensor_copies, inf_top_eq, top_inf_eq, PreForum.core_slots,
    A.slot_forum_high _ _ _ p.high, A.slot_forum_high _ _ _ q.high]
  rw [absFoot, carry_join, carry, carry, T.put_cyl, T.put_cyl]
  rfl

theorem ceiling (x y : MP G ι) :
    carry p q T ⊤ = ((F).box (sublevel p ∅ x) (sublevel q univ y)).hi := by
  rw [Slots.box, Ivl.tensor_hi, Slots.obj_hi, Slots.obj_hi,
    Cut.axis_copies, Cut.axis_copies, Cut.tensor_copies, inf_top_eq,
    carry, RawPP.Hom.app_top]
  rfl

local notation "p₀" => sublevel p ∅ 0
local notation "q₀" => sublevel q univ 0

def chip (v : Vote G ι) :=
  K.cyl (p.w.inl q.w) (A.slot p.level (0 + Finsupp.single v.i v.s.profile)) ⊓
  K.cyl (p.w.inr q.w) (A.slot q.level (0 + Finsupp.single v.i v.t.profile))

private theorem tile (v : Vote G ι) :
    (F).piece p₀ q₀ v = carry p q T (chip p q A v) ⊔ ((F).box p₀ q₀).lo := by
  rw [Slots.piece, Slots.tile, Slots.rect, Ivl.rect, Slots.slot_eq, Slots.slot_eq,
    Slots.atPack, Slots.atPack, Cut.tensor_copies, PreForum.core_slots,
    A.slot_forum_high _ _ _ p.high, A.slot_forum_high _ _ _ q.high,
    carry, chip, RawPP.Hom.app_inf, T.put_cyl, T.put_cyl]
  rfl

theorem chip_flat {j} (v : Vote G ι) (e : v.i < j) : A.gauge j word (chip p q A v) = 0 := by
  rw [chip, zero_add, zero_add]
  let x := A.slot p.level (Finsupp.single v.i v.s.profile)
  let y := A.slot q.level (Finsupp.single v.i v.t.profile)
  have b := (A.gauge j word).submod
    (K.cyl (p.w.inl q.w) x) (K.cyl (p.w.inr q.w) y)
  rw [flat_cyl (A.fresh _ _ e), flat_cyl (A.fresh _ _ e), add_zero] at b
  exact nonpos_iff_eq_zero.mp (le_add_self.trans b)

variable [NoMinOrder ι]

theorem carry_draw {j} (s : Finset (Vote G ι)) (e : ∀ v ∈ s, Vote.i v < j) :
    ∃ x, A.gauge j word x = 0 ∧ carry p q T x = (F).draw p₀ q₀ s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨absFoot p q A 0 0, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_lt j
      have z (n) := A.fresh n 0 hi
      simp only [Finsupp.single_zero] at z
      exact flat_add (flat_cyl (z _) _) (flat_cyl (z _) _)
    · rw [foot p q T A h]
      refine le_antisymm ((F).has_draw ..).1 ((F).draw_le p₀ q₀ le_rfl ?_)
      intro v hv; simp at hv
  | @insert v s _ ih =>
    rw [Finset.forall_mem_insert] at e
    obtain ⟨x, hx, cx⟩ := ih e.2
    refine ⟨chip p q A v ⊔ x, flat_add (chip_flat p q A _ e.1) hx, ?_⟩
    rw [carry_join, cx, Finset.coe_insert]
    apply le_antisymm
    · refine sup_le (le_trans ?_ ((F).piece_le_draw p₀ q₀ (mem_insert v _)))
        ((F).draw_mono _ _ (subset_insert ..))
      rw [tile p q T A h]; exact le_sup_left
    · have l := ((F).has_draw p₀ q₀ s).1
      apply (F).draw_le p₀ q₀ (l.trans le_sup_right)
      rintro u (rfl|hu)
      · rw [tile p q T A h]; exact sup_le_sup le_rfl l
      · exact ((F).piece_le_draw p₀ q₀ hu).trans le_sup_right

theorem carry_approx {j} (s : Set (Vote G ι)) (e : ∀ v ∈ s, Vote.i v < j)
    {r : ℝ} (pos : 0 < r) :
    ∃ x, A.gauge j word x = 0 ∧ dist (carry p q T x) ((F).draw p₀ q₀ s) ≤ r := by
  obtain ⟨u, hu⟩ := ((F).tendsto_draw p₀ q₀ s |>.eventually
    (Metric.ball_mem_nhds _ pos)).exists
  obtain ⟨x, hx, cx⟩ := carry_draw p q T A h (u.map (Function.Embedding.subtype _))
    (j := j) (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv
      exact e w w.property)
  exact ⟨x, hx, by rw [cx]; exact (Metric.mem_ball.mp hu).le⟩

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
