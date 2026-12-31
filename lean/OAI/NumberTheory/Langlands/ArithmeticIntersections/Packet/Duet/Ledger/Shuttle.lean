module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Rescue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.ColumnSeats
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Shuttling the rescue into many earlier reserved strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace Duet
variable {T : Forum G ι S} {j : ι} {p q : Pack}

namespace Ledger

open Langlands

variable {L : Ledger T j p q} {a d b : ℝ} {Y : Cut S} {z : TimeGroup G}
variable {s : Strip G} {c : ℝ}

theorem apart (L : Ledger T j p q) :
    Apart p.wire (Cut.axis q.keys : Cut S) :=
  q.apart_axis (apart_wire_wire.mpr L.ne)

theorem single (L : Ledger T j p q) {i} (h : i < j) (f : Profile G) :
    L.pay (T.slots.atPack p (.single i f) ⊗ᵤ Cut.axis q.keys) 0 :=
  L.left (fun _ k =>
    (Finset.mem_singleton.mp (Finsupp.support_single_subset k)) ▸ h)

variable [NoMinOrder ι]

theorem Fare.repeat_strip (h : L.Fare a d Y b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (y : Apart p.wire Y) {i : ι}
    (m : ∃ k : ℕ, k * s.mass = p.size)
    (cheap : ∀ l < i, L.afford a d (T.seat p l s ⊗ᵤ Y) c) :
    b * s.mass ≤ c := by
  have many (n : ℕ) : ∃ f : MP G ι, f.mass = n * s.mass ∧
      L.afford a d (T.slots.atPack p f ⊗ᵤ Y) (n * c) := by
    induction n with
    | zero =>
      refine ⟨0, by rw [MP.mass_zero, Nat.cast_zero, zero_mul], ?_⟩
      rw [T.slotMDS.atPack_zero, Cut.bot_tensor, Nat.cast_zero, zero_mul]
      exact L.afford_bot
    | succ n ih =>
      obtain ⟨f, eq, k⟩ := ih
      obtain ⟨l, lt, fresh⟩ := (Iio_infinite i).exists_notMem_finset f.support
      have dis : Disjoint f.support (Finsupp.single l s.profile).support :=
        Disjoint.mono_right Finsupp.support_single_subset (by simp [fresh])
      rw [Nat.cast_succ, add_one_mul, add_one_mul]
      refine ⟨_, (MP.mass_sup_epochs dis).trans (by rw [eq, MP.mass_single]; rfl), ?_⟩
      rw [T.slotMDS.atPack_sup, (T.mobile.upright ..).sup_tensor (T.mobile.upright ..) y]
      exact k.sup (cheap l lt) ha hd
  obtain ⟨n, eq⟩ := m
  obtain ⟨f, ef, k⟩ := many n
  rw [(T.slotMDS.atPack_full p).mpr (ef.trans eq).ge] at k
  apply le_of_mul_le_mul_left _ (pos_of_mul_pos_left (eq.symm ▸ p.size_pos) s.mass_pos.le)
  rw [mul_left_comm, eq]
  exact h _ k

variable [T2Space G] [SecondCountableTopology G]

theorem Fare.shuttle (h : L.Fare a d Y b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (lt : d < p.size * scale z) (y : Apart p.wire Y) (le : Y ≤ Cut.axis q.keys) :
    ∀ᶠ s in Packet.thin z, (∃ k : ℕ, k * s.mass = p.size) →
      ∀ Z c, L.pay Z c → b * s.mass ≤
        c + d * Z.gap (T.seat p j s ⊗ᵤ Cut.axis q.keys) +
          a * (T.seat p j s ⊗ᵤ Y).gap Z := by
  -- Start the tilt with a fixed amount of earlier mass.
  obtain ⟨i, e⟩ := exists_lt j
  obtain ⟨u, lo, hi⟩ := exists_between ((div_lt_iff₀ (scale_pos z)).mpr lt)
  obtain ⟨f, hf, rfl⟩ := exists_jordan_mass (G := G)
    ((div_nonneg hd (scale_pos z).le).trans lo.le)
  have budget : d < (f.zoom z⁻¹).mass := by
    rw [Profile.mass_zoom, scale_inv, div_inv_eq_mul]
    exact (div_lt_iff₀ (scale_pos z)).mp lo
  obtain ⟨R, good, eq⟩ := StripPack.exists_lower_sum _ _ (T.bins_late p hf z)
    (sub_pos.mpr budget)
  rw [sub_sub_cancel] at eq
  change ∀ k, ∀ᶠ s in Packet.thin z, T.SeatLate p s f (R.strip k).cell (R.strip k).age at good
  filter_upwards [eventually_all.mpr good, (Strip.tendsto_mass_thin z).eventually_le_const
    (sub_pos.mpr hi)] with s gs small m Z c pay
  -- Complete it so it complements the probe.
  obtain ⟨g, _, eg⟩ := exists_jordan_mass (G := G)
    (show 0 ≤ p.size - s.mass - f.mass by linarith only [small])
  let A := T.slots.atPack p (.single i (f + g))
  have ua : Upright p A := T.mobile.upright ..
  have compl (l) (ne : l ≠ i) :
      Disjoint (T.seat p l s) A ∧ T.seat p l s ⊔ A = Cut.axis p.keys :=
    T.slotMDS.atPack_compl p
      (by rw [MP.mass_single, MP.mass_single, Strip.mass_profile, max_eq_left,
              Profile.mass_add, eg, add_sub_cancel]
          linarith only [small, f.mass_nonneg])
      (MP.mass_sup_epochs (Disjoint.mono Finsupp.support_single_subset
        Finsupp.support_single_subset (by simp [ne])))
  have u (l) : Upright p (T.seat p l s) := T.mobile.upright ..
  have recv : Receives T j (T.seat p j s ⊗ᵤ Cut.axis q.keys) (A ⊗ᵤ Cut.axis q.keys) d := by
    refine ⟨R, i, e, eq.le, ?_⟩
    intro k W
    have rect : W.Rect := T.rect e (c := _) (R.strip k).pos.le
    rw [(u j).spec L.apart rect, ua.spec L.apart rect]
    exact Cut.tensor_mono (((gs k).spec e (R.strip k).pos).trans
      (W.cut_mono (T.mono_atPack p (Finsupp.single_le_single.mpr le_self_add)))) le_rfl
  -- Rescue to arbitrarily many strips.
  refine h.repeat_strip ha hd y (i := i) m (fun l el =>
    L.rescue recv hd ha (L.single e _) pay (L.single (el.trans e) s.profile) ?_
      (Cut.tensor_mono le_rfl le) ?_)
  · change Disjoint (T.seat p l s ⊗ᵤ _) _
    rw [disjoint_iff, ← (u l).inf_tensor ua L.apart, (compl l el.ne).1.eq_bot, Cut.bot_tensor]
  · refine (Cut.tensor_mono (T.slots.atPack_le ..) le_rfl).trans ?_
    rw [← (compl j e.ne').2, (u j).sup_tensor ua y]
    exact sup_le_sup le_rfl (Cut.tensor_mono le_rfl le)

end Ledger
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
