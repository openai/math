module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Prep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPSupport
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Calibration cell and overfull profile criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

open Langlands

variable {T : PreForum G ι S} {p : Pack} {c : Cell G} {F : MP G ι}

local notation "seatOf" => T.slots.atPack p

/-- Partial laws at a fixed calibration cell. -/
structure Calibrated (T : PreForum G ι S) (p : Pack) (c : Cell G) : Prop where
  zero : T.slots.atPack p 0 = ⊥
  sup (f g : MP G ι) : T.slots.atPack p (f ⊔ g) = T.slots.atPack p f ⊔ T.slots.atPack p g
  short (f g : MP G ι) : (T.slots.atPack p f).gap (T.slots.atPack p g) ≤ (f - g).mass
  pulse (f : MP G ι) (shape : ∀ i, ∃ a, f i = c.strip a) (mass : f.mass ≤ p.size) :
    (T.slots.atPack p f).rk = f.mass

theorem rk_atPack (T : PreForum G ι S) (p : Pack) (f) :
    (T.slots.atPack p f).rk = p.size * S.len (T.slot p f) := by
  rw [Slots.atPack, Cut.rk_copies, p.card_keys]
  rfl

theorem calibrate (u : UnitPrep S p.size (T.slot p)) : ∃ c, T.Calibrated p c := by
  obtain ⟨c, pulse⟩ := u.pulse
  have join (f g) : seatOf (f ⊔ g) = seatOf f ⊔ seatOf g := by
    rw [Slots.atPack, core_slots, u.sup, Cut.copies_sup]
    rfl
  refine ⟨c, ?_, join, ?_, fun f shape mass => (rk_atPack ..).trans (pulse f shape mass)⟩
  · rw [Slots.atPack, core_slots, u.zero, Cut.copies_bot]
  · intro f g
    rw [Cut.gap_eq, ← join, rk_atPack, rk_atPack, u.sup,
      ← mul_sub, ← S.len.gap_eq]
    exact u.short f g

namespace Calibrated

variable (h : T.Calibrated p c)
include h

theorem mono : Monotone seatOf := fun _ _ e => sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr e])

theorem finset {κ : Type} (s : Finset κ) (f) :
    seatOf (s.sup f) = s.sup (fun k => seatOf (f k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h.zero
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, h.sup, ih]

theorem expand (f : MP G ι) :
    seatOf f = f.support.sup (fun i => seatOf (.single i (f i))) := by
  rw [← h.finset, MP.support_sup_single]

theorem rk_diff (f g) : (seatOf f).rk - (seatOf g).rk ≤ (f - g).mass := by
  refine le_trans ?_ (h.short f g)
  rw [Cut.gap_eq]
  exact sub_le_sub_right (Cut.rk_mono le_sup_left) _

theorem rk_le (f) : (seatOf f).rk ≤ min p.size f.mass := by
  refine le_min ((Cut.rk_mono (T.slots.atPack_le ..)).trans ?_) ?_
  · rw [Cut.rk_axis, p.card_keys]; exact le_rfl
  · simpa [h.zero] using h.rk_diff f 0

theorem sub_exact {f g} (e : f ≤ g) (r : (seatOf g).rk = g.mass) :
    (seatOf f).rk = f.mass := by
  refine le_antisymm ((h.rk_le _).trans (min_le_right ..)) ?_
  have k := h.rk_diff g f
  rwa [MP.mass_sub_of_le e, r, sub_le_sub_iff_left] at k

theorem eq_of_dist {f g} (e : dist f g = 0) : seatOf f = seatOf g := by
  have v {f g} (e : dist f g = 0) : seatOf f ≤ seatOf g := by
    rw [← Cut.gap_eq_zero]
    exact le_antisymm ((h.short f g).trans ((MP.mass_sub_le_dist ..).trans e.le)) (Cut.gap_nonneg ..)
  exact le_antisymm (v e) (v ((dist_comm ..).trans e))

variable [Nonempty ι] [SecondCountableTopology G]

/-- For full interpolation it suffices to test on Jordan claims whose
mass strictly exceeds width. -/
theorem finish
    (full : ∀ f : MP G ι, f.Jordan → p.size < f.mass → p.size ≤ (seatOf f).rk)
    (F) : p.size * S.len (T.slot p F) = min p.size F.mass := by
  have over (f : MP G ι) (large : p.size < f.mass) : p.size ≤ (seatOf f).rk := by
    obtain ⟨g, gj, -, gm, -, gt⟩ := MP.exists_smoothing G ι
    have tend := (gt f).dist (tendsto_const_nhds (x := f))
    rw [dist_self] at tend
    rw [← sub_nonpos]
    refine ge_of_tendsto' tend fun n => ?_
    exact (sub_le_sub_right (full _ (gj n f) (by rwa [gm])) _).trans
      ((h.rk_diff _ f).trans (MP.mass_sub_le_dist ..))
  rw [← rk_atPack]
  refine le_antisymm (h.rk_le _) ?_
  rcases lt_or_ge p.size F.mass with large | small
  · exact (min_le_left ..).trans (over F large)
  rw [min_eq_right small]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, mg⟩ := exists_profile_mass (G := G)
    (add_nonneg (sub_nonneg.mpr small) hε.le)
  let V := F + Finsupp.single (Classical.ofNonempty : ι) g
  have mv : V.mass = p.size + ε := by
    rw [MP.mass_add, MP.mass_single, mg]
    ring
  have k := h.rk_diff V F
  rw [MP.mass_sub_of_le (show F ≤ V from le_add_of_nonneg_right bot_le), mv] at k
  linear_combination k + over V (by rw [mv]; exact lt_add_of_pos_right _ hε)

end Calibrated
end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
