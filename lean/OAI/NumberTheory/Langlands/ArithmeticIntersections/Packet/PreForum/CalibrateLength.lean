module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CalibrateBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.CalibrateFill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RentLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.SlotPeriod

/-!
# Interpolation by charging the calibration cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable {T : PreForum G ι S} {p : Pack} {c : Cell G} {F : MP G ι}

local notation "seatOf" => T.slots.atPack p

namespace Calibrated

open Langlands

variable (h : T.Calibrated p c)
include h

private theorem disjoint_exact {A B : MP G ι}
    (e : A + B = A ⊔ B)
    (r : (seatOf (A ⊔ B)).rk = (A ⊔ B).mass) :
    Disjoint (seatOf A) (seatOf B) := by
  rw [disjoint_iff]
  refine (Cut.eq_of_le_of_rk_ge bot_le ?_).symm
  have t := Cut.rk_sup_add_rk_inf (seatOf A) (seatOf B)
  rw [← h.sup, r, h.sub_exact le_sup_left r, h.sub_exact le_sup_right r, ← e, MP.mass_add] at t
  rw [Cut.rk_bot]
  linear_combination t

private theorem separate {i j : ι} (ij : i < j) {s : Strip G}
    (sub : s.cell.set ⊆ c.set) {a : ℝ}
    (room : (c.strip a).mass + c.area * s.age ≤ p.size) :
    (T.seat p j s).rk = s.mass ∧ Disjoint (T.seat p j s) (seatOf (.single i (c.strip a))) := by
  let A : MP G ι := .single i (c.strip a)
  let B : MP G ι := .single j (c.strip s.age)
  have e : A + B = A ⊔ B := MP.add_single_sup (Finsupp.single_eq_of_ne ij.ne')
  have r : (seatOf (A ⊔ B)).rk = (A ⊔ B).mass := by
    rw [← e]
    apply h.pulse
    · intro k
      simp only [A, B, Finsupp.add_apply, Finsupp.single_apply]
      split
      · rename_i eq
        subst k
        exact ⟨a, by rw [ite_eq_right ij.ne', add_zero]⟩
      · rw [zero_add]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨0, (strip_zero c).symm⟩
    · rw [MP.mass_add, MP.mass_single, MP.mass_single, c.mass_strip s.age,
        max_eq_left s.pos.le]
      exact room
  have le : Finsupp.single j s.profile ≤ B := by
    intro k
    simp only [B, Finsupp.single_apply]
    split
    · intro x
      rw [s.profile_apply, c.strip_apply, max_eq_left s.pos.le]
      by_cases hx : x ∈ s.cell.set
      · rw [indicator_of_mem hx, indicator_of_mem (sub hx)]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ => s.pos.le) x
    · exact le_rfl
  refine ⟨?_, (h.disjoint_exact e r).symm.mono_left (h.mono le)⟩
  rw [seat, h.sub_exact (le.trans le_sup_right) r, MP.mass_single, Strip.mass_profile]

omit h in
private theorem cash {z : TimeGroup G} (b : T.Book False p)
    {k : ℝ} (kn : 0 ≤ k) {d : ℝ} (hd : p.size * z.scale < d) :
    ∀ᶠ s in thin z, ∀ j,
      (T.gauge j).cash (b.item j s) + k * dist (T.seat p j s) (b.item j s) ≤ d * s.mass := by
  have err := b.tendsto_err z
  have t := (((Strip.tendsto_moment_div_mass z).const_mul p.size).add err).add (err.const_mul k)
  rw [mul_zero, add_zero, add_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds hd)] with s hs j
  change p.size * (_ / s.mass) + _ + _ ≤ _ at hs
  rw [← mul_div_assoc, div_add' _ _ _ s.mass_pos.ne', div_add' _ _ _ s.mass_pos.ne',
    div_le_iff₀ s.mass_pos, mul_assoc k] at hs
  exact (add_le_add (b.quote j s).cash_le
    (mul_le_mul_of_nonneg_left (b.quote j s).dist_le kn)).trans hs

variable [T2Space G] [SecondCountableTopology G]

private theorem probe (w : T.Weak) (fj : F.Jordan) (over : p.size < F.mass)
    (z : TimeGroup G) (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in thin z, s.cell.set ⊆ c.set → ∀ j, i < j → F.Fresh j →
      (T.seat p j s).gap (seatOf F) ≤ ε * s.mass := by
  let d := z.scale * p.size
  have dp : 0 < d := mul_pos (scale_pos _) p.size_pos
  obtain ⟨r, dr, hr⟩ := exists_between ((mul_lt_mul_of_pos_left over (scale_pos z)) :
    d < z.scale * F.mass)
  have lt : d - (r-d)*ε < d := sub_lt_self _ (mul_pos (sub_pos.mpr dr) he)
  obtain ⟨q, hq, qd⟩ := exists_between (max_lt dp lt)
  obtain ⟨qp, close⟩ := max_lt_iff.mp hq
  have hd : p.size * z.scale < (r-q)*ε + q := by
    rw [mul_comm]
    exact (sub_lt_iff_lt_add'.mp close).trans_le
      (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left qd.le r) he.le) le_rfl)
  obtain ⟨x, qx, xd⟩ := exists_between ((div_lt_iff₀' (scale_pos z)).mpr qd)
  let D : MP G ι := .single i (c.strip (x / c.area))
  have dj : D.Jordan := (MP.jordan_single ..).mpr (c.jordan_strip _)
  have mx : (c.strip (x / c.area)).mass = x := by
    have xp := (div_pos qp (scale_pos z)).trans qx
    rw [Cell.mass_strip, max_eq_left (div_pos xp c.area_pos).le, mul_div_cancel₀ _ c.area_pos.ne']
  have qD : q < z.scale * D.mass := by
    rwa [MP.mass_single, mx, ← div_lt_iff₀' (scale_pos z)]
  have t := (((tendsto_age_thin z).mono_right nhdsWithin_le_nhds).const_mul c.area).const_add x
  rw [mul_zero, add_zero] at t
  obtain ⟨b⟩ := w.rent.book p
  have rn := (dp.trans dr).le
  filter_upwards [cash b (add_nonneg rn qp.le) hd, h.budget fj hr, h.budget dj qD,
    t.eventually (ge_mem_nhds xd)] with s fee a a' room sub j ij fresh
  obtain ⟨rk, disj⟩ := h.separate ij sub (a := x / c.area) (by rw [mx]; exact room)
  have df : D.Fresh j := Finsupp.fresh_single ij _
  have k := ((a j fresh).double rn (a' j df) qp.le (b.quote j s).paid
    (h.flat fresh) (h.flat df) disj).trans (fee j)
  rw [rk, add_mul, mul_assoc (r-q) ε, add_le_add_iff_right] at k
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr (qd.trans dr))).mp k

theorem length [Nonempty ι] [NoMaxOrder ι] (w : T.Weak) (f) :
    p.size * S.len (T.slot p f) = min p.size f.mass := by
  refine h.finish (fun F fj over => ?_) f
  obtain ⟨i, hi⟩ := F.support.bddAbove
  refine h.fill (Ioi_infinite i) (fun _ he z =>
    (h.probe w fj over z i he).mono fun s k sub j ij => k sub j ij ?_)
  exact fun a ha => (hi ha).trans_lt ij

end Calibrated
end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
