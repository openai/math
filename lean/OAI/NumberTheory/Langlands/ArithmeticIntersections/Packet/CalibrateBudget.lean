module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.Calibrate
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeatBins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.SeatSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.FlatSpan
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.CutObs
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Calibration via two budget charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

namespace Space.Gauge.Budget

variable {S : Space} {h : S.Gauge} {r : ℝ} {X Y U : Cut S}

private theorem inf_gap (X Y U : Cut S) :
    (U ⊓ Y).gap (X ⊓ Y) ≤ U.gap X :=
  (Cut.gap_inf ..).trans (by simp)

private theorem meet (b : h.Budget r (fun W => W.cut X ≤ W.cut Y)) (hr : 0 ≤ r)
    (u : h.Paid U) (y : h.Flat Y) :
    r * (X.gap Y - dist X U) + h.cash (U ⊓ Y) ≤ h.cash U := by
  have save := b.save_loss (V := X) (M := X) hr u y (fun _ p => ⟨le_rfl, p⟩)
  have e : (U ⊓ Y).rk - (X ⊓ Y).rk ≤ U.gap X := by
    refine le_trans ?_ (inf_gap X Y U)
    rw [Cut.gap_eq]
    exact sub_le_sub_right (Cut.rk_mono le_sup_left) _
  rw [Cut.gap_def, Cut.dist_eq_gap]
  linear_combination save + r * e + h.cash_nonneg (U ⊔ Y)

/-- X specializes into Y and into D at rates r and q, respectively.
When D is disjoint from X, a proxy U must pay q per unit, upgraded
to r per unit of the gap outside Y. -/
theorem double {D : Cut S} {q : ℝ}
    (a : h.Budget r (fun W => W.cut X ≤ W.cut Y)) (hr : 0 ≤ r)
    (b : h.Budget q (fun W => W.cut X ≤ W.cut D)) (hq : 0 ≤ q)
    (u : h.Paid U) (y : h.Flat Y) (d : h.Flat D) (e : Disjoint X D) :
    (r-q) * X.gap Y + q * X.rk ≤ h.cash U + (r+q) * dist X U := by
  have b' : h.Budget q (fun W => W.cut (X ⊓ Y) ≤ W.cut D) :=
    b.mono fun W w => (W.cut_mono inf_le_left).trans w
  have s := a.meet hr u y
  have t := b'.meet hq (u.inf (h.paid_flat y)) d
  have v : dist (X ⊓ Y) (U ⊓ Y) ≤ dist X U := by
    rw [Cut.dist_eq_gap, Cut.dist_eq_gap]
    exact add_le_add (inf_gap ..) (inf_gap ..)
  rw [Cut.gap_def, (e.mono_left (inf_le_left (b := Y))).eq_bot, Cut.rk_bot] at t
  rw [Cut.gap_def] at s ⊢
  linear_combination s + t + q * v + h.cash_nonneg (U ⊓ Y ⊓ D)

end Space.Gauge.Budget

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

theorem flat {j} (fresh : F.Fresh j) : (T.gauge j).Flat (seatOf F) := by
  rw [h.expand F]
  exact (T.gauge j).flat_finset_sup fun i hi => T.flat_atPack_single _ (fresh i hi) _

theorem budget [T2Space G] [SecondCountableTopology G] (fj : F.Jordan)
    {z : TimeGroup G} {r : ℝ} (hr : r < z.scale * F.mass) :
    ∀ᶠ s in thin z, ∀ j, F.Fresh j →
      (T.gauge j).Budget r (fun W => W.cut (T.seat p j s) ≤ W.cut (seatOf F)) := by
  have e : r < ∑ i : F.support, ((F i).zoom z⁻¹).mass := by
    apply hr.trans_eq
    simp only [Profile.mass_zoom, scale_inv, div_inv_eq_mul]
    rw [MP.mass_eq_sum le_rfl, ← Finset.sum_attach, mul_comm, Finset.sum_mul]
    rfl
  let l := (thin z).curry (⊤ : Filter {j // F.Fresh j})
  suffices k : ∀ᶠ a in l,
      (T.gauge a.2).Budget r (fun W => W.cut (T.seat p a.2 a.1) ≤ W.cut (seatOf F)) from
    (eventually_curry_iff.mp k).mono fun s hs j hj => eventually_top.mp hs ⟨j, hj⟩
  refine T.eventually_budget_family e (i := fun _ => Subtype.val)
    (.of_forall fun a => ⟨fun i => a.2.prop i i.prop, Subtype.val_injective⟩) ?_
  intro i
  refine (T.bins_late p (fj i) z).mono fun C d hd matchSeat =>
    eventually_curry_iff.mpr (matchSeat.mono fun s hs => .of_forall fun j => ?_)
  refine (hs.spec (j.prop i i.prop) hd).trans ((T.horizon j i C d).cut_mono (h.mono ?_))
  intro k
  by_cases e : (i : ι) = k
  · subst k; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact bot_le

end Calibrated
end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
