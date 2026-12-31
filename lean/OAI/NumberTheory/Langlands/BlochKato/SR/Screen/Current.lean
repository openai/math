module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Vial
public import OAI.NumberTheory.Langlands.BlochKato.SR.Lease
import OAI.NumberTheory.Langlands.BlochKato.SR.Printed
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.JointGrade
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Warmth and products on permanent degrees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen

variable {Y Z : Lab finiteKit}

abbrev cold (T : Screen B S) (i) (Y : Lab finiteKit) := (T.E i).free Y
def due (T : Screen B S) (i o) := (T.E i).remote.bill o (T.rig i)

/-- Silent extension. -/
abbrev extend (T : Screen B S) (i) (Z) (q : (T.E i).remote.Refs Y) :=
  (T.E i).remote.tens (A' := Z) q 0

variable (q : (T.E i).remote.Refs Y) (o : Bool)

theorem plain_dom :
    ((T.plain i q).side o).dom = ((T.cold i Y).side o).dom := held_dom ..

namespace Running

variable (h : T.Running)
include h

theorem plain_val (x) :
    (T.plain i q).side o x =
      (T.cold i Y).side o x + (T.E i).remote.value o q x := by
  rw [plain,held_side, ((h.sound false i).remote_only o).aug_apply]
  rfl

theorem plain_tens {x y}
    (hx : x ∈ ((T.plain i q).side o).dom)
    (hy : y ∈ ((T.cold i Z).side o).dom) :
    x ⊗ₑ y ∈ ((T.plain i (T.extend i Z q)).side o).dom ∧
      (T.plain i (T.extend i Z q)).side o (x ⊗ₑ y) =
        (T.plain i q).side o x + (T.cold i Z).side o y := by
  refine ⟨?_, h.held_join (o := false) (i := i) q o hx hy⟩
  rw [plain_dom] at *
  exact (((h.sound false i).remote_only o).adds.dom ..).mpr ⟨hx,hy⟩

theorem plain_anchor (t) :
    (T.plain i q).side o (anchor _ _ t) = t * (T.E i).remote.bill o q := by
  have w := (h.sound false i).remote_only o
  rw [h.plain_val, show (T.cold i Y).side o _ = 0 from (w.law.anchor Y t).2, zero_add]
  let r := (T.E i).remote.test o
  change ∑ p : r.ι, r.w p * r.J p _ (q o p) = t * (∑ᶠ p : r.ι, r.w p * lon (q o p))
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [show r.J p _ _ = _ from (w.testLaw.law p).at_anchor_left _ _]; ring

private theorem warm_le {x} (hx : x ∈ ((T.plain i q).side o).dom) (t) :
    warm x t ∈ ((T.plain i q).side o).dom ∧
      (T.plain i q).side o x + t * (T.E i).remote.bill o q ≤ (T.plain i q).side o (warm x t) := by
  have : IsCone (T.E i).X := (h.sound false i).cone
  rw [← coneAdd_anchor, ← h.plain_anchor, plain, held_side]
  rw [plain_dom] at hx
  have w := (h.sound false i).remote_only o
  exact w.aug_coneAdd _ hx (w.law.anchor Y t).1

theorem plain_warm {x} (hx : x ∈ ((T.plain i q).side o).dom) (t) :
    warm x t ∈ ((T.plain i q).side o).dom ∧
      (T.plain i q).side o (warm x t) =
        (T.plain i q).side o x + t * (T.E i).remote.bill o q := by
  obtain ⟨a,b⟩ := h.warm_le q o hx t
  have z := (h.warm_le q o a (-t)).2
  rw [warm_warm,add_neg_cancel,warm_zero] at z
  exact ⟨a, le_antisymm (by linear_combination z) b⟩

theorem cold_warm {x} (hx : x ∈ ((T.cold i Y).side o).dom) (t) :
    warm x t ∈ ((T.cold i Y).side o).dom ∧
      (T.cold i Y).side o (warm x t) = (T.cold i Y).side o x := by
  have eq : (T.plain i (Y := Y) 0).side o = (T.cold i Y).side o := by
    rw [plain,held_side]
    exact ((h.sound false i).remote_only o).aug_nil _
  rw [← eq] at hx ⊢
  obtain ⟨a,b⟩ := h.plain_warm 0 o hx t
  exact ⟨a, by simpa [Remote.bill] using b⟩


theorem chart_ok (a : T.R) (Q) :
    ∀ᶠ i in T.U.f, T.chart i a Q ∈ (T.cold i _).dom := by
  filter_upwards [h.side_slope false a Q] with i s
  exact ⟨(s false).mem, (s true).mem⟩

theorem primed : ∀ᶠ i in T.U.f, T.Primed i :=
  eventually_all.mpr fun b => h.chart_ok (T.metKit b) (ballQ 0)

theorem rule_cold (p : T.Primed i) (r) :
    T.rule i o r ∈ ((T.cold i _).side o).dom ∧
      (T.cold i _).side o (T.rule i o r) = (T.cold i _).side o (T.tempCell i o 0) :=
  h.cold_warm o (by cases o; exact (p false).1; exact (p true).2) _

end Running


theorem house_bill (i : T.I) (a : T.R) :
    (T.E i).remote.bill o (T.house i false a) = T.due i o := by
  refine finsum_congr fun p => ?_
  change _ * lon (T.rig i o p ⊗ₑ (0 : State _ (markers B _ a).lab)) = _
  rw [lon_tens,lon_zero,add_zero]

theorem Leased.due_nonneg (h : T.Leased) (i) : 0 ≤ T.due i o := by
  obtain ⟨_,_,l⟩ := h
  exact finsum_nonneg fun p => mul_nonneg (logPrime_pos _).le
    ((l.grant false i).caps o p).low.lon_nonneg

theorem Leased.due (h : T.Leased) (i) : T.due i false + T.due i true ≤ T.ζ := by
  obtain ⟨_,L,l⟩ := h
  refine le_trans (b := L * T.inkRate i (T.Y i) + L * T.inkRate i (T.Y i))
    (add_le_add ((l.grant false i).bill false) ((l.grant false i).bill true)) ?_
  rw [l.toRunning.rate_house]
  linear_combination l.fee

end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
