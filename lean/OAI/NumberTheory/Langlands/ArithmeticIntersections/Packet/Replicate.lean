module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FreeCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FramePack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Bases over the unit and exact replication

Fresh slots realize arbitrary pieces of the unit. Across a list of charts
in the same packet, of total effective width one, we can choose these pieces
jointly: allot a fresh epoch to each normalized component and use interpolation.
Even though components repeat (and charts may repeat) we pack a direct sum
with no overlaps or loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι : Type} {S : Space} {A : Slots G ι S}

theorem Pack.supports_axial (p : Pack) :
    Supports {p.wire} (p.axial (S := S)) :=
  Supports.frame_axial (fun _ => p.key_zone _) p.keys_zone

namespace Slots

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem Mobile.supports_axisSum (m : A.Mobile) (P : Chart G ι) :
    Supports {P.wire} (A.axisSum P) :=
  P.pack.supports_axial.frame_wrap (fun _ => m.supports_unitObj P)

namespace MDS

open Langlands

variable [Infinite ι] [T2Space G] (h : A.MDS) (m : A.Mobile)
include h m

/-- Each normalized piece is a retract of the unit. -/
theorem unit_freeRetract (P : Chart G ι) : (A.unitObj P).FreeRetract {P.wire} := by
  obtain ⟨X, a, -⟩ := MP.allot (G := G) infinite_univ (fun _ : Unit => P.base.support)
    (fun _ => max P.width 0) (fun _ => le_max_right ..)
  obtain ⟨d, f⟩ := h.unitSlot_compl P (g := X ()) (a ()).1 (MP.mass_sup_epochs (a ()).2.2.2.symm)
  exact Ivl.unit_freeRetract (A.unitObj_isQuot P) d f (m.supports_unitObj P)
    (m.supports_unitSlot P.pack.chart (X ()))

/-- The chart is covered by as many unit probes as the parent width. -/
theorem freeCover (P : Chart G ι) :
    (A.obj P).FreeCover P.pack.width {P.wire} :=
  (A.good_axisSum P).freeCover (m.supports_axisSum P) (fun _ => h.unit_freeRetract m P)

/-- List packing. -/
theorem packing {κ : Type} [Fintype κ] [Nonempty κ] (p : Pack) (B : κ → MP G ι)
    (w : (∑ i, max (Chart.width ⟨p, B i⟩) 0) = 1) :
    ∃ F : FrameSum S κ, F.Good Ivl.unit (fun i => A.obj ⟨p, B i⟩) ∧ Supports {p.wire} F := by
  let P : κ → Chart G ι := fun i => ⟨p, B i⟩
  let v := fun i => max (P i).width 0
  let t : κ × Fin p.width → ℝ := fun k => v k.1
  obtain ⟨X, a, d⟩ := MP.allot (G := G) infinite_univ
    (fun k => (B k.1).support) t (fun _ => le_max_right ..)
  have full : (Finset.univ.sup X).mass = p.size := by
    rw [← MP.sum_eq_sup_epochs d, MP.mass_sum]
    simp_rw [(a _).1]
    change (∑ k, t k) = p.size
    rw [Fintype.sum_prod_type]
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, show (∑ i, v i) = 1 from w, mul_one]; rfl
  refine FrameSum.pack (η := Fin p.width)
    (fun i => A.good_axisSum (P i)) (fun i _ => A.unitObj_isQuot (P i))
    (fun i => m.supports_obj (P i)) (fun i _ => m.supports_unitObj (P i))
    (fun i => m.supports_axisSum (P i))
    (X := fun i j => A.unitSlot p.chart (X (i, j))) ?_ ?_ ?_
  · intro i j
    obtain ⟨d', f⟩ := h.unitSlot_compl (P i) (g := X (i, j)) (a (i, j)).1
      (MP.mass_sup_epochs (a (i, j)).2.2.2.symm)
    exact ⟨d', f, m.supports_unitSlot p.chart (X (i, j))⟩
  · have eq := (h.unitSlot_chart_interp p).finset_sup (h.unitSlot_chart_zero p) Finset.univ X
    rw [(h.unitSlot_chart_full p).mpr full.ge, Finset.univ_product_univ.symm,
      Finset.sup_product_left] at eq
    exact eq.symm
  · simp only [h.rk_obj, Ivl.unit, Ivl.rk_ivl, Cut.rk_unit]
    exact w.le

theorem replication {P : Chart G ι} {n : ℕ} (e : (n : ℝ) * P.width = 1) :
    ∃ F : FrameSum S (Fin n),
      F.Good Ivl.unit (fun _ => A.obj P) ∧ Supports {P.wire} F := by
  have : NeZero n := ⟨by rintro rfl; simp at e⟩
  have hpos : 0 < P.width := pos_of_mul_pos_right (e.symm ▸ zero_lt_one) (Nat.cast_nonneg n)
  apply h.packing m P.pack (fun _ => P.base)
  change (∑ _ : Fin n, max P.width 0) = 1
  rwa [max_eq_left hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem freeRetract {P : Chart G ι} (hp : P.width ≤ 1) :
    (A.obj P).FreeRetract {P.wire} := by
  let v := max P.width 0
  have v₀ : 0 ≤ v := le_max_right ..
  have v₁ : v ≤ 1 := max_le hp zero_le_one
  have hp₀ : 1 ≤ P.pack.size := by
    unfold Pack.size
    exact_mod_cast (show 1 ≤ P.pack.width from P.pack.width_pos)
  obtain ⟨X, mx⟩ := MP.exists_mass (G := G) (ι := ι)
    (show 0 ≤ P.pack.size - (1 - v) by linarith)
  let B : Bool → MP G ι := fun t => if t then X else P.base
  have e : (∑ i, max (Chart.width ⟨P.pack, B i⟩) 0) = 1 := by
    rw [Fintype.sum_bool]
    change max (P.pack.size-X.mass) 0 + v = 1
    rw [mx, sub_sub_cancel, max_eq_left (by linarith), sub_add_cancel]
  obtain ⟨F, hF, sF⟩ := h.packing m P.pack B e
  exact hF.freeRetract sF false

end MDS

namespace Seams
variable [Infinite ι] [T2Space G] (h : A.Seams)
include h

theorem replication {P : Chart G ι} {n : ℕ} (e : (n : ℝ) * P.width = 1) :
    ∃ F : FrameSum S (Fin n),
      F.Good Ivl.unit (fun _ => A.obj P) ∧ Supports {P.wire} F :=
  h.mds.replication h.mobile e

theorem freeRetract {P : Chart G ι} (hp : P.width ≤ 1) :
    (A.obj P).FreeRetract {P.wire} :=
  h.mds.freeRetract h.mobile hp

theorem freeCover (P : Chart G ι) :
    (A.obj P).FreeCover P.pack.width {P.wire} :=
  h.mds.freeCover h.mobile P

end Seams
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
