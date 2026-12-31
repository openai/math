module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Readout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor

/-!
# Two corner inequalities: additive budget and increment bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

open Langlands

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q : Chart G ι} {X Y : Cut S}
  {d e : ℝ} {W K : Chart G ι → Cut S}

theorem MDS.add_split (h : A.MDS)
    {F V : MP G ι} (hv : Disjoint F V) (hd : F.mass + V.mass ≤ P.width) :
    A.slot P (F + V) = A.slot P F ⊔ A.slot P V ∧
    A.slot P F ⊓ A.slot P V = (A.obj P).lo := by
  refine ⟨h.slot_add P hv, ?_⟩
  rw [← h.slot_inf P ((MP.mass_sup_le_add ..).trans hd), hv.eq_bot]
  exact A.slot_zero P

namespace Scene

variable [Nonempty ι] [A.DetectionLaws] (h : A.Scene) (hk : A.Invariant e K)
include h hk

theorem superadd (f : Profile G) {F V : MP G ι} (hv : Disjoint F V)
    (hd : F.mass + V.mass ≤ d) :
    A.corner f d e (A.cell F) K + A.corner f d e (A.cell V) K ≤
      A.corner f d e (A.cell (F + V)) K := by
  obtain ⟨P,rfl⟩ := Chart.exists_width G ι d
  obtain ⟨_,v⟩ := h.variation_trace hk f.dual
  simp only [h.corner_trace_dual (h.inv_cell _ _) hk f (P := P) rfl, cell]
  obtain ⟨eq,l⟩ := h.mds.add_split hv hd
  exact v.add_le (h.mds.has_slot ..) (h.mds.has_slot ..) (h.mds.has_slot ..)
    l (eq ▸ le_sup_left) (eq ▸ le_sup_right)

theorem budget (f : Profile G) (d : ℝ)
    (s : Finset ι) (g : ι → Profile G) (hd : ∑ i ∈ s, (g i).mass ≤ d) :
    (∑ i ∈ s, A.corner f d e (A.cell (.single i (g i))) K) ≤ A.corner f d e A.whole K := by
  classical
  let F (i : ι) := Finsupp.single i (g i)
  apply le_trans (b := A.corner f d e (A.cell (∑ i ∈ s, F i)) K)
  · induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact h.nonneg_corner (h.inv_cell ..) hk f
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hd
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine (add_le_add le_rfl (ih (by linarith [(g i).mass_nonneg]))).trans
        (h.superadd hk f (Disjoint.symm <| MP.disjoint_single ?_ _) ?_)
      · rw [Finsupp.notMem_support_iff, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun j hj =>
          by simp [F, show j ≠ i by rintro rfl; exact hi hj]
      · simpa [F, MP.mass_sum]
  · rw [← A.corner_dual, ← A.corner_dual f]
    exact h.le_edge hk (h.inv_cell ..) _

theorem div_mono (f : Profile G) {D E : A.Divisor} (hle : D ≤ E) (d : ℝ) :
    A.corner f d e D K ≤ A.corner f d e E K := by
  obtain ⟨P,rfl⟩ := Chart.exists_width G ι d
  obtain ⟨_,v⟩ := h.variation_trace hk f.dual
  rw [h.corner_trace_dual (D.invariant _) hk f (P := P) rfl,
    h.corner_trace_dual (E.invariant _) hk f (P := P) rfl]
  exact v.mono (D.has _) (E.has _) (hle.2 P)

variable [A.DivisorAlgebra]

/-- Restricting over `D` and `D + E` and no restriction give a chain of
three ranks. Increments are ≤ the corresponding increments (zero,
over `E`, whole) at residual width. -/
theorem increments (f : Profile G) (D E : A.Divisor) (hd : D.deg < d) :
    A.corner f d e (D+E : A.Divisor) K - A.corner f d e D K ≤
      A.corner f (d-D.deg) e E K ∧
    A.corner f d e A.whole K - A.corner f d e (D+E : A.Divisor) K ≤
      A.corner f (d-D.deg) e A.whole K - A.corner f (d-D.deg) e E K := by
  obtain ⟨P,rfl⟩ := Chart.exists_width G ι d
  obtain ⟨_,v⟩ := h.variation_trace hk f.dual
  obtain ⟨R,a,hr⟩ := D.exists_rep hd
  change D.Rep P R a at hr
  have t := hr.good.horizontal
  rw [h.corner_trace_dual (D.invariant _) hk f (P := P) rfl,
    h.corner_trace_dual ((D+E).invariant _) hk f (P := P) rfl,
    h.corner_trace_dual (h.inv_whole _) hk f (P := P) rfl,
    h.corner_trace_dual (E.invariant _) hk f hr.width,
    h.corner_trace_dual (h.inv_whole _) hk f hr.width, hr.add_apply]
  constructor
  · have i := v.preimage t (E.has R) (A.obj R).has_lo (E.has R).1
    rwa [t.hom.rel.rev.image_lo, Cut.mulVal_rev, hr.ker, v.lo, sub_zero] at i
  · have i := v.preimage t (A.obj R).has_hi (E.has R) (E.has R).2
    rwa [t.hom.rel.rev.image_hi, Cut.ran_rev, t.hom.dom] at i

theorem whole_bound (f : Profile G) (D : A.Divisor) (hd : D.deg < d) :
    A.corner f d e A.whole K - A.corner f d e D K ≤
      A.corner f (d-D.deg) e A.whole K := by
  obtain ⟨r,s⟩ := h.increments hk f D D hd
  linarith

omit [Nonempty ι]
variable [Infinite ι]

theorem cell_increment (f : Profile G) (F V : MP G ι) (hd : F.mass < d) :
    A.corner f d e (A.cell (F+V)) K - A.corner f d e (A.cell F) K ≤
      A.corner f (d-F.mass) e (A.cell V) K := by
  have eq (F) : A.cell F = (A.slotDivisor F).val := funext fun _ => (A.slotDivisor_apply ..).symm
  rw [eq, eq, eq, h.mds.slotDivisor_add, ← A.deg_slotDivisor]
  exact (h.increments hk f _ _ (by simpa)).1

theorem cell_width (f : Profile G) {b : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    {F : MP G ι} (hf : F.mass ≤ b) :
    A.corner f d e (A.cell F) K ≤ A.corner f b e (A.cell F) K := by
  obtain ⟨g,mg⟩ := exists_profile_mass G (sub_nonneg.mpr hbd)
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset F.support
  let V := Finsupp.single i g
  have mv : V.mass = d - b := (MP.mass_single ..).trans mg
  have r := h.superadd hk f (V := F) (F := V) (MP.disjoint_single hi g).symm
    (d := d) (by linarith)
  have s := h.cell_increment hk f V F (d := d) (by linarith)
  rw [mv, sub_sub_cancel] at s
  linarith

end Scene
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
