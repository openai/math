module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Treaty
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.PacketSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.CopiesCost

/-!
# Lipschitz approximation to stabilized height on predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open scoped Ac ENNReal Topology
open Set _root_.Filter Station Duet

variable {K : WordKit} {M : Mill} {X Y H : Word}
variable {a : Mat}
variable (T : K.Stabilization)

theorem exists_clean (a : Mat) : ∃ e : Frame a, Supports ∅ e := by
  obtain ⟨g, hg⟩ := exists_injective_nat (Idx a)
  let f (i : Idx a) : Key := (0, fun n => if g i = n then 1 else 0)
  refine ⟨⟨⟨f, ?_⟩⟩, Frame.supports ?_⟩
  · intro i j h
    apply hg
    by_contra h'
    have := congrArg (fun k => k.2 (g j)) h
    simp [f, h'] at this
  · rintro _ ⟨i, rfl⟩
    change ↑(0 : Address).support ⊆ (∅ : Set Wire)
    simp

def clean (a : Mat) := (exists_clean a).choose
variable {S : Space} (g : S.Gauge)

def press (c : ℝ) (x : S.pred a) : ℝ := g.soft c c (Cut.place (clean a) x)

private theorem packed (e : Frame a) (y : S.pred Mat.one) :
    Cut.place e (rep a y) = Cut.copies e.finite_range.toFinset y := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hin := e.pack_in x
    refine Cut.mem_copies.mpr ⟨by simpa using hin, fun k => ?_⟩
    by_cases h : k ∈ e.range
    · obtain ⟨i, rfl⟩ := h
      rw [e.pack_coord]
      exact (S.model.mem_block (Mat.byCoord a) _ x).mp hx i
    · rw [hin k h]
      exact S.model.zero_mem _
  · intro v hv
    obtain ⟨hin, hm⟩ := Cut.mem_copies.mp hv
    rw [Set.Finite.coe_toFinset] at hin
    obtain ⟨x, _, rfl⟩ := Cut.mem_place_top.mpr hin
    refine Cut.pack_mem_place.mpr ((S.model.mem_block (Mat.byCoord a) _ x).mpr fun i => ?_)
    simpa only [e.pack_coord] using! hm (e i)

open scoped Pointwise in
theorem packed_rep (e : Frame a) (y : S.pred Mat.one) :
    Cut.place e (rep a y) =
      Cut.place e ⊤ ⊗ᵤ Cut.place (Frame.single 0) y := by
  classical
  rw [packed, Cut.place_top_axis, Cut.axis_copies,
    show Cut.place (Frame.single 0) y = Cut.copies {0} y by simp [Cut.copies],
    Cut.tensor_copies, show ({0} : Finset Key) = 0 from rfl, add_zero, top_inf_eq]

def Absent {a} (x : T.space.pred a) (e : Y.Placement) : Prop :=
  ∃ s, Local s ∧ Supports s x ∧ Disjoint s e.range

theorem passive {g : K.Height} (e : Y.Placement) (C : Cap g Y)
    {c : ℝ} (hc : 0 ≤ c) {x : T.space.pred a} (hx : Absent T x e) :
    press (T.gauge g) c (x ⊔ rep a (T.put e C.cell)) =
      (1 - C.scale) * press (T.gauge g) c x := by
  obtain ⟨s, loc, sx, d⟩ := hx
  let f := clean a
  have sf : Supports s f := (exists_clean a).choose_spec.mono (empty_subset s)
  let I : Ivl T.space := (Cut.place f ⊤).ivl
  let J : Ivl T.space := ⟨dot T e C.cell, Cut.unit, dot_le ..⟩
  have si : Supports s I :=
    (sf.place (.of_fixed (by simp))).ivlI
  have sj : Supports e.range J :=
    (J.supports_iff).mpr ⟨dot_support T e _, .unitK⟩
  have hi : I.Has (Cut.place f x) :=
    ⟨bot_le, Cut.place_le_place.mpr le_top⟩
  have h := (T.gauge g).soft_cyl (P := J) hc hc ⟨C.dot_split T e, (T.gauge g).split_unit⟩
    Cut.bare_unit
    (by
      change (T.gauge g).Flat (Cut.place f ⊤)
      rw [Cut.place_top_axis]
      exact (T.gauge g).flat_axis _)
    hi ⟨_, _, e.local_range, loc, sj, si, d.symm⟩
    ⟨_, _, e.local_range, loc, sj, sf.place sx, d.symm⟩
  have r : J.rk = 1 - C.scale := by
    unfold Ivl.rk
    change Cut.unit.rk - (dot T e C.cell).rk = _
    rw [Cut.rk_unit, dot_rk]
  rw [r, Ivl.cyl_eq hi, show J.hi = Cut.unit from rfl, Cut.tensor_unit] at h
  unfold press
  rw [Cut.place_sup, packed_rep]
  exact h

theorem tendsto_press (x : S.pred a) :
    Tendsto (fun c => ENNReal.ofReal (press g c x)) atTop (𝓝 (g x)) := by
  rw [← g.cut_place (clean a)]
  exact g.tendsto_soft _

variable {c : ℝ}

theorem press_dist (hc : 0 ≤ c) (x y : S.pred a) :
    |press g c x - press g c y| ≤ c * dist x y := by
  rw [← Cut.dist_place (clean a)]
  exact g.soft_abs_sub hc hc le_rfl le_rfl ..

theorem press_vs_flat (hc : 0 ≤ c) (x : S.pred a) {y} (hy : g y = 0) :
    press g c (x ⊔ y) ≤ press g c x ∧ press g c (x ⊓ y) ≤ press g c x := by
  unfold press
  rw [Cut.place_sup, Cut.place_inf]
  have h := g.soft_submod hc hc (Cut.place (clean a) x) (Cut.place (clean a) y)
  rw [g.soft_flat ((g.flat_place _ _).mpr hy), add_zero] at h
  exact ⟨le_trans (le_add_of_nonneg_right g.soft_nonneg) h,
    le_trans (le_add_of_nonneg_left g.soft_nonneg) h⟩

theorem flat_rep {y : S.pred Mat.one} (hy : g y = 0) (a : Mat) :
    g (rep a y) = 0 := by
  rw [← g.flat_place (clean a), packed]
  exact g.flat_copies hy _

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
