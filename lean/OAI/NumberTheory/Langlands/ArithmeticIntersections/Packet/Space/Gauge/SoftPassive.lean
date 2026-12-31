module

public import OAI.NumberTheory.Langlands.Regularize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SoftShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SplitApart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.ArrayBasic

/-!
# Passive factors for softening

A split complementary factor scales soft cost exactly. First prove the
inequality by testing the optimizer tensored with the factor. For equality,
put back the other summand to reduce to full coordinate axis.

Consequences include exact height and bid formulas, and robustness for
approximate cylinder covers uniformly in the passive factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut _root_.Filter
open scoped Topology ENNReal

namespace Space.Gauge

variable {S : Space} (h : S.Gauge) {X Y Z : Cut S} {I P : Ivl S} {a b : ℝ}

section
variable (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem soft_tensor_le (y : h.Flat Y) (by_ : Y.Bare) (d : Apart Y X) :
    h.soft a b (X ⊗ᵤ Y) ≤ Y.rk * h.soft a b X := by
  obtain ⟨W, e, s, -⟩ := h.soft_exists ha hb X
  have dw := d.mono fun t _ => s t
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Y.rk_nonneg h.soft_nonneg)).mp
  refine (h.soft_le_penalty _ _ _ (W ⊗ᵤ Y)).trans ?_
  rw [ENNReal.ofReal_mul Y.rk_nonneg, ← e, penalty, penalty, mul_add]
  refine add_le_add (h.tensor_le_of_flat dw.symm y) (le_of_eq ?_)
  rw [Cut.gap_tensor by_ dw d, Cut.gap_tensor by_ d dw,
    ← ENNReal.ofReal_mul Y.rk_nonneg]
  congr 1
  ring

omit ha hb in
private theorem tensor_disjoint {B Y Z : Cut S}
    (by_ : Y.Bare) (bz : Z.Bare) (dy : Apart B Y) (dz : Apart B Z)
    (e : Disjoint Y Z) :
    Disjoint (B ⊗ᵤ Y) (B ⊗ᵤ Z) := by
  rw [disjoint_iff, ← Cut.tensor_inf by_ bz dy dz, e.eq_bot, Cut.tensor_bot]

theorem soft_tensor_sup (y : h.Flat Y) (z : h.Flat Z) (by_ : Y.Bare) (bz : Z.Bare)
    (dy : Apart X Y) (dz : Apart X Z) (e : Disjoint Y Z) :
    h.soft a b (X ⊗ᵤ (Y ⊔ Z)) = h.soft a b (X ⊗ᵤ Y) + h.soft a b (X ⊗ᵤ Z) := by
  rw [Cut.tensor_sup by_ bz dy dz]
  have x := le_axis.mpr X.in_keys
  have f := h.flat_axis X.keys
  exact h.soft_sup ha hb (f.tensor y) (f.tensor z)
    (tensor_disjoint by_ bz dy.symm.axis_keys.symm dz.symm.axis_keys.symm e)
    (Cut.tensor_mono x le_rfl) (Cut.tensor_mono x le_rfl)

private theorem soft_tensor_subaxis (by_ : Y.Bare) (d : Apart X Y)
    (K : Finset Key) (s : K ⊆ Y.keys) :
    h.soft a b (X ⊗ᵤ axis K) = (axis K : Cut S).rk * h.soft a b X := by
  classical
  have bk {J : Finset Key} (e : J ⊆ Y.keys) : (axis J : Cut S).Bare :=
    (in_axis J).mono (fun _ hk => Cut.in_iff.mp by_ (e hk))
  have dk {J : Finset Key} (e : J ⊆ Y.keys) : Apart X (axis J : Cut S) :=
    d.mono fun _ lt q => Cut.supports_axis (fun _ hk => Cut.in_iff.mp (q.zone lt) (e hk))
  induction K using Finset.induction with
  | empty => simp [h.soft_flat h.flat_bot]
  | insert k K hk ih =>
      have sk : ({k} : Finset Key) ⊆ Y.keys := Finset.singleton_subset_iff.mpr (s (by simp))
      have sj := (Finset.subset_insert _ _).trans s
      have d : Disjoint (axis {k} : Cut S) (axis K) :=
        (in_axis _).disjoint (in_axis _) (by simpa)
      rw [axis_insert, Cut.rk_sup_of_disjoint d,
        h.soft_tensor_sup ha hb (h.flat_axis _) (h.flat_axis _) (bk sk) (bk sj) (dk sk) (dk sj) d,
        h.soft_tensor_axis_singleton ha hb, ih sj, add_mul]
      simp

theorem soft_tensor (y : h.Split Y) (by_ : Y.Bare) (d : Apart Y X) :
    h.soft a b (X ⊗ᵤ Y) = Y.rk * h.soft a b X := by
  obtain ⟨Z, z, e, p, dz⟩ := h.exists_axis_compl_apart y d.symm
  have bz : Z.Bare :=
    ((in_axis Y.keys).mono (Cut.in_iff.mp by_)).of_le (le_sup_right.trans e.le)
  have sum := h.soft_tensor_subaxis ha hb by_ d.symm Y.keys Finset.Subset.rfl
  rw [← e, Cut.rk_sup_of_disjoint p,
    h.soft_tensor_sup ha hb y.flat z.flat by_ bz d.symm dz p] at sum
  linarith [h.soft_tensor_le ha hb y.flat by_ d, h.soft_tensor_le ha hb z.flat bz dz.symm]

theorem soft_cyl (y : h.SplitI P) (bp : P.Bare) (f : h.Flat I.hi) (hx : I.Has X)
    (d : Apart P I) (dx : Apart P X) :
    h.soft a b (I.cyl P X) = P.rk * h.soft a b X := by
  obtain ⟨Z, z, e, p, dz⟩ := h.exists_compl_apart y (d.prod dx).symm
  have bz : Z.Bare := bp.hi.of_le (le_sup_right.trans e.le)
  have r : P.rk = Z.rk := by
    rw [Ivl.rk, ← e, Cut.rk_sup_of_disjoint p]
    abel
  have c : I.cyl P X = (I.hi ⊗ᵤ P.lo) ⊔ (X ⊗ᵤ Z) := by
    rw [Ivl.cyl_eq hx, ← e, Cut.tensor_sup bp.lo bz dx.symm.loK dz.symm.snd.symm,
      sup_comm, ← sup_assoc, sup_eq_left.mpr (Cut.tensor_mono hx.2 le_rfl)]
  rw [c, h.soft_sup ha hb (f.tensor y.1.flat) (f.tensor z.flat)
      (tensor_disjoint bp.lo bz d.hiK.symm.loK dz.symm.fst.hiK.symm p)
      le_rfl (Cut.tensor_mono hx.2 le_rfl),
    h.soft_flat (f.tensor y.1.flat), h.soft_tensor ha hb z bz dz.symm.snd, r, zero_add]

end

private theorem cut_scale {c : ℝ} (hc : 0 ≤ c) {X Y : Cut S}
    (g : ∀ t, 0 ≤ t → h.soft t t X = c * h.soft t t Y) :
    h.cut X = ENNReal.ofReal c * h.cut Y := by
  refine tendsto_nhds_unique (h.tendsto_soft X)
    ((ENNReal.Tendsto.const_mul (h.tendsto_soft Y) (.inr ENNReal.ofReal_ne_top)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [g t ht, ENNReal.ofReal_mul hc]

theorem cut_tensor (y : h.Split Y) (by_ : Y.Bare) (d : Apart Y X) :
    h.cut (X ⊗ᵤ Y) = ENNReal.ofReal Y.rk * h.cut X :=
  h.cut_scale Y.rk_nonneg (fun _ ht => h.soft_tensor ht ht y by_ d)

theorem cut_cyl (y : h.SplitI P) (bp : P.Bare) (f : h.Flat I.hi) (hx : I.Has X)
    (d : Apart P I) (dx : Apart P X) :
    h.cut (I.cyl P X) = ENNReal.ofReal P.rk * h.cut X :=
  h.cut_scale P.rk_nonneg (fun _ ht => h.soft_cyl ht ht y bp f hx d dx)

private theorem bid_scale {c : ℝ} (ha : 0 ≤ a) {X Y : Cut S}
    (g : ∀ b, 0 ≤ b → h.soft a b X = c * h.soft a b Y) :
    h.bid a X - a * X.rk = c * (h.bid a Y - a * Y.rk) := by
  refine tendsto_nhds_unique (h.tendsto_soft_bid ha X)
    (((h.tendsto_soft_bid ha Y).const_mul c).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with b hb using (g b hb).symm

theorem bid_tensor (ha : 0 ≤ a) (y : h.Split Y) (by_ : Y.Bare) (d : Apart Y X) :
    h.bid a (X ⊗ᵤ Y) = Y.rk * h.bid a X := by
  have e := h.bid_scale ha (fun _ hb => h.soft_tensor ha hb y by_ d)
  rw [Cut.rk_tensor by_ d] at e
  linarith

theorem bid_cyl (ha : 0 ≤ a) (y : h.SplitI P) (bp : P.Bare) (f : h.Flat I.hi)
    (hx : I.Has X) (d : Apart P I) (dx : Apart P X) :
    h.bid a (I.cyl P X) - a * (I.cyl P X).rk = P.rk * (h.bid a X - a * X.rk) :=
  h.bid_scale ha (fun _ hb => h.soft_cyl ha hb y bp f hx d dx)

/-- Passive resetting with approximate data, uniform in passive factor. -/
theorem cyl_reset (f : h.Flat I.hi) (hx : I.Has X) {r : ℝ≥0∞} (hr : r < h.cut X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {P : Ivl S}, h.SplitI P → P.Bare → Apart P I → Apart P X →
      ∀ W : Cut S, ENNReal.ofReal P.rk * r ≤
        h.cut W + ENNReal.ofReal (c * dist W (I.cyl P X)) := by
  obtain ⟨c, hc, hx'⟩ :=
    ((eventually_ge_atTop 0).and ((h.tendsto_soft X).eventually (lt_mem_nhds hr))).exists
  refine ⟨c, hc, ?_⟩
  intro P y bp d dx W
  rw [dist_eq_gap, mul_add]
  refine le_trans (mul_le_mul_right hx'.le _) ?_
  rw [← ENNReal.ofReal_mul P.rk_nonneg, ← h.soft_cyl hc hc y bp f hx d dx]
  exact h.soft_le_penalty _ _ _ _

theorem split_tensor (x : h.Split X) (y : h.Split Y) (by_ : Y.Bare) (d : Apart Y X) :
    h.Split (X ⊗ᵤ Y) := by
  obtain ⟨U, u, e, p, du⟩ := h.exists_axis_compl_apart x d
  have fy := d.axis_keys.symm
  obtain ⟨V, v, n, q, dv⟩ := h.exists_axis_compl_apart y fy
  have bv : V.Bare :=
    ((in_axis Y.keys).mono (Cut.in_iff.mp by_)).of_le (le_sup_right.trans n.le)
  have s : h.Slice (X ⊗ᵤ Y) (axis X.keys ⊗ᵤ Y) := by
    refine ⟨_, u.flat.tensor y.flat, ?_, ?_⟩
    · rw [← sup_tensor by_ d du, e]
    · rw [disjoint_iff, ← inf_tensor by_ d du, p.eq_bot, bot_tensor]
  have t : h.Slice (axis X.keys ⊗ᵤ Y) (axis X.keys ⊗ᵤ axis Y.keys) := by
    refine ⟨_, (h.flat_axis _).tensor v.flat, ?_, tensor_disjoint by_ bv fy dv q⟩
    rw [← tensor_sup by_ bv fy dv, n]
  have r := s.trans t
  have direct : DirectKeys (Frame.keys X.keys).range (Frame.keys Y.keys).range := by
    rw [Frame.range_keys, Frame.range_keys]
    exact d.symm.directKeys by_
  rw [axis, axis, tensor_place_of direct, S.rect_top, S.cols_top, place_top_axis] at r
  exact ⟨x.flat.tensor y.flat, _, r⟩

theorem splitI_tensor (x : h.SplitI I) (y : h.SplitI P) (bp : P.Bare) (d : Apart P I) :
    h.SplitI (I ⊗ᵥ P) := by
  have hi := h.split_tensor x.2 y.2 bp.hi d.hiK.symm.hiK.symm
  refine ⟨hi.of_slice (x.flat.tensor y.flat).1 ?_, hi⟩
  obtain ⟨Y, ys, e, p, dy⟩ := h.exists_compl_apart y d.symm
  have by_ : Y.Bare := bp.hi.of_le (le_sup_right.trans e.le)
  have dlo := dy.symm.loK
  have dhi := dy.symm.hiK
  obtain ⟨V, v, n, q⟩ := (h.split_tensor x.1 ys by_ dlo).slice
      (x.2.flat.tensor ys.flat) (Cut.tensor_mono I.le le_rfl)
  have lo : (I ⊗ᵥ P).lo = I.hi ⊗ᵤ P.lo ⊔ I.lo ⊗ᵤ Y := by
    rw [Ivl.tensor_lo, ← e, tensor_sup bp.lo by_ d.loK.symm.loK dlo.symm,
      sup_comm, ← sup_assoc, sup_eq_left.mpr (Cut.tensor_mono I.le le_rfl)]
  rw [lo]
  refine ⟨V, v, ?_, ?_⟩
  · rw [sup_assoc, n, ← tensor_sup bp.lo by_ d.hiK.symm.loK dhi.symm, e]
  · have dis : Disjoint (V ⊔ I.lo ⊗ᵤ Y) (I.hi ⊗ᵤ P.lo) := by
      rw [sup_comm, n]
      exact tensor_disjoint by_ bp.lo dhi.symm d.hiK.symm.loK p.symm
    rw [sup_comm]
    exact (q.symm.disjoint_sup_right_of_disjoint_sup_left dis).symm

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
