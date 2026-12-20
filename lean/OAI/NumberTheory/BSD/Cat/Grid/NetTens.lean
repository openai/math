module

public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
public import OAI.NumberTheory.BSD.Cat.Grid.NetProd
public import OAI.NumberTheory.BSD.C03.Slope.Diamond

/-!
# Product rule on whole grids

Extension of the two-step grid interface (`Rect`, `Rect.Grid`) to full
poset filtrations: all downsets behave correctly for rank, intersection
and degree, if the inputs are flat for degree — that is, consist of regular
cuts, on which degree is modular. Includes the case of two ordinary linear
filtrations by regular cuts.

The reason the two-step rule suffices is that it already determines the
degree increment across a cell (`Grid.d_box_sub_corner`). In any net,
supermodularity gives that adding a cell increases degree by *at least*
this local increment. If the increments sum to the full degree then
we must have equality everywhere (`Net.flat_of_sum_dw`).

* `Net.Flat`: net flat for degree.
* `Net.dw`: cell degree increment.
* `Rect.net`: product net.
* `Rect.Grid.flat_net`: product of flat nets is flat.
* `Rect.Grid.d_net`: degree is the sum of the Leibniz-rule increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR LowerSet

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

namespace Net

variable {L : Type*} [RankLat L] (N : Net ι L) (D : Degree L)

/-- A net is flat for a degree if every pair of downsets gives an exact
diamond. -/
structure Flat : Prop where
  diamond (s t : LowerSet ι) : D.Diamond (N s) (N t)

/-- Degree increment across a cell, at its principal pair of cuts. -/
def dw (i : ι) : ℝ := D.d (N.hi i) - D.d (N.lo i)

theorem reg_of_hi [Finite ι] (h : ∀ i, D.reg (N.hi i)) (s) : D.reg (N s) := by
  induction s using single_induction with
  | empty => simp
  | step i s t hst ih =>
    rw [← N.sup_hi hst]
    exact D.reg_sup ih (h i)

theorem flat_of_linear {ι : Type*} [LinearOrder ι] (N : Net ι L) (D : Degree L)
    (r : ∀ s, D.reg (N s)) : N.Flat D where
  diamond s t := by
    rcases le_total s t with h | h
    · exact .of_le (r _) (N.mono h) (r _)
    · exact (Degree.Diamond.of_le (r _) (N.mono h) (r _)).symm

theorem flat_single (i : ι) : (single i).Flat D where
  diamond s t := by
    rw [single_apply, single_apply]
    split
    · split
      · exact .of_le D.reg_top le_rfl D.reg_top
      · exact (Degree.Diamond.of_le D.reg_bot bot_le D.reg_top).symm
    · split
      · exact .of_le D.reg_bot bot_le D.reg_top
      · exact .of_le D.reg_bot le_rfl D.reg_bot

theorem flat_zero : N.Flat 0 where
  diamond _ _ := ⟨trivial, trivial, rfl⟩

theorem dw_zero_of_wt_zero {i} (hw : N.wt i = 0) : N.dw D i = 0 := by
  rw [wt, sub_eq_zero] at hw
  rw [dw, eq_of_len_eq (N.lo_le_hi _) hw.symm, sub_self]

namespace Flat
variable {N D} (h : N.Flat D)
include h

theorem reg (s) : D.reg (N s) := (h.diamond s s).left

theorem reg_lo (i) : D.reg (N.lo i) := h.reg _
theorem reg_hi (i) : D.reg (N.hi i) := h.reg _

theorem eq (s t) :
    D.d (N s) + D.d (N t) = D.d (N (s ⊓ t)) + D.d (N (s ⊔ t)) := by
  rw [map_inf, map_sup, (h.diamond s t).eq]

theorem push (f : ι → κ) (hf : Monotone f) : (N.push f hf).Flat D where
  diamond _ _ := h.diamond _ _

theorem shift (x : ℝ) : N.Flat (D.shift x) where
  diamond s t := (h.diamond s t).shift _

theorem scale (c : ℝ) : N.Flat (D.scale c) where
  diamond s t := (h.diamond s t).scale _

theorem dw_shift (x : ℝ) (i) : N.dw (D.shift x) i = N.dw D i + x * N.wt i := by
  rw [dw, D.d_shift (h.reg_hi _), D.d_shift (h.reg_lo _), dw, wt]; ring

theorem dw_eq {i s t} (hst : Single i s t) : N.dw D i = D.d (N t) - D.d (N s) := by
  have e := h.eq s (Iic i)
  rw [hst.inf_Iic, hst.sup_Iic] at e
  rw [dw, hi, lo]
  linarith only [e]

theorem sum_dw [Finite ι] (s : LowerSet ι) : s.cells.sum (N.dw D) = D.d (N s) := by
  induction s using single_induction with
  | empty => simp
  | step i s t hst ih => rw [hst.sum_cells, ih, h.dw_eq hst]; ring

theorem sum_dw_top [Fintype ι] : ∑ i, N.dw D i = D.d ⊤ := by
  simpa using h.sum_dw ⊤

theorem sum_dw_sdiff [Finite ι] [DecidableEq ι] {s t : LowerSet ι} (hst : s ≤ t) :
    (t.cells \ s.cells).sum (N.dw D) = D.d (N t) - D.d (N s) := by
  rw [Finset.sum_sdiff_eq_sub (cells_mono hst), h.sum_dw, h.sum_dw]

theorem push_dw [Fintype ι] [DecidableEq κ] (f : ι → κ) (hf : Monotone f) (j : κ) :
    (N.push f hf).dw D j = ∑ i with f i = j, N.dw D i := by
  classical
  rw [dw, hi, lo, push_apply, push_apply, ← h.sum_dw_sdiff
    ((OrderHomClass.mono (pullAlong f hf)) (single_Iio_Iic j).le)]
  congr 1
  ext i
  simp
  exact ⟨fun h => h.1.eq_or_lt.resolve_right h.2, fun h => ⟨h.le, h.ge.not_gt⟩⟩

/-- Cell transposition transports degree and regularity. -/
theorem cell_sup {i s t} (hst : Single i s t) {x} (lo : N.lo i ≤ x) (hi : x ≤ N.hi i) :
    (D.reg (N s ⊔ x) ↔ D.reg x) ∧
      (D.reg x → D.d (N s ⊔ x) - D.d (N s) = D.d x - D.d (N.lo i)) := by
  have d : D.Diamond (N.hi i) (N s) := h.diamond _ _
  rw [sup_comm, ← N.inf_hi hst, inf_comm]
  rw [← N.inf_hi hst, inf_comm] at lo
  exact ⟨d.reg_sup_iff lo hi, fun r => d.d_sup r lo hi⟩

theorem cell_inf {i s t} (hst : Single i s t) {y} (lo : N s ≤ y) (hi : y ≤ N t) :
    (D.reg (N.hi i ⊓ y) ↔ D.reg y) ∧
      (D.reg y → D.d (N.hi i ⊓ y) - D.d (N.lo i) = D.d y - D.d (N s)) := by
  have d : D.Diamond (N.hi i) (N s) := h.diamond _ _
  rw [← N.inf_hi hst, inf_comm (N s)]
  rw [← N.sup_hi hst, sup_comm] at hi
  exact ⟨d.reg_inf_iff lo hi, fun r => d.d_inf r lo hi⟩

end Flat

theorem dw_le {i s t} (hst : Single i s t) (rs : D.reg (N s)) (ri : D.reg (N.hi i)) :
    N.dw D i ≤ D.d (N t) - D.d (N s) := by
  have e := D.supermod rs ri
  rw [N.inf_hi hst, N.sup_hi hst] at e
  rw [dw]
  linarith only [e]

theorem residual_mono [Finite ι] (r : ∀ s, D.reg (N s)) :
    Monotone fun s => D.d (N s) - s.cells.sum (N.dw D) := by
  intro s t hst
  refine single_le_induction hst (fun u => _ ≤ D.d (N u) - u.cells.sum (N.dw D)) le_rfl ?_
  intro i a b h _ _ ih
  refine ih.trans ?_
  rw [h.sum_cells]
  linarith only [N.dw_le D h (r a) (r (Iic i))]

theorem sum_dw_le [Finite ι] (r : ∀ s, D.reg (N s)) (s : LowerSet ι) :
    s.cells.sum (N.dw D) ≤ D.d (N s) := by
  simpa using N.residual_mono D r (show ⊥ ≤ s from bot_le)

theorem flat_of_sum [Finite ι] (r : ∀ s, D.reg (N s)) (w : ι → ℝ)
    (e : ∀ s : LowerSet ι, s.cells.sum w = D.d (N s)) : N.Flat D where
  diamond s t := by
    classical
    refine ⟨r s, r t, ?_⟩
    have hi : (s ⊓ t).cells = s.cells ∩ t.cells := by ext; simp
    have hu : (s ⊔ t).cells = s.cells ∪ t.cells := by ext; simp
    rw [← map_inf, ← map_sup]
    simp only [← e, hi, hu]
    rw [← Finset.sum_union_inter, add_comm]

theorem flat_of_sum_dw [Fintype ι] (r : ∀ s, D.reg (N s))
    (h : D.d ⊤ ≤ ∑ i, N.dw D i) : N.Flat D := by
  refine N.flat_of_sum D r (N.dw D) fun s => le_antisymm (N.sum_dw_le D r s) ?_
  have k := N.residual_mono D r (show s ≤ ⊤ from le_top)
  simp only [map_top, cells_top] at k
  exact sub_nonpos.mp (k.trans (sub_nonpos.mpr h))

end Net

namespace Rect

section
variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]
  [Strict P] (R : Rect L M P)

theorem boxLaw : Net.BoxLaw R.box where
  bot_left := R.box_bot_left
  bot_right := R.box_bot_right
  sup_left := R.box_sup_left
  sup_right := R.box_sup_right
  top := by simp
  sep x y a b := by
    rw [box_top_left, box_top_right, ← cross_eq_sup, box_inf_cross]

variable [Finite ι] [Finite κ] (N : Net ι L) (T : Net κ M)

/-- Product filtration on a rectangular product. -/
def net : Net (ι × κ) P := N.prod T R.boxLaw

theorem net_apply (s) :
    R.net N T s = s.cells.sup (fun p => R.box (N.hi p.1) (T.hi p.2)) := rfl

@[simp] theorem net_prod (s t) :
    R.net N T (s ×ˢ t) = R.box (N s) (T t) := N.prod_prod ..

@[simp] theorem net_hi (p : ι × κ) :
    (R.net N T).hi p = R.box (N.hi p.1) (T.hi p.2) := N.prod_hi ..

@[simp] theorem net_lo (p : ι × κ) :
    (R.net N T).lo p = R.corner (N.lo p.1) (N.hi p.1) (T.lo p.2) (T.hi p.2) := N.prod_lo ..

@[simp] theorem net_wt (p : ι × κ) :
    (R.net N T).wt p = N.wt p.1 * T.wt p.2 := by
  rw [Net.wt, net_hi, net_lo, R.len_box_sub_corner (N.lo_le_hi _) (T.lo_le_hi _)]; rfl

theorem len_net (s) :
    len (R.net N T s) = s.cells.sum fun p => N.wt p.1 * T.wt p.2 := by
  simpa only [R.len_bot, sub_zero, funext (net_wt R N T)] using
    ((R.net N T).sum_wt s).symm

end

namespace Grid

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  [Finite ι] [Finite κ] {N : Net ι L} {T : Net κ M}
  (g : R.Grid D E F)

include g

theorem reg_net (rn : ∀ s, D.reg (N s)) (rt : ∀ t, E.reg (T t)) (v) :
    F.reg (R.net N T v) :=
  (R.net N T).reg_of_hi F (fun _ => by rw [net_hi]; exact g.reg_box (rn _) (rt _)) v

theorem net_dw (rn : ∀ s, D.reg (N s)) (rt : ∀ t, E.reg (T t)) (p : ι × κ) :
    (R.net N T).dw F p = N.dw D p.1 * T.wt p.2 + N.wt p.1 * T.dw E p.2 := by
  rw [Net.dw, net_hi, net_lo]
  exact g.d_box_sub_corner (N.lo_le_hi _) (T.lo_le_hi _) (rn _) (rn _) (rt _) (rt _)

theorem flat_net (hn : N.Flat D) (ht : T.Flat E) : (R.net N T).Flat F := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply Net.flat_of_sum_dw _ _ (g.reg_net hn.reg ht.reg)
  rw [g.d_top, Fintype.sum_prod_type]
  simp only [g.net_dw hn.reg ht.reg, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hn.sum_dw_top, ht.sum_dw_top, N.sum_wt_top, T.sum_wt_top,
    HeckeWeil.AR.len_bot, sub_zero]
  exact le_rfl

theorem d_net (hn : N.Flat D) (ht : T.Flat E) (s) :
    F.d (R.net N T s) =
      s.cells.sum fun p => N.dw D p.1 * T.wt p.2 + N.wt p.1 * T.dw E p.2 := by
  rw [← (g.flat_net hn ht).sum_dw, funext (g.net_dw hn.reg ht.reg)]

end Grid
end Rect
end OAI.NumberTheory.BSD
