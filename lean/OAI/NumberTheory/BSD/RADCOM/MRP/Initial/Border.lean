module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.PairCaps
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Border geometry of the initial plot

On each lane, compute the tangent inverse as a sum of pair inverses.
In the Schur complement on a pair, the signs on both sites agree and
exactly the off-diagonal term survives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

/-! ## Summing tangent inverses -/

namespace Cell

def cap (x : Cell) : ℝ := (HMat.diagId x.axes).capacity x.face.cost x.width

def tangent (x : Cell) : HMat ℕ := (HMat.diagId x.axes).tinv x.face.cost x.width

variable [HMat.RegionTheory]

theorem add_cap {x y : Cell} (hx : x.OK W) (hy : y.OK W) (hd : x.Apart y) :
    (x + y).cap = x.cap * y.cap := by
  rw [cap, add_axes, add_face, add_width, HMat.diagId_union hd,
    Face.cost_union (hx.face.kdisjoint hy.face hd)]
  exact hx.face.kcost.capacity_sum hy.face.kcost
    ((QMat.cols_diagId _).disjoint_rowSpace (QMat.cols_diagId _) hd)
    hx.valid.rowLE_diagId hy.valid.rowLE_diagId

theorem add_tangent {x y : Cell} (hx : x.OK W) (hy : y.OK W) (hd : x.Apart y)
    (xp : 0 < x.cap) (yp : 0 < y.cap) :
    (x + y).tangent = x.tangent + y.tangent := by
  rw [tangent, add_axes, add_face, add_width, HMat.diagId_union hd,
    Face.cost_union (hx.face.kdisjoint hy.face hd)]
  refine hx.face.kcost.tinv_sum_orthogonal hy.face.kcost ?_
    hx.valid.rowLE_diagId hy.valid.rowLE_diagId xp yp
  rw [HMat.mat_diagId, HMat.mat_diagId, QMat.diagId_mul_diagId,
    Finset.disjoint_iff_inter_eq_empty.mp hd, QMat.diagId_empty]

theorem Frame.sum_tangent {ι : Type*} {f : ι → Cell} (h : Frame W f)
    (hp : ∀ i, 0 < (f i).cap) (s : Finset ι) :
    0 < (∑ i ∈ s, f i).cap ∧
      (∑ i ∈ s, f i).tangent = ∑ i ∈ s, (f i).tangent := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, cap, tangent, zero_axes, zero_face, zero_width,
      Face.cost_empty]
    constructor
    · simpa using (zero_cost ∅).capacity_self_pos
    · simpa using tinv_scalar ∅ 1
  | @insert i s hi ih =>
    have hd := h.sep (Finset.disjoint_singleton_left.mpr hi)
    rw [Finset.sum_singleton] at hd
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_cap (h.ok i) (h.sum s) hd,
      add_tangent (h.ok i) (h.sum s) hd (hp i) ih.1, ih.2]
    exact ⟨mul_pos (hp i) ih.1, rfl⟩

end Cell

def AxisPair.inv (a : AxisPair) (ε : ℝ) : HMat ℕ :=
  (1/4 : ℝ) • a.I - (ε/8) • a.wall.wt

namespace AxisPair.Good

variable [HMat.RegionTheory] {a : AxisPair} (h : a.Good W)
include h

theorem cell_cap (m : Bool) : (a.cell 4 m (!m)).cap = 8 := by
  cases m
  · change a.I.capacity (Face.cost {a.wall}) ((4 : ℝ) • a.I) = _
    rw [Face.cost_singleton, h.cap_face (by norm_num)]
    norm_num
  · change a.I.capacity (Face.cost ∅) ((4 : ℝ) • a.I - a.wall.wt) = _
    rw [Face.cost_empty, h.cap_cut_base (by norm_num)]
    norm_num

theorem tangent (m : Bool) :
    (a.cell 4 m (!m)).tangent = a.inv (if m then -1 else 1) := by
  cases m
  · change a.I.tinv (Face.cost {a.wall}) ((4 : ℝ) • a.I) = _
    rw [Face.cost_singleton, h.tinv_plus]
    rfl
  · change a.I.tinv (Face.cost ∅) ((4 : ℝ) • a.I - a.wall.wt) = a.inv (-1)
    rw [Face.cost_empty, h.tinv_minus, inv, neg_div, neg_smul, sub_neg_eq_add]

end AxisPair.Good

theorem Layout.Ready.tangent [HMat.RegionTheory] {L : Layout R}
    (h : L.Ready W) (r σ) :
    (HMat.diagId L.axes).tinv (L.face σ (plus r)).cost
      (L.offset σ (minus r) + (4 : ℝ) • HMat.diagId L.axes) =
      ∑ i, (L.matched σ i).inv (sign (r.l i)) := by
  have hp (i) : 0 < (L.cells σ 4 (minus r) (plus r) i).cap :=
    lt_of_lt_of_eq (by norm_num) ((h.matched σ i).cell_cap _).symm
  have d := ((h.cells σ 4 _ _).sum_tangent hp Finset.univ).2
  rw [total_cells] at d
  refine d.trans (Finset.sum_congr rfl (fun i _ => ?_))
  exact ((h.matched σ i).tangent (minus r i)).trans (by simp [minus, sign])

/-! ## Site diagonals -/

namespace Layout

variable (L : Layout R)

theorem diag_valid (k : Kinds) (d) : k.Valid L.axes true (L.diag d) :=
  Kinds.Valid.sum fun e _ => (atom_valid (L.axis_mem e)).real_smul _

theorem diag_on (d) : (L.diag d).On L.axes :=
  (L.diag_valid ⟨fun _ => true⟩ d).on

theorem diag_const (t : ℝ) : L.diag (fun _ => t) = t • HMat.diagId L.axes := by
  rw [diag, ← Finset.smul_sum, sum_atom]

theorem diag_mono {d e} (h : d ≤ e) : L.diag d ≤ L.diag e := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (h i)) (HMat.diagId_nonneg _)

theorem tr_diag (d) : (L.diag d).mat.tr = ∑ e, d e := by
  rw [diag, HMat.mat_sum, QMat.tr_sum]
  simp [atom]

theorem mul_diag (d) (e : Site R) :
    QMat.unitRow (L.axis e) * (L.diag d).mat = d e • QMat.unitRow (L.axis e) := by
  rw [diag, HMat.mat_sum, QMat.mul_sum, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · rw [atom_sq, HMat.mat_smul, HMat.mat_sq, QMat.mul_smul, QMat.adj_unitRow, ← QMat.mul_assoc,
      QMat.unitRow_mul_unitCol_self, QMat.one_mul]
  · intro f _ hf
    rw [atom_sq, HMat.mat_smul, HMat.mat_sq, QMat.mul_smul, QMat.adj_unitRow, ← QMat.mul_assoc,
      QMat.unitRow_mul_unitCol, ite_eq_right (L.inj.ne (Ne.symm hf)), QMat.zero_mul, smul_zero]

theorem diag_mul_diag (d g) :
    (L.diag d).mat * (L.diag g).mat = (L.diag (fun i => d i * g i)).mat := by
  rw [diag, HMat.mat_sum, QMat.sum_mul]
  conv => rhs; rw [diag, HMat.mat_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [atom_sq, HMat.mat_smul, HMat.mat_smul, HMat.mat_sq, QMat.smul_mul, QMat.mul_assoc,
    mul_diag, QMat.mul_smul, smul_smul]

theorem cross_valid (k : Kinds) (r) : k.Cross L.axes L.axes (L.cross r) := by
  have h := (L.diag_valid k (flipSite r)).real_smul (2 * Real.sqrt (scale R))
  rw [cross, ← HMat.mat_smul]
  exact ⟨h.on.rows, h.on.cols, h.width⟩

theorem mul_cross (r e) :
    QMat.unitRow (L.axis e) * L.cross r =
      (2 * Real.sqrt (scale R) * flipSite r e) • QMat.unitRow (L.axis e) := by
  rw [cross, QMat.mul_smul, mul_diag, smul_smul]

theorem corner_strict (r) (hp : 0 < scale R) :
    (HMat.diagId L.axes).Strict (L.corner r) := by
  refine ⟨scale R / 2, by positivity, ?_⟩
  rw [← diag_const, corner]
  apply L.diag_mono
  rintro ⟨i, _ | _⟩ <;>
    simp only [epsSite, sign] <;> split <;> linarith

theorem push_cross (r) :
    (L.coords.lift 1).push (L.cross r) = (4 * scale R) • HMat.diagId L.axes := by
  apply HMat.ext
  rw [HMat.mat_push, ProbeCoords.lift_one, cross, HMat.mat_diagId, QMat.smul_mul,
    (L.diag_on _).cols.mul_diagId, QMat.adj_smul, HMat.adj_mat,
    QMat.smul_mul, QMat.mul_smul, L.diag_mul_diag]
  have d : (fun i => flipSite r i * flipSite r i) = (fun _ => 1) := by
    funext i
    rcases i with ⟨i, _ | _⟩
    · simp only [flipSite, sign]; split <;> norm_num
    · exact one_mul _
  rw [d, diag_const, one_smul, smul_smul, ← pow_two, mul_pow, Real.sq_sqrt (by unfold scale; positivity)]
  norm_num

theorem tr_corner (r) :
    ((L.coords.lift 1).mat * (L.corner r).mat).tr =
      scale R * count R - correction r := by
  rw [ProbeCoords.lift_one, corner, HMat.mat_diagId, (L.diag_on _).rows.diagId_mul,
    tr_diag, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have d : (Finset.univ (α := Site R)).card = count R := by
    rw [← L.axes_card, L.axes_eq, Finset.card_image_of_injective _ L.inj]
  rw [Finset.sum_const, d, nsmul_eq_mul, mul_comm, Fintype.sum_prod_type]
  simp [epsSite, correction, Finset.sum_add_distrib, add_comm]

end Layout

/-! ## Quadratic form evaluation -/

open QMat (unitRow)

private theorem quad_sum {ι : Type*} [Fintype ι] (f : ι → HMat ℕ) (z) :
    (∑ i, f i).quad z = ∑ i, (f i).quad z := by
  simp only [HMat.quad, HMat.mat_sum, QMat.mul_sum, QMat.sum_mul, QMat.tr_sum]

private theorem sq_quad {v : QRow ℕ} {z : QCol ℕ} {x : ℝ}
    (h : v * z = x • (1 : QMat Unit Unit)) : v.sq.quad z = x ^ 2 := by
  rw [HMat.quad, HMat.mat_sq, ← QMat.mul_assoc, ← QMat.adj_mul, QMat.mul_assoc, h,
    QMat.adj_smul, QMat.adj_one, QMat.smul_mul, QMat.one_mul]
  simp [pow_two]

private def At (z : QCol ℕ) (e : ℕ) (x : ℝ) : Prop :=
  unitRow e * z = x • (1 : QMat Unit Unit)

private theorem At.of {z : QCol ℕ} {e : ℕ} {x : ℝ} (h : z e () = x) : At z e x := by
  apply QMat.ext
  rintro ⟨⟩ ⟨⟩
  rw [QMat.unitRow_mul_apply, h, QMat.smul_apply, QMat.one_apply, ite_eq_left rfl]
  exact (Algebra.smul_def x _).trans (mul_one _) |>.symm

private theorem At.quad {z e x} (h : At z e x) : (atom e).quad z = x ^ 2 := by
  rw [atom_sq]
  exact sq_quad h

private theorem AxisPair.inv_quad {a : AxisPair} (hne : a.x ≠ a.y)
    {z x y} (hx : At z a.x x) (hy : At z a.y y) (ε : ℝ) :
    (a.inv ε).quad z = 1/4 * (x ^ 2 + y ^ 2) - ε/8 * (x + y) ^ 2 := by
  rw [inv, HMat.sub_quad, HMat.smul_quad, HMat.smul_quad, I_eq_add hne, HMat.add_quad,
    hx.quad, hy.quad, wt, sq_quad (x := x + y)]
  change (unitRow a.x + unitRow a.y) * z = _
  rw [QMat.add_mul, hx, hy, add_smul]

private theorem At.cross {L : Layout R} {z e x} (h : At z (L.axis e) x) (r) :
    At (L.cross r * z) (L.axis e) (2 * Real.sqrt (scale R) * flipSite r e * x) := by
  rw [At, ← QMat.mul_assoc, Layout.mul_cross, QMat.smul_mul, h, smul_smul]

namespace Layout

private theorem pair_ring {h q : ℝ} (he : q ^ 2 = h) (m : Fin 3) (x y : ℝ) :
    (h - h/2 * sign m) * x ^ 2 + (h - h/2 * sign m) * y ^ 2 -
      (1/4 * ((2*q * sign m * x) ^ 2 + (2*q * 1 * y) ^ 2) -
        sign m/8 * (2*q * sign m * x + 2*q * 1 * y) ^ 2)
      = h * (x * y) := by
  subst h
  unfold sign
  split <;> ring

variable {L : Layout R} {r : Record (Pos R)} {σ : Equiv.Perm (Fin R)}

private theorem pair_quad (h : keeps r σ) {z : QCol ℕ} {x y : Pos R → ℝ}
    (hx : ∀ i, At z (L.axis (i, false)) (x i))
    (hy : ∀ i, At z (L.axis (i, true)) (y i)) :
    (L.corner r).quad z -
      (∑ i, (L.matched σ i).inv (sign (r.l i))).quad (L.cross r * z) =
        scale R * ∑ i, x i * y (matchOf σ i) := by
  rw [corner, diag, quad_sum, ← sum_match σ, quad_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HMat.smul_quad, (hx _).quad, HMat.smul_quad, (hy _).quad,
    matched, AxisPair.inv_quad (L.pair_ne i (matchOf σ i)) ((hx i).cross r)
      ((hy (matchOf σ i)).cross r),
    epsSite, epsSite, ← h.1]
  rw [flipSite, flipSite]
  exact pair_ring (Real.sq_sqrt (by unfold scale; positivity)) _ _ _

private def slot (b : Bool) (x : Fin R → ℝ) (i : Pos R) : ℝ :=
  if b = i.1 then x i.2 else 0

theorem Ready.slope [HMat.RegionTheory] (h : L.Ready W)
    (hr : keeps r σ) (b : Bool) (x y : Fin R → ℝ) :
    (Form.sq (launchDims R) b (Sum.elim x y)).dot (L.coords.drop
      (L.corner r -
        ((HMat.diagId L.axes).tinv (L.face σ (plus r)).cost
          (L.offset σ (minus r) + (4 : ℝ) • HMat.diagId L.axes)).pull (L.cross r))) =
      PermCharge.slope σ x y := by
  rw [Form.sq_dot, ← ProbeCoords.quad_col, h.tangent, HMat.sub_quad, HMat.pull_quad,
    pair_quad hr (x := slot b x) (y := slot b y)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [slot, matchOf, scale, PermCharge.slope, div_eq_mul_inv]
      ring
    · intro c _ hc
      simp [slot, Ne.symm hc]
  · rintro ⟨c, i⟩
    apply At.of
    rw [axis, slot]
    by_cases he : b = c
    · subst c
      rw [ite_eq_left rfl]
      exact L.coords.col_apply b (Sum.elim x y) (.inl i) ()
    · simp [he, L.coords.col_apply_of_ne he]
  · rintro ⟨c, i⟩
    apply At.of
    rw [axis, slot]
    by_cases he : b = c
    · subst c
      rw [ite_eq_left rfl]
      exact L.coords.col_apply b (Sum.elim x y) (.inr i) ()
    · simp [he, L.coords.col_apply_of_ne he]

set_option maxHeartbeats 800000 in
theorem Ready.design [HMat.RegionTheory] [C.Tensor] (h : L.Ready W) :
    (L.plot W).Design W := by
  constructor <;> simp only [plot, Plot.border, Plot.axes, Plot.center]
  · intro r μ
    exact ⟨Kinds.Valid.diagId.real_smul _, L.cross_valid _ _, L.diag_valid _ _⟩
  · intro r
    apply L.corner_strict
    have : 0 < R := lt_of_lt_of_le (by decide) h.lower
    unfold scale
    positivity
  · intro r σ hr A μ i x y
    dsimp only [Border.slopeForm, Border.slope, Layout.lane]
    exact h.slope hr i x y
  · exact L.push_cross
  · exact L.tr_corner

end Layout
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
