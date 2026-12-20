module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plot
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cultivation
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Static
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.BackdropAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {R : ℕ}

theorem scale_nonneg (R : ℕ) : 0 ≤ scale R := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem scale_pos (h : 0 < R) : 0 < scale R := by unfold scale; positivity

theorem atFour : (2 : ℝ) < 4 := by norm_num

namespace Plot.Valid

open Finset

variable [C.Tensor] [C.Rectangle] [C.Length] {M : Plot C R} {W : World T C}
  (h : M.Valid W) (σ : Equiv.Perm (Fin R))
include h

theorem size_pos : 0 < (M.test 4).Z.rk := h.size atFour ▸ pow_pos (by norm_num) _

theorem mass_pos {r} (hr : keeps r σ) : 0 < (M.test 4).mass (matchOf σ) r := by
  rw [Test.mass, ite_eq_left hr.1]
  refine prod_pos fun i _ => ?_
  rw [h.weight, ite_eq_right (hr.2 i)]
  norm_num

local notation "m" => Test.mass (Plot.test M 4) (matchOf σ)

private theorem factor (F : Pos R → Fin 3 → ℝ) :
    ∑ r, m r * ∏ i, F i (r.l i) =
      ∏ i, ∑ b, (if b = 0 then 0 else 8) * F i b := by
  simp only [Test.mass, h.weight, ite_mul, zero_mul, ← prod_mul_distrib, ← sum_filter]
  rw [Fintype.prod_sum]
  refine sum_bij' (fun r _ => r.l) (fun l _ => .fit (matchOf σ) l) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro l _
    exact mem_filter.mpr ⟨mem_univ _, fun i => by simp [Record.fit]⟩
  · intro r hr
    exact Record.ext rfl (funext fun j => by
      simpa [Record.fit] using (mem_filter.mp hr).2 ((matchOf σ).symm j))
  · intros; rfl
  · intros; rfl

private theorem mass_all : ∑ r, m r = (M.test 4).Z.rk := by
  rw [h.size atFour]
  have g := h.factor σ (fun _ _ => 1)
  norm_num [Fin.sum_univ_succ, Pos] at g
  rw [g]
  unfold count
  rw [pow_mul, pow_mul]
  norm_num

private theorem centered (i : Pos R) (F : Pos R → Fin 3 → ℝ)
    (hi : ∀ b, F i b = sign b) :
    ∑ r, m r * ∏ k, F k (r.l k) = 0 := by
  rw [h.factor]
  apply prod_eq_zero (mem_univ i)
  norm_num [Fin.sum_univ_succ, hi, sign, show (2 : Fin 3) ≠ 1 by decide]

private theorem row (i : Pos R) :
    ∑ r, m r * sign (r.l i) = 0 := by
  simpa using h.centered σ i (fun k b => if k = i then sign b else 1) (by simp)

private theorem pair (i j : Pos R) :
    ∑ r, m r * (sign (r.l i) * sign (r.l j)) =
      if j = i then (M.test 4).Z.rk else 0 := by
  split
  · next he =>
      have hs (b) : sign b * sign b = 1 := by unfold sign; split <;> norm_num
      simp_rw [he, hs, mul_one]
      exact h.mass_all σ
  · next hne =>
      have hg := h.centered σ i
        (fun k b => (if k = i then sign b else 1) * (if k = j then sign b else 1))
        (by simp [Ne.symm hne])
      simp only [prod_mul_distrib] at hg
      simpa using hg

omit h [C.Rectangle] in
private theorem correction_sum {r} (hr : m r ≠ 0) :
    correction r = scale R * ∑ i, sign (r.l i) := by
  have hf : r.Fits (matchOf σ) := by
    by_contra g
    exact hr (by rw [Test.mass, ite_eq_right g])
  unfold correction
  rw [← Equiv.sum_comp (matchOf σ) (fun j => sign (r.r j))]
  simp_rw [← hf _]
  ring

theorem mean :
    ∑ r, m r * correction r = 0 := by
  calc
    _ = scale R * ∑ r, m r * ∑ i, sign (r.l i) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : m r = 0
      · simp [hr]
      · rw [correction_sum σ hr, mul_left_comm]
    _ = 0 := by
      simp_rw [mul_sum, ← mul_sum (a := scale R)]
      rw [sum_comm]
      simp [h.row]

theorem second :
    ∑ r, m r * correction r ^ 2 = 2 * (M.test 4).Z.rk := by
  calc
    _ = scale R ^ 2 * ∑ r, m r * (∑ i, sign (r.l i)) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : m r = 0
      · simp [hr]
      · rw [correction_sum σ hr, mul_pow, mul_left_comm]
    _ = scale R ^ 2 * ∑ _i : Pos R, (M.test 4).Z.rk := by
      congr 1
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp [h.pair]
    _ = _ := by
      have hp : (0 : ℝ) < R := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.lower)
      rw [scale, inv_pow, Real.sq_sqrt hp.le]
      simp only [sum_const, card_univ, Pos, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
end Plot.Valid

section TraceFree

variable {O : Orchard (launchDims R)} {π : O.Lane → Equiv.Perm (Fin R)}
  (hs : O.PermSlope π)

include hs

private theorem trace_free (a : O.Lane) : Form.dot 1 (O.g a) = 0 := by
  rw [Form.dot_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [SymMat.dot_eq, Form.one_apply, SymMat.mat_one, Matrix.one_mul, Matrix.trace]
  refine Finset.sum_eq_zero fun k _ => ?_
  let z : (launchDims R).dim i → ℝ := Pi.single k 1
  have he : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    funext j; cases j <;> rfl
  rw [Matrix.diag_apply, ← SymMat.ev_single, ← Form.ev_eq, ← Form.sq_dot]
  change Form.dot (Form.sq _ i z) _ = 0
  rw [he, hs]
  rcases k with k|k <;> simp [PermCharge.slope, z]

private theorem trace_top (h : O.Basic) (i) :
    Form.dot 1 (O.d i ⊤) = 0 := by
  rw [h.d_top]
  simp only [map_sum, map_smul, trace_free hs, smul_zero, Finset.sum_const_zero]

private theorem trace_le (h : O.Basic) {i U} (hu : O.Fresh i U) :
    Form.dot 1 (O.d i U) ≤ 0 := by
  let := WellOrderingRel.isWellOrder.linearOrder (α := O.Lane)
  apply (Form.monotone_dot zero_le_one (h.d_le hu)).trans
  simp only [map_sum, map_smul, trace_free hs, smul_zero, Finset.sum_const_zero, le_refl]

end TraceFree

theorem Plot.valid_center (M : Plot C R) (W : World T C) (w : ℝ) :
    W.Valid M.axes (M.center w) :=
  Kinds.Valid.diagId.real_smul w

theorem Plot.center_nonneg (M : Plot C R) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ M.center w :=
  smul_nonneg hw (HMat.diagId_nonneg _)

theorem Plot.center_sub_mul (M : Plot C R) (x t y : ℝ) :
    M.center (x - t * y) = M.center x - t • M.center y := by
  simp only [center, sub_smul, mul_smul]

namespace Tape

variable [C.Tensor] [C.Length] {Λ : Type} [Fintype Λ]
  {W : World T C} {M : Plot C R}
  {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
  (a : Tape M W X π)

/-- Unscaled grade rank. -/
def weight (r : Record (Pos R)) : ℝ :=
  ((a.display 4).Y r).total.rk

def grove (r : Record (Pos R)) : Grove C (launchDims R) where
  work := M.work
  coords := M.coords
  root := ⟨M.axes, M.border r (a.weight r)⁻¹⟩
  carrier := M.carrier X π r

variable [C.Rectangle]

/-- Terms of the resulting orchard. -/
def term (r : Record (Pos R)) (U : C.Cut) : (a.grove r).Terms W :=
  ⟨a.lift r U, a.lift_le _ _⟩

def length (r : Record (Pos R)) (U : C.Cut) (w : ℝ) : ℝ :=
  len (M.sample w (a.lift r U))

def changeRate (r : Record (Pos R)) (U : C.Cut) : ℝ :=
  dec (a.lift r U) M.axes (M.center 4) (M.center (4 * scale R))

/-- Unnormalized trace of degree. -/
def trace (r : Record (Pos R)) (U : C.Cut) : ℝ :=
  (scale R * count R - correction r) * a.length r U 4 + a.changeRate r U

omit [C.Rectangle] in
theorem weight_nonneg (r) : 0 ≤ a.weight r := Ob.rk_nonneg _

structure Ready : Prop where
  plot : M.Valid W
  tape : a.Valid
  positive : ∀ s, 0 < (X.part s).rk

namespace Ready

variable {a} (h : a.Ready)

include h

set_option maxHeartbeats 800000 in
theorem slope (r : Record (Pos R)) :
    ((a.grove r).orchard W).PermSlope (fun s : {s // lanes π r s} => π s) :=
  fun s => h.plot.slope r (π s.val) s.prop (X.part s.val) (a.weight r)⁻¹

variable [C.Ab] [C.Biexact]

theorem display {w} (hw : 2 < w) : (a.display w).Valid :=
  (h.tape.backdrop hw).display

theorem lift_eq (r) {U} (hu : U ≤ X.total.full) {w} (hw : 2 < w) :
    M.sample w (a.lift r U) = (a.display w).gradeCut r U := by
  have hv := (h.tape.backdrop hw).v r
  unfold Tape.display
  rw [(h.tape.backdrop hw).gradeCut r hu, h.plot.host hw]
  refine inf_eq_left.mpr ?_
  exact (Arr.map_le_full _ _).trans (le_of_eq (congrArg Ob.full hv.tgt))

variable [C.Complete] [C.ProductLength]

section Records

variable [RecordLaws]

theorem laws {w} (hw : 2 < w) : (a.display w).Laws :=
  RecordLaws.laws (h.display hw)

theorem total_length {w} (hw : 2 < w) {U} (hu : U ≤ X.total.full) :
    ∑ r, a.length r U w = w ^ count R * len U := by
  simp_rw [length, h.lift_eq _ hu hw]
  rw [(h.laws hw).sum_len_gradeCut hu, h.plot.size hw]

theorem correction_weight :
    ∑ r, correction r * a.weight r = 0 := by
  simp only [weight, Stack.rk_total, (h.laws atFour).rank_part, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, mul_comm (correction _)]
  rw [show stretch Bool π s = matchOf (π s) from rfl, h.plot.mean, zero_mul]

theorem ok {r} (hr : 0 < a.weight r) : (a.grove r).OK W where
  sub := h.plot.sub
  infinite := h.plot.infinite
  coords := h.plot.fits
  root := ⟨h.plot.within, h.plot.valid r _, inv_pos.mpr hr, h.plot.strict r⟩
  carrier := (h.tape.v r).tgt
  pos s := by
    change {s // lanes π r s} at s
    apply mul_pos (inv_pos.mpr hr)
    have hp : 0 < (((a.display 4).Y r).part s).rk := by
      rw [(h.laws atFour).rank_part]
      exact mul_pos (h.plot.mass_pos (π s) s.prop) (h.positive s)
    unfold Tape.display Backdrop.display at hp
    simpa only [Stack.widen_part] using! hp
  one := inv_mul_cancel₀ hr.ne'

end Records

variable [T.Laws] [C.Linear KB] [C.Compatible KB] [W.Good]

theorem top_trace [RecordLaws] [Cultivation] {r} (hr : 0 < a.weight r) :
    Form.dot 1 (((a.grove r).orchard W).d ((a.grove r).first W) ⊤) = 0 :=
  trace_top (h.slope r) (h.ok hr).good.basic _

variable [TapeTerms]

theorem pp (r) {U} (hu : U ≤ X.total.full) :
    Term W M.axes (M.carrier X π r) (a.lift r U) :=
  TapeTerms.fresh h.tape r hu

theorem fresh (r) {U} (hu : U ≤ X.total.full) :
    ((a.grove r).orchard W).Fresh ((a.grove r).first W) (a.term r U) :=
  h.pp r hu

theorem degree [Appending] (r) {U} (hu : U ≤ X.total.full) :
    Form.dot 1 (((a.grove r).orchard W).d ((a.grove r).first W) (a.term r U)) =
      (a.weight r)⁻¹ * a.trace r U := by
  refine ((h.pp r hu).dot_deg h.plot.fits (h.plot.valid r (a.weight r)⁻¹)
    (show (0 : Form (launchDims R)) ≤ 1 from zero_le_one)).trans ?_
  simp only [Border.degree, Border.mass, Plot.border, h.plot.trace, h.plot.push,
    Tape.trace, length, Plot.sample, changeRate]
  ring

variable [Variation]
open Filter Topology

theorem tendsto_rate (r) {U} (hu : U ≤ X.total.full) :
    Tendsto (fun t : ℝ =>
      (a.length r U (4 - t * (4 * scale R)) - a.length r U 4) / t)
      (𝓝[>] 0) (𝓝 (a.changeRate r U)) := by
  simp only [length, Plot.sample, Plot.center_sub_mul]
  exact (h.pp r hu).tendsto_dec (M.valid_center W 4) (M.valid_center W _)
    (M.center_nonneg (mul_nonneg (by norm_num) (scale_nonneg _)))

theorem trace_nonpos [RecordLaws] [Appending] [Cultivation]
    (r) {U} (hu : U ≤ X.total.full) : a.trace r U ≤ 0 := by
  by_cases hp : 0 < a.weight r
  · have hn := trace_le (h.slope r) (h.ok hp).good.basic (h.fresh r hu)
    rw [h.degree _ hu] at hn
    exact nonpos_of_mul_nonpos_right hn (inv_pos.mpr hp)
  have hz : a.length r U 4 = 0 :=
    le_antisymm (le_trans (len_mono (a.lift_le r U _ _ _)) (not_lt.mp hp))
      (Cut.len_nonneg (M.sample 4 (a.lift r U)))
  rw [Tape.trace, hz, mul_zero, zero_add]
  apply le_of_tendsto (h.tendsto_rate r hu)
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt ht)
  apply sub_nonpos.mpr
  apply (h.pp r hu).len_mono (M.valid_center W _) (M.valid_center W _)
  rw [Plot.center_sub_mul]
  exact sub_le_self _ (smul_nonneg (le_of_lt ht) (M.center_nonneg
    (mul_nonneg (by norm_num) (scale_nonneg _))))

omit h [TapeTerms] [Variation] in
private theorem scalar_deriv (d : ℕ) (c b : ℝ) :
    HasDerivAt (fun t : ℝ => (4 - t * (4 * c)) ^ d * b)
      (-(c * d) * (4 ^ d * b)) 0 := by
  have g := ((((hasDerivAt_id' (0 : ℝ)).mul_const (4 * c)).const_sub 4).pow d).mul_const b
  convert! g using 1
  simp only [zero_mul, sub_zero, one_mul]
  cases d <;> simp [pow_succ]
  ring

variable [RecordLaws]

theorem sum_rate {U} (hu : U ≤ X.total.full) :
    ∑ r, a.changeRate r U =
      -(scale R * count R) * (4 ^ count R * len U) := by
  apply tendsto_nhds_unique (tendsto_finsetSum _ fun r _ => h.tendsto_rate r hu)
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp
    (scalar_deriv (count R) (scale R) (len U))).mono_left (nhdsGT_le_nhdsNE _)).congr' ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 < 4 - t * (4 * scale R) :=
    (show ContinuousAt (fun t : ℝ => 4 - t * (4 * scale R)) 0 by fun_prop).continuousWithinAt
      |>.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hev] with t ht
  rw [← Finset.sum_div, Finset.sum_sub_distrib, h.total_length ht hu, h.total_length atFour hu,
    zero_add, zero_mul, sub_zero, smul_eq_mul, div_eq_inv_mul]

theorem sum_trace {U} (hu : U ≤ X.total.full) :
    ∑ r, a.trace r U = -∑ r, correction r * len ((a.display 4).gradeCut r U) := by
  simp_rw [Tape.trace, sub_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h.sum_rate hu, h.total_length atFour hu]
  simp_rw [length, h.lift_eq _ hu atFour]
  ring

end Ready
end Tape
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
