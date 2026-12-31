module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Low and high cuts on scales

The cut is followed by the scale projection, as everywhere in the
retracted model. Thus even hard frequency masks need not be idempotent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℂ E]

open Set Filter
open scoped Topology

variable (S : HScale E)

/-- Generic frequency mask followed by projection. -/
def mask (p : Set S.Idx) (x : E) : E := S.write (p.indicator (S.read x))

/-- Strict complement of `cut`. -/
def tail (R : ℝ) : E → E := S.mask {i | R < S.w i}

lemma cut_mask (R : ℝ) : S.cut R = S.mask {i | S.w i ≤ R} := rfl

section
variable [S.Solid]

lemma read_cut (R : ℝ) (x : E) (i : S.Idx) :
    S.read (S.cut R x) i = if S.w i ≤ R then S.read x i else 0 := by
  unfold cut; rw [read_write]

lemma read_tail (R : ℝ) (x : E) (i : S.Idx) :
    S.read (S.tail R x) i = if R < S.w i then S.read x i else 0 := by
  unfold tail mask; rw [read_write]
  by_cases h : R < S.w i <;> simp [h]

end

variable {S} {s t C D R r : ℝ} {x : E}

private lemma indicator_mod (hx : S.Has s x) (p : Set S.Idx) :
    Moderate S.w (p.indicator (S.read x)) :=
  (hx.bd.toSq.indicator_weight (p := p) (t := s) S.one_le zero_le_one (by simp)).moderate

lemma Has.cut_add_tail (hx : S.Has s x) (R : ℝ) :
    S.cut R x + S.tail R x = x := by
  rw [cut_mask]
  unfold tail mask
  have h : {i | R < S.w i} = {i | S.w i ≤ R}ᶜ := by ext; simp
  rw [← S.write_add (indicator_mod hx _) (indicator_mod hx _), h, indicator_self_add_compl,
    hx.write_read]

lemma WriteBd.op_mask (hw : S.WriteBd t C) {p : Set S.Idx} (hd : 0 ≤ D)
    (h : ∀ i ∈ p, S.w i ^ (t-s) ≤ D) :
    S.Op s S t (S.mask p) (C * D) where
  add hx hy := by
    unfold mask
    rw [read_add, indicator_add', S.write_add (indicator_mod hx _) (indicator_mod hy _)]
  smul z x hx := by
    unfold mask
    rw [read_smul, ← S.write_smul z (indicator_mod hx _)]
    exact congrArg _ (indicator_const_smul p z (S.read x))
  bd hx := by
    rw [mul_assoc]
    exact hw (hx.toSq.indicator_weight S.one_le hd h)

lemma WriteBd.op_cut_up (hw : S.WriteBd t C) (hr : 0 ≤ R) (h : s ≤ t) :
    S.Op s S t (S.cut R) (C * R^(t-s)) := by
  rw [cut_mask]
  exact hw.op_mask (Real.rpow_nonneg hr _) (fun i hi =>
    Real.rpow_le_rpow (S.w_pos i).le hi (sub_nonneg.mpr h))

lemma WriteBd.op_tail_down (hw : S.WriteBd t C) (hr : 0 < R) (h : t ≤ s) :
    S.Op s S t (S.tail R) (C * R^(t-s)) :=
  hw.op_mask (Real.rpow_nonneg hr.le _) (fun _ hi =>
    Real.rpow_le_rpow_of_nonpos hr (le_of_lt hi) (sub_nonpos.mpr h))

lemma WriteBd.op_cut (hw : S.WriteBd s C) (R : ℝ) :
    S.Op s S s (S.cut R) C := by
  rw [cut_mask, ← mul_one C]
  exact hw.op_mask zero_le_one (by simp)

lemma WriteBd.op_tail (hw : S.WriteBd s C) (R : ℝ) :
    S.Op s S s (S.tail R) C := by
  rw [← mul_one C]
  exact hw.op_mask zero_le_one (by simp)

variable (S)

lemma op_cut (s R : ℝ) : S.Op s S s (S.cut R) (S.cost s) :=
  (S.writeBd_cost s).op_cut R

lemma op_tail (s R : ℝ) : S.Op s S s (S.tail R) (S.cost s) :=
  (S.writeBd_cost s).op_tail R

lemma op_cut_up (hr : 0 ≤ R) (h : s ≤ t) :
    S.Op s S t (S.cut R) (S.cost t * R^(t-s)) :=
  (S.writeBd_cost t).op_cut_up hr h

lemma op_tail_down (hr : 0 < R) (h : t ≤ s) :
    S.Op s S t (S.tail R) (S.cost t * R^(t-s)) :=
  (S.writeBd_cost t).op_tail_down hr h

section
variable [S.Solid]

lemma solid_op_cut (s R : ℝ) : S.Op s S s (S.cut R) 1 :=
  (S.solid_writeBd s).op_cut R

lemma solid_op_tail (s R : ℝ) : S.Op s S s (S.tail R) 1 :=
  (S.solid_writeBd s).op_tail R

lemma solid_op_cut_up (hr : 0 ≤ R) (h : s ≤ t) :
    S.Op s S t (S.cut R) (R^(t-s)) := by
  simpa only [one_mul] using (S.solid_writeBd t).op_cut_up hr h

lemma solid_op_tail_down (hr : 0 < R) (h : t ≤ s) :
    S.Op s S t (S.tail R) (R^(t-s)) := by
  simpa only [one_mul] using (S.solid_writeBd t).op_tail_down hr h

end

variable {S}

lemma Has.cut (hx : S.Has s x) (R : ℝ) : S.Has s (S.cut R x) :=
  (S.op_cut s R).has hx

lemma Has.tail (hx : S.Has s x) (R : ℝ) : S.Has s (S.tail R x) :=
  (S.op_tail s R).has hx

lemma Reg.fast_cut (hx : S.Reg x) (R : ℝ) : S.Fast (S.cut R x) := by
  obtain ⟨s, hx⟩ := hx
  intro t
  rcases le_total t s with h|h
  · exact (hx.cut R).lower h
  rw [cut_mask]
  exact ((S.writeBd_cost t).op_mask (Real.rpow_nonneg (_root_.abs_nonneg R) (t-s))
    (fun i hi => Real.rpow_le_rpow (S.w_pos i).le (le_trans hi (le_abs_self R))
      (sub_nonneg.mpr h))).has hx

lemma Has.bar_mask (hx : S.Has s x) (p : Set S.Idx)
    (hp : ∀ i, S.flip i ∈ p ↔ i ∈ p) :
    S.bar (S.mask p x) = S.mask p (S.bar x) := by
  unfold mask
  rw [S.bar_write (indicator_mod hx p), read_bar]
  congr 1
  funext i
  by_cases hi : i ∈ p
  · simp [hi, (hp i).mpr hi]
  · simp [hi, mt (hp i).mp hi]

lemma Has.bar_cut (hx : S.Has s x) (R : ℝ) :
    S.bar (S.cut R x) = S.cut R (S.bar x) := by
  rw [cut_mask]
  exact hx.bar_mask _ (by simp [w_flip])

lemma Has.bar_tail (hx : S.Has s x) (R : ℝ) :
    S.bar (S.tail R x) = S.tail R (S.bar x) :=
  hx.bar_mask _ (by simp [w_flip])

/-- High cuts of a bounded family tend weakly to zero. -/
lemma tendsto_read_tail {ι : Type*} {l : Filter ι} {u : ι → E} {N : ι → ℝ}
    (hn : Tendsto N l atTop) (hb : ∀ᶠ j in l, S.Bd s (u j) r) (i : S.Idx) :
    Tendsto (fun j => S.read (S.tail (N j) (u j)) i) l (𝓝 0) := by
  obtain ⟨t, ht⟩ := exists_lt s
  have h : Tendsto (fun j => N j ^ (t-s)) l (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (sub_pos.mpr ht)
    rw [neg_sub] at this
    exact this.comp hn
  have h' : Tendsto (fun j => S.w i ^ (-t) * (S.cost t * N j ^ (t-s) * r)) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((h.const_mul (S.cost t)).mul_const r).const_mul (S.w i ^ (-t)))
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [hb, hn.eventually (eventually_gt_atTop 0)] with j hj hN
  exact ((S.op_tail_down hN ht.le).bd hj).coord_le i

lemma Has.tendsto_tail (hx : S.Has s x) :
    Tendsto (fun R => S.norm s (S.tail R x)) atTop (𝓝 0) := by
  let a R := {i | R < S.w i}.indicator (S.read x)
  let f R i := (S.w i ^ s * ‖a R i‖)^2
  have hi i : Tendsto (fun R => f R i) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (S.w i)] with R hr
    simp [f, a, not_lt.mpr hr]
  have hb R i : ‖f R i‖ ≤ (S.w i ^ s * ‖S.read x i‖)^2 := by
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h : R < S.w i
    · simp [a, h]
    · simpa [a, h] using sq_nonneg (S.w i ^ s * ‖S.read x i‖)
  have lim := tendsto_tsum_of_dominated_convergence (g := fun _ => 0)
    hx.summable hi (Eventually.of_forall hb)
  rw [tsum_zero] at lim
  have lim' := lim.sqrt.const_mul (S.cost s)
  rw [Real.sqrt_zero, mul_zero] at lim'
  refine squeeze_zero (fun _ => S.norm_nonneg ..) (fun R => ?_) lim'
  exact (S.bd_write (sq_of_summable (hx.summable.of_norm_bounded (hb R)))).norm_le

lemma Has.tendsto_cut (hx : S.Has s x) :
    Tendsto (fun R => S.norm s (S.cut R x - x)) atTop (𝓝 0) := by
  refine hx.tendsto_tail.congr fun R => ?_
  have e : S.cut R x - x = -S.tail R x := by
    rw [← neg_sub x, sub_eq_iff_eq_add'.mpr (hx.cut_add_tail R).symm]
  rw [e, (hx.tail R).norm_neg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
