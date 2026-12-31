module

import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Unit
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Low

/-!
# Suffix past a zero-charge unit has free sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section Fam Topology
open scoped ENNReal

variable {D : DivSys} {F : Fam D}
open Filter (Tendsto atTop)

structure Dot (a : F) (r : ℝ) : Prop where
  exact (w) : (F.ell w (F.scalar 0 ⊓ a) ⊥).toReal = vol w * r
  cut (p) : F.cut p a = a

namespace Dot
variable {a : F} {r : ℝ}
variable (h : Dot a r)
include h
variable [F.Sound] [BasicAPI]

open Filter (eventually_gt_atTop)

lemma rank : rk (F.gen a) = r := by
  have t := F.basic.tendsto_gen_width
    ((F.small_scalar 0).mono (inf_le_left (b:=a))) ⊥
  rw [gen_inf,F.basic.gen_scalar,top_inf_eq,gen_bot,gap,inf_bot_eq,rk_bot,sub_zero] at t
  apply tendsto_nhds_unique t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : Width)] with w e
  have v : 0 < vol w := mul_pos
    (lt_max_of_lt_left (zero_lt_one.trans_le (e false)))
    (lt_max_of_lt_left (zero_lt_one.trans_le (e true)))
  simp [h.exact, mul_comm, v.ne']

lemma rep : F.rep (F.gen a) = a := by
  let x := F.gen a
  have e : F.scalar 0 ⊓ F.rep x ≤ a := by
    apply F.reflect; intro w
    rw [← (F.ell w).trim_inf inf_le_left _]
    rw [inf_comm a]
    have u := (F.ell w).add (inf_le_inf_left (F.scalar 0) (F.le_rep_gen a)) bot_le
    have v := F.basic.ell_le_rk w (x:=F.scalar 0 ⊓ F.rep x) inf_le_left
    rw [gen_inf,F.basic.gen_scalar,top_inf_eq,(F.actual_gen a).eq,h.rank] at v
    have f (y z : F) := (((F.small_scalar 0).mono (inf_le_left (b:=y))).finite w z).ne
    apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right (f _ _)
    rw [← u,ENNReal.toReal_add (f _ _) (f _ _),h.exact] at v
    exact le_antisymm (by simpa using v) ENNReal.toReal_nonneg
  refine le_antisymm ?_ (F.le_rep_gen a)
  rw [← F.exhaust_inf (F.rep _)]
  refine iSup_le fun p => ?_
  have ep := (F.cut p).monotone e
  rw [map_inf,F.basic.cut_rep,h.cut,F.cut_scalar,add_zero,inf_comm] at ep
  exact ep

variable [AxisAPI]
lemma charge (i) : F.free.charge i (F.gen a) = 0 := by
  apply tendsto_nhds_unique (F.ax.charge_limit F.free i (F.actual_gen a))
  rw [h.rep, val_free, h.rank]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with u n
  have z : (F.band i u (F.scalar 0 ⊓ a) ⊥).toReal = r*u := by
    apply tendsto_nhds_unique (F.basic.tendsto_band i u ((F.small_scalar 0).mono inf_le_left) ⊥)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v p
    rw [h.exact, vol_wp,max_eq_left n,max_eq_left p.le]
    field_simp
  rw [← z, ← EReal.coe_ennreal_toReal (F.basic.band_finite i u
    ((F.small_scalar 0).mono inf_le_left) _).ne]
  simp

lemma good : F.Good (F.gen a) := ⟨F.actual_gen a,fun i => by rw [h.charge]; exact WithBot.zero_ne_bot⟩

lemma regular : F.Regular (F.gen a) := by
  intro i
  let D := F.free.axis i
  have upper (x) : D x ≤ 0 := by
    have e : F.free ≤ F.line 0 := by rw [line_zero]
    simpa using F.ax.axis_upper e i x
  have c : D (F.gen a) = 0 := le_antisymm (upper _) <|
    (h.charge i).ge.trans (F.ax.charge_le_axis F.free i (F.actual_gen a))
  have mk {x y} (l : x ≤ y) (hx : D x = 0) (hy : D y = 0) :
      (D.slice' l).hn.L2 := by
    have e (z) : D.slice' l z = D z.val := by rw [D.slice'_apply (by simp [hx]) (by simp [hy]),hx,sub_zero]
    have n : (D.slice' l).Neutral := ⟨fun z => (e z).trans_le (upper _),(e _).trans hy⟩
    rw [(D.slice' l).hn_eq_zero_iff.mpr n]
    exact Score.bounded_zero.l2
  refine ⟨?_,mk _ D.bot c,mk _ c ?_⟩
  · change D _ ≠ ⊥; simp [c]
  · rw [← D.coe_total,F.ax.axis_total,F.ax.charges_free]; rfl

lemma sealed (p : D.pr) : F.bd (F.scalar p ⊔ a) = F.scalar p ⊔ a := by
  suffices c : F.bd (F.scalar 0 ⊔ a) = F.scalar 0 ⊔ a by
    apply_fun (F.cut p) at c
    rwa [F.basic.cut_bd,map_sup,h.cut,F.cut_scalar, add_zero] at c
  refine le_antisymm (F.reflect fun w => ?_) (F.le_bd _)
  let P : Joint.Page (F.gen a) ⊤ := ⟨F.free,le_top,h.good,F.ax.good_top⟩
  have low (i) : P.Low i := by
    intro z _
    change (F.free.charge i z.val).toReal - (F.free.charge i (F.gen a)).toReal ≤ 0
    rw [h.charge, EReal.toReal_zero,sub_zero]
    exact EReal.toReal_nonpos (Model.charge_free_le ..)
  have bound := (low false).vol_bound (low _) w
  have fin := (low false).finite w
  have eqn : P.hilb w = F.ell w (F.bd (F.scalar 0 ⊔ a)) a := by
    change F.free.hilb _ _ _ = _
    rw [Model.hilb,Model.sect,val_free,h.rep,rep_top,top_inf_eq]
  rw [eqn,F.basic.rk_top,h.rank] at bound
  rw [eqn] at fin
  have decomp := (F.ell w).add (F.le_bd (F.scalar 0 ⊔ a)) le_sup_right
  have j : F.ell w (F.scalar 0 ⊔ a) a + F.ell w (F.scalar 0 ⊓ a) ⊥ =
      ENNReal.ofReal (vol w) := by
    rw [Gap.sup,← Gap.inf,Gap.add _ inf_le_left bot_le,F.free_rank]
  rw [← decomp, ENNReal.add_lt_top] at fin
  apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right fin.1.ne
  rw [← decomp,ENNReal.toReal_add fin.1.ne fin.2.ne] at bound
  apply_fun ENNReal.toReal at j
  rw [ENNReal.toReal_add fin.2.ne (((F.small_scalar 0).mono inf_le_left).finite _ _).ne,
    h.exact,ENNReal.toReal_ofReal (vol_nonneg _)] at j
  exact le_antisymm (by linarith only [bound,j]) ENNReal.toReal_nonneg

end Dot

variable [F.Sound] [BasicAPI] [AxisAPI]

theorem Dot.meet {a : F} {r : ℝ} (h : Dot a r)
    (k : ∀ d, F.bd (F.scalar d ⊔ a) = F.scalar d ⊔ a) (d e : D) :
    F.scalar (d ⊔ e) ⊔ a = (F.scalar d ⊔ a) ⊓ (F.scalar e ⊔ a) := by
  have u (b) : (twist b (F.line 0)).sect (F.gen a) ⊤ = F.scalar (-b) ⊔ a := by
    rw [Model.sect,F.basic.twist_line,val_line,h.rep,rep_top,top_inf_eq,k,add_zero]
  have kos := F.ax.koszul (-d) (-e) (F.line 0) (F.gen a) ⊤
  rw [u,u,u,neg_neg,neg_neg,neg_inf,neg_neg,neg_neg] at kos
  exact kos.symm

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
