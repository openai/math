module

public import OAI.NumberTheory.Langlands.CForm
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.CallPair

/-!
# Interpreting `EBT.action` on d₁-completed forms

Displacement on a finite d₁ component. Pass call characterization by
pointwise limit and a uniform tail estimate by any one approximant.
Invert the calls. No integrability of second moments required.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open Filter Topology _root_.MeasureTheory Set
open scoped ENNReal

namespace EBT

open Probability.Langlands

variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X]

def transCall (x y : X) (t : ℝ) := (egap y (eshift x t)).toReal

structure TransLaw (x y : X) (μ : Measure ℝ) : Prop where
  fin : IsFiniteMeasure μ
  norm : μ.real univ = mass X
  first : Integrable id μ
  call : callPayoff μ = transCall x y
  mirror : callPayoff (μ.map Neg.neg) = transCall y x

theorem transCall_cell {o : X} (x y : Cell o) (t : ℝ) :
    transCall x.val y.val t = gap y (shift x t) := (Cell.gap_eq y (shift x t)).symm

theorem transCall_ne {x y : X} (h : edist x y ≠ ∞) (t : ℝ) :
    egap y (eshift x t) ≠ ∞ := by
  rw [edist_eq] at h
  refine ((egap_triangle _ x _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp (lt_top_iff_ne_top.mpr h)).2, ?_⟩)).ne
  exact egap_finite (same_eshift _ t).2

section
variable {x y o : X}
variable {a b : ℕ → Cell o}
variable (h : edist x y ≠ ∞)
variable (ha : Tendsto (fun n => (a n).val) atTop (𝓝 x))
variable (hb : Tendsto (fun n => (b n).val) atTop (𝓝 y))

include h ha hb

private theorem at_call (t : ℝ) :
    Tendsto (fun n => gap (b n) (shift (a n) t)) atTop (𝓝 (transCall x y t)) := by
  simp_rw [← transCall_cell, transCall]
  have c : Continuous (fun p : X × X => egap p.2 (eshift p.1 t)) := by fun_prop
  exact (ENNReal.tendsto_toReal (transCall_ne h t)).comp
    ((c.tendsto _).comp (ha.prodMk_nhds hb))

omit h in
private theorem at_tail :
    Tendsto (transCall x y) atTop (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun _ hh => .of_forall fun _ => hh.trans_le ENNReal.toReal_nonneg, ?_⟩
  intro ε hε
  have d : 0 < ε / 2 := half_pos hε
  have z : Tendsto (fun n => egap y (b n).val + egap (a n).val x) atTop (𝓝 0) := by
    have c : Continuous (fun p : X × X => egap y p.2 + egap p.1 x) := by fun_prop
    simpa [Function.comp_def] using ((c.tendsto (x, y)).comp (ha.prodMk_nhds hb))
  obtain ⟨n, hn⟩ := (z.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr d))).exists
  filter_upwards [(tendsto_callPayoff_atTop (integrable_displacement (a n) (b n))).eventually
    (gt_mem_nhds d)] with t ht
  have ht' : egap (b n).val (eshift (a n).val t) < ENNReal.ofReal (ε/2) := by
    change callPayoff _ _ < _ at ht
    rw [callPayoff_displacement] at ht
    rw [← Cell.val_shift, Cell.egap_val]
    exact (ENNReal.ofReal_lt_ofReal_iff d).mpr ht
  unfold transCall
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  calc
    _ ≤ egap y (eshift x t) := ENNReal.ofReal_toReal_le
    _ ≤ egap y (b n).val +
        (egap (b n).val (eshift (a n).val t) + egap (eshift (a n).val t) (eshift x t)) :=
      (egap_triangle ..).trans (add_le_add le_rfl (egap_triangle ..))
    _ < ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by
      rw [egap_eshift, add_comm (egap (b n).val _), ← add_assoc]
      exact ENNReal.add_lt_add hn ht'
    _ = _ := by rw [← ENNReal.ofReal_add d.le d.le, add_halves]

theorem transLaw_of_cell : ∃ μ, TransLaw x y μ := by
  have al := at_call h ha hb
  have bl := at_call (by rwa [edist_comm]) hb ha
  have c : ConvexOn ℝ univ (transCall x y) := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ u v hu hv e
    refine le_of_tendsto_of_tendsto' (al _) (((al s).const_smul u).add ((al t).const_smul v)) ?_
    exact fun n => (convexOn_gap_shift (a n) (b n)).2 (mem_univ s) (mem_univ t) hu hv e
  let r := transCall x y 0 - transCall y x 0
  have flip (t) : transCall x y t - transCall y x (-t) = r - (mass X:ℝ) * t := by
    refine tendsto_nhds_unique_of_eventuallyEq ((al t).sub (bl (-t)))
      (((al 0).sub (bl 0)).sub_const _) (.of_forall fun n => ?_)
    dsimp
    rw [shift_zero, shift_zero, ← gap_shift_left, Cell.gap_sub_gap,
      Cell.gap_sub_gap, rk_shift, Cell.mass_cell]
    ring
  have u : Tendsto (fun t => transCall x y t + (mass X:ℝ) * t) atBot (𝓝 r) := by
    rw [← add_zero r]
    refine (((at_tail hb ha).comp tendsto_neg_atBot_atTop).const_add r).congr
      (fun t => ?_)
    dsimp
    linarith [flip t]
  obtain ⟨μ, fin, m, i, e, k⟩ := exists_callPayoff c (at_tail ha hb) u
  refine ⟨μ, fin, m, i, k, ?_⟩
  funext t
  have g := callPayoff_sub_reflect i (-t)
  have f := flip (-t)
  rw [k, m, e, neg_neg] at g
  rw [neg_neg] at f
  linarith
end

theorem TransLaw.unique {x y : X} {μ ν}
    (h : TransLaw x y μ) (g : TransLaw x y ν) : μ = ν :=
  have := h.fin
  have := g.fin
  measure_ext_of_callPayoff h.first g.first (congrFun (h.call.trans g.call.symm))

theorem TransLaw.action_eq {x y : X} {μ} (h : TransLaw x y μ) (f : edist x y ≠ ∞) :
    action x y = ∫⁻ t, ENNReal.ofReal (t^2) ∂μ := by
  have p {x y : X} {ν : Measure ℝ} [IsFiniteMeasure ν] (f : edist x y ≠ ∞)
      (i : Integrable id ν) (e : callPayoff ν = transCall x y) :
      2 * cost y x = ∫⁻ t, ENNReal.ofReal (max t 0 ^ 2) ∂ν := by
    rw [cost, ← restrict_Ioi_eq_restrict_Ici]
    simpa only [e, transCall, ENNReal.ofReal_toReal (transCall_ne f _), sub_zero]
      using lintegral_callPayoff i 0
  have := h.fin
  rw [action, mul_add, p f h.first h.call, p (by rwa [edist_comm])
    (integrable_id_map_neg h.first) h.mirror,
    lintegral_map (by fun_prop) measurable_neg, ← lintegral_add_left (by fun_prop)]
  apply lintegral_congr
  intro t
  rcases le_total 0 t with l | l
  · simp [max_eq_left l, max_eq_right (neg_nonpos.mpr l)]
  · simp [max_eq_right l, max_eq_left (neg_nonneg.mpr l)]

end EBT

namespace CForm
universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P : FG C}
open LForm EBT

theorem transLaw {L : LForm P} {x y : CForm P} (h : edist x (Finish.mk L) ≠ ∞)
    (k : edist y (Finish.mk L) ≠ ∞) :
    edist x y ≠ ∞ ∧ ∃ μ, TransLaw x y μ := by
  have e : edist x y ≠ ∞ :=
    ((edist_triangle _ (Finish.mk L) _).trans_lt (by
      rw [edist_comm _ y, ENNReal.add_lt_top]
      exact ⟨lt_top_iff_ne_top.mpr h, lt_top_iff_ne_top.mpr k⟩)).ne
  have seq (z : CForm P) (l : edist z (Finish.mk L) ≠ ∞) :
      ∃ a : ℕ → L.Cell, Tendsto (fun n => (a n).val) atTop (𝓝 z) := by
    obtain ⟨g,hg,lim⟩ := mem_closure_iff_seq_limit.mp (L.chart.dense_put z l)
    choose f hf using hg
    refine ⟨fun n => L.chart.embed (f n), lim.congr (fun n => (hf n).symm)⟩
  obtain ⟨a,ha⟩ := seq x h
  obtain ⟨b,hb⟩ := seq y k
  exact ⟨e, transLaw_of_cell e ha hb⟩

end CForm

end OAI.NumberTheory.Langlands
