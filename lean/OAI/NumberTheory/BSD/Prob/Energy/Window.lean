module

import OAI.NumberTheory.BSD.Prob.Degree.Deriv
public import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineFlag
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Energy.Graph
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}
variable {g : Grading L} {ε : ℝ}

lemma obj_flag_le {s : g.I → ℝ} (hs : Antitone s) :
    D.obj (g.flag s) ≤ (∑ i, total (g.Cell i) * D.cellMean g i ^ 2) / 2 := by
  rw [obj, spread, g.spread_flag D.d_bot hs, g.size_flag_sq hs,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← D.cellMean_mul_total]
  cash only [mul_nonneg (total_nonneg (g.Cell i)) (sq_nonneg (s i-D.cellMean g i))]

/-- A vertex allowed in a slope window. -/
def WindowVertex (x : L) :=
  x = ⊥ ∨ x = ⊤ ∨ ∃ t : ℝ, DifferentiableAt ℝ D.call t ∧ D.Opt t x

variable {D}

lemma WindowVertex.reg (hx : D.WindowVertex x) : D.reg x := by
  rcases hx with rfl|rfl|⟨_,_,ht⟩
  · exact D.reg_bot
  · exact D.reg_top
  · exact ht.reg

lemma WindowVertex.tight (hx : D.WindowVertex x) (h : D.Finite) :
    D.d x = pair D.probe (indic x) := by
  rcases hx with rfl|rfl|⟨_,_,ht⟩
  · rw [indic, ind_bot, D.d_bot]; simp
  · rw [indic, ind_top, pair_anchor, one_mul, h.supports.len_eq]
  · exact h.tight_of_opt ht

lemma Opt.strict_lt_of_ne {t : ℝ} (hx : D.Opt t x) (hd : DifferentiableAt ℝ D.call t)
    {y : L} (hy : D.reg y) (hne : y ≠ x) :
    D.d y - t * len y < D.d x - t * len x := by
  rw [hx.eq]
  exact lt_of_not_ge fun h => hne ((Opt.of_ge hy h).unique hx hd)

lemma strictAnti_cellMean (hp : g.Positive)
    (hv : ∀ x, g.Vertex x → D.WindowVertex x) :
    StrictAnti (D.cellMean g) := by
  let : LocallyFiniteOrder g.I := Fintype.toLocallyFiniteOrder
  refine (strictAnti_iff_forall_covBy _).mpr fun i j hij => ?_
  have e := g.hi_eq_lo hij
  rcases hv _ (g.vertex_hi i) with hb|ht|⟨t,hd,ho⟩
  · exact ((bot_le.trans_lt (hp i)).ne' hb).elim
  · rw [e] at ht
    exact (((hp j).trans_le le_top).ne ht).elim
  apply lt_trans (b := t)
  · rw [← mul_lt_mul_iff_left₀ (hp.total_pos j), D.cellMean_mul_total, total_Icc]
    rw [e] at ho
    cash only [ho.strict_lt_of_ne hd (hv _ (g.vertex_hi j)).reg (hp j).ne']
  · rw [← mul_lt_mul_iff_left₀ (hp.total_pos i), D.cellMean_mul_total, total_Icc]
    cash only [ho.strict_lt_of_ne hd (hv _ (g.vertex_lo i)).reg (hp i).ne]

lemma tightGrading_of_windowVertex (h : D.Finite)
    (hv : ∀ x, g.Vertex x → D.WindowVertex x) :
    D.TightGrading g where
  regular i := ⟨(hv _ (g.vertex_lo i)).reg, (hv _ (g.vertex_hi i)).reg⟩
  lo i := (hv _ (g.vertex_lo i)).tight h
  hi i := (hv _ (g.vertex_hi i)).tight h

lemma Maximizer.exists_window_good (h : D.Maximizer P) (hε : 0 < ε)
    (good : L → Prop) (hb : good ⊥) (ht : good ⊤)
    (hk : ∀ᵐ t ∂volume, good (cut P t)) :
    ∃ g : Grading L, D.Window g ε ∧
      ∀ x, g.Vertex x → D.WindowVertex x ∧ good x := by
  have hd : ∀ᵐ t ∂volume, DifferentiableAt ℝ D.call t :=
    D.countable_not_differentiableAt_call.measure_zero _
  obtain ⟨Q,hq,hgood,hP,hspread⟩ := approx_layers
    (fun _ : Unit => D.d) (fun _ => D.d_bot) (fun _ => h.regular.int)
    (fun x => D.WindowVertex x ∧ good x)
    ⟨.inl rfl,hb⟩ ⟨.inr (.inl rfl),ht⟩ (by
      filter_upwards [hk,hd,h.opt_ae] with t ht hd ho
      exact ⟨.inr (.inr ⟨t,hd,ho⟩),ht⟩)
  have he : Tendsto (fun n => D.obj (Q n)) atTop (𝓝 D.energy) := by
    rw [← h.obj_eq]
    exact (hspread ()).sub
      (((continuous_size.continuousAt.tendsto.comp hP).pow 2).div_const 2)
  obtain ⟨n,hn⟩ := (he.eventually_const_lt (sub_lt_self _ hε)).exists
  obtain ⟨g,hpos,hvert,s,hs,heq⟩ := (hq n).exists_grading
  have ha (x) (hx : g.Vertex x) : D.WindowVertex x ∧ good x := by
    obtain ⟨t,rfl⟩ := (hvert x).mp hx
    exact hgood _ _
  have hv (x) (hx : g.Vertex x) := (ha x hx).1
  rw [← heq] at hn
  exact ⟨g, { toTightGrading := tightGrading_of_windowVertex h.finite hv
              positive := hpos
              anti := (strictAnti_cellMean hpos hv).antitone
              near := sub_lt_iff_lt_add.mp (hn.trans_le (D.obj_flag_le hs)) },ha⟩

lemma Maximizer.exists_window (h : D.Maximizer P) (hε : 0 < ε) :
    ∃ g : Grading L, D.Window g ε := by
  obtain ⟨g,hg,_⟩ := h.exists_window_good hε (fun _ => True) trivial trivial
    (.of_forall fun _ => trivial)
  exact ⟨g,hg⟩

end OAI.NumberTheory.BSD.Degree
