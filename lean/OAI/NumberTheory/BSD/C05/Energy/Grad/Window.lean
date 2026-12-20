module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Mean
import OAI.NumberTheory.BSD.C05.Energy.PD
import OAI.NumberTheory.BSD.Prob.Energy.Window
import OAI.NumberTheory.BSD.Prob.Energy.Closed

/-!
# Closedness and windows

Closedness under grading etc.; regular flag transport along grading
maps with closed finite codomain.

For a closed matrix system and a request with PD test and finite energy,
there is a grading on which the energy at this request is unchanged,
hence the graded system is usable; and the optimizer is arbitrarily close
to the center. Likewise from one grading to a refinement. We also get an
aligned flag lifting the projection of the optimizer to the center.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable {L N : Type*} [RankLat L] [RankLat N]

namespace Degree

open Filter Topology

lemma closed_pi_iff (D : ∀ i, Degree (M i)) : (pi D).Closed ↔ ∀ i, (D i).Closed := by
  refine ⟨fun h i => ?_, closed_pi D⟩
  classical
  let f (x : M i) : LatPi M := WProd.mk (Function.update (fun _ => ⊥) i x)
  have hii x : f x i = x := Function.update_self ..
  have hij {j} (hj : j ≠ i) (x) : f x j = ⊥ := Function.update_of_ne hj ..
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine WProd.tendsto_iff.mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [hii]
      exact tendsto_id
    · simp only [hij hj]
      exact tendsto_const_nhds
  have eq : (D i).extd = (pi D).extd ∘ f := by
    funext x
    rw [Function.comp_apply, extd_pi, Finset.sum_eq_single i, hii]
    · intro j _ hj
      rw [hij hj, extd_eq _ (D j).reg_bot, d_bot, WithBot.coe_zero]
    · simp
  rw [closed_iff_usc, eq]
  exact h.usc.comp hf

lemma GradeMap.regular {D : Degree L} {E : Degree N} {f : L → N}
    (hf : D.GradeMap E f) (hc : E.Closed) (he : E.Finite) {x : F L} (hx : D.Regular x) :
    E.Regular (pushF f x) := by
  refine hc.regularUSC.regular_of_le he ?_ hx.int (hx.reg.mono fun _ => hf.layer_le)
  filter_upwards [hx.reg] with t ht
  rw [hf.toGrade.toPush.cut_pushF]
  exact hf.reg ht

end Degree

namespace Paints.MatrixDegree

variable {P : Paint} {D : MatrixDegree P L} {E : MatrixDegree P N} {g h : Grading L}

lemma closed_pi_iff (B : ∀ i, MatrixDegree P (M i)) :
    (pi B).Closed ↔ ∀ i, (B i).Closed := by
  constructor
  · intro h i
    refine closed_iff_view_pd.mpr fun X hX => ?_
    have hc := h.view hX
    rw [view_pi B hX.nonneg, Degree.closed_pi_iff] at hc
    exact hc i
  · intro h
    refine closed_iff_view_pd.mpr fun X hX => ?_
    rw [view_pi B hX.nonneg, Degree.closed_pi_iff]
    exact fun i => (h i).view hX

namespace Closed

variable (hc : D.Closed)
include hc

lemma interval {a b : L} [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) :
    (D.interval ha hb).Closed := by
  refine closed_iff_view_pd.mpr fun X hX => ?_
  rw [view_interval D hX.nonneg]
  exact (hc.view hX).interval ha hb

lemma cell (hg : D.GradingRegular g) (i) : (D.cell hg i).Closed :=
  hc.interval _ _

lemma graded (hg : D.GradingRegular g) : (D.graded hg).Closed :=
  (closed_pi_iff _).mpr (hc.cell hg)

lemma shift (s : P.Swatch) : (D.shift s).Closed := by
  refine closed_iff_view_pd.mpr fun X hX => ?_
  rw [view_shift D hX.nonneg]
  exact (hc.view hX).shift _

lemma center : D.center.Closed := hc.shift _

end Closed

open MeasureTheory in
private lemma regular_of_pd {x : F L} (h : ∀ X, P.PD X → (D.view X).Regular x) :
    D.Regular x := by
  refine ⟨(h 1 P.pd_one).reg, P.integrable_of_dot (fun X => ?_)⟩
  have hi Y (hY : P.PD Y) : Integrable (fun t => Y ⬝ₘ D.layer x t) := by
    simpa only [← D.layer_view hY.nonneg] using (h Y hY).int
  obtain ⟨c,hc,hc'⟩ := P.pd_one.le_smul X
  have hp := P.pd_one.add_nonneg (sub_nonneg.mpr hc')
  rw [← add_sub_assoc] at hp
  simpa only [← Paint.dot_sub_left, sub_sub_cancel] using
    (hi _ (P.pd_one.add (P.pd_one.smul hc))).sub' (hi _ hp)

lemma GradeMap.regular {f : L → N} (hf : D.GradeMap E f) (hc : E.Closed) (he : E.Finite)
    {x : F L} (hx : D.Regular x) :
    E.Regular (pushF f x) :=
  regular_of_pd fun X hX =>
    (hf.view X).regular (hc.view hX) (he hX.nonneg) (hx.view hX.nonneg)

/-! ## Window outputs -/

/-- A transport into a product, preserving energy at `q`, with
a near-solution lifting the central projection of the optimizer. -/
structure Window (D : MatrixDegree P L) (B : ∀ i, MatrixDegree P (M i))
    (φ : F L → F (LatPi M)) (q : Request P L) (ε : ℝ) (x : F L) : Prop where
  ok : D.OK q
  ok' : (pi B).OK (Request.map φ q)
  usable : (pi B).Usable
  energy : (pi B).energy (Request.map φ q) = D.energy q
  opt : (pi B).opt (Request.map φ q) = φ (D.opt q)
  central : φ x = LatPi.central (piMeans B (Request.map φ q))
  simple : D.Simple x
  near : D.energy q < D.obj q x + ε
  eval_eq (r) : (pi B).eval (Request.map φ r) (φ x) = D.eval r x
  pair_eq (y) : pair (φ y) (φ x) = pair y x

variable {ε : ℝ}

namespace Window

section
variable {B : ∀ i, MatrixDegree P (M i)} {φ : F L → F (LatPi M)} {q : Request P L}
  {x : F L}
variable (w : D.Window B φ q ε x)
include w

lemma eval (r) : D.eval r x = piCov B (Request.map φ r) (Request.map φ q) := by
  rw [← w.eval_eq, w.central, eval_means]

lemma size_sq : size x ^ 2 = piCov B (Request.map φ q) (Request.map φ q) := by
  rw [← pair_self, ← w.pair_eq, w.central, pair_means]

lemma obj : D.obj q x = piCov B (Request.map φ q) (Request.map φ q) / 2 := by
  rw [MatrixDegree.obj, w.eval, w.size_sq]
  ring

lemma residual_lt : piResidual B (Request.map φ q) < ε := by
  rw [piResidual, w.energy, ← w.obj]
  exact sub_lt_iff_lt_add'.mpr w.near

lemma dist_opt_sq : dist (D.opt q) x ^ 2 = 2 * piResidual B (Request.map φ q) := by
  rw [dist_sq_eq, w.ok.size_sq, w.size_sq, ← w.pair_eq, ← w.opt, w.central,
    pair_opt_central B w.ok', eval_means, piResidual, w.energy]
  ring

end

variable {r : g.Refinement h} {hg : D.GradingRegular g} {hh : D.GradingRegular h}
variable {q z : Request P g.Gr} {x : F g.Gr}
variable (w : (D.graded hg).Window (D.cell hh) r.gradeF q ε x)
include w

lemma pair_central (s) :
    pair x (LatPi.central s) = (D.graded hg).eval q (LatPi.central s) := by
  rw [pair_comm, ← w.pair_eq, pair_comm, w.central, D.pair_means_refine r hg]

lemma residual_test (hz : (D.graded hg).OK z) {t : ℝ} (ht : 0 ≤ t) :
    let gain a b :=
      piCov (D.cell hh) (Request.map r.gradeF a) (Request.map r.gradeF b) -
        piCov (D.cell hg) a b
    t * gain z q - t^2 * gain q q / 2 ≤ piResidual (D.cell hg) z := by
  dsimp only
  rw [← w.eval z, ← w.size_sq]
  exact piResidual_test _ hz q w.simple.regular w.pair_central ht

end Window

/-! ## Construction -/

private lemma window_of_bound
    {B : ∀ i, MatrixDegree P (M i)} {f : L → LatPi M}
    (hf : D.GradeMap (pi B) f)
    {q : Request P L} (hq : D.OK q) (hp : P.PD q.1)
    (hb : ((pi B).channel (Request.map (pushF f) q)).Bound (D.energy q))
    {x : F L} (hx : (D.channel q).Simple x)
    (hn : (D.channel q).energy < (D.channel q).obj x + ε)
    (hc : pushF f x = LatPi.central (piMeans B (Request.map (pushF f) q)))
    (he : D.Simple x → ∀ r,
      (pi B).eval (Request.map (pushF f) r) (pushF f x) = D.eval r x)
    (hy : ∀ y, pair (pushF f y) (pushF f x) = pair y x) :
    D.Window B (pushF f) q ε x := by
  have hok : (pi B).OK (Request.map (pushF f) q) :=
    ⟨Request.map_nonneg _ hq.nonneg,hb.finite⟩
  have hle := hb.energy_le
  rw [simple_channel] at hx
  rw [D.obj_channel hq.nonneg hx.regular] at hn
  exact ⟨hq, hok, hok.usable hp, le_antisymm hle (hf.energy_le hq.nonneg hok),
    hf.opt_eq hq.nonneg hok hle, hc, hx, hn, he hx, hy⟩

set_option backward.isDefEq.respectTransparency false in
theorem Closed.window (hc : D.Closed) {q : Request P L}
    (hq : D.OK q) (hp : P.PD q.1) (hε : 0 < ε) :
    ∃ (g : Grading L) (hg : D.GradingRegular g) (x : F L),
      g.Positive ∧ g.AlignedF x ∧ D.Window (D.cell hg) g.gradeF q ε x := by
  obtain ⟨g,w⟩ :=
    ((channel_closed_of_view (hc.view hp)).maximizer_probe hq.finite).exists_window hε
  have hg := (D.gradingRegular_channel q).mp w.regular
  refine ⟨g,hg,g.flag ((D.channel q).cellMean g),w.positive,g.alignedF_flag _,?_⟩
  refine window_of_bound (D.gradeMap_grade hg) hq hp ?_
    ((D.channel q).simple_flag w.regular w.anti) w.near_flag ?_
    (fun _ => D.eval_grade (g.alignedF_flag _))
    (fun y => g.pair_gradeF y (g.alignedF_flag _))
  · change ((D.graded hg).channel (Request.map g.gradeF q)).Bound _
    rw [D.channel_graded hg hq.nonneg, Degree.bound_iff]
    exact ⟨w.finite hq.finite, (w.energy_eq hq.finite).le⟩
  · have hm : piMeans (D.cell hg) (Request.map g.gradeF q) = (D.channel q).cellMean g :=
      funext fun i => by
        rw [piMeans_channel _ (Request.map_nonneg _ hq.nonneg),
          D.channel_cell hg hq.nonneg, Degree.mean_cell]
    exact (g.gradeF_flag w.anti).trans (congrArg LatPi.central hm.symm)

/-- The same window, refining from an existing grading.
No assumption of positive steps in the existing grading. -/
theorem window_refine (D : MatrixDegree P L) (hg : D.GradingRegular g)
    (hc : (D.graded hg).Closed) {q : Request P g.Gr}
    (hq : (D.graded hg).OK q) (hp : P.PD q.1) (hε : 0 < ε) :
    ∃ (h : Grading L) (hh : D.GradingRegular h) (r : g.Refinement h) (x : F g.Gr),
      h.Positive ∧ r.AlignedF x ∧ (D.graded hg).Window (D.cell hh) r.gradeF q ε x := by
  let A i := (D.cell hg i).channel (q.coord i)
  have hA : (D.graded hg).channel q = Degree.pi A :=
    channel_pi _ hq.nonneg
  have hf := hq.finite
  have hc' := channel_closed_of_view (hc.view hp)
  rw [hA,Degree.finite_pi] at hf
  rw [hA,Degree.closed_pi_iff] at hc'
  obtain ⟨δ,hδ,hδε⟩ := Degree.exists_small_errors g.I hε
  choose s hs using fun i => ((hc' i).maximizer_probe (hf i)).exists_window hδ
  let h := g.subdivide s
  have hh : D.GradingRegular h :=
    hg.subdivide (fun i =>
      ((D.cell hg i).gradingRegular_channel _).mp (hs i).regular)
  let r : g.Refinement h := g.refineSubdivide s
  let x := Degree.pieceMeans A s
  have ha : r.AlignedF x := Degree.alignedF_pieceMeans
  refine ⟨h,hh,r,x,g.positive_subdivide s (fun i => (hs i).positive),ha,?_⟩
  let Q := Request.map r.gradeF q
  have hQ : 0 ≤ Q := Request.map_nonneg _ hq.nonneg
  let B j := (D.cell hh j).channel (Q.coord j)
  have hB : Degree.IsSubdivision A s B := D.child_channel_refine r hg hh hq.nonneg
  refine window_of_bound (D.gradeMap_refine r hg hh) hq hp ?_ ?_ ?_ ?_
    (fun hx => D.eval_refine r hx.regular ha) (fun y => r.pair_gradeF y ha)
  · change ((pi _).channel Q).Bound _
    rw [channel_pi _ hQ, energy, hA]
    exact hB.bound hf (fun i => (hs i).toTightGrading)
  · rw [hA]
    exact Degree.simple_pieceMeans hs
  · rw [hA]
    exact Degree.near_pieceMeans hf hs hδε
  · change r.gradeF x = LatPi.central (piMeans (D.cell hh) Q)
    rw [funext (piMeans_channel _ hQ)]
    exact hB.gradeF_pieceMeans hs

end Paints.MatrixDegree
end OAI.NumberTheory.BSD
