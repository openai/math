module

public import OAI.NumberTheory.Langlands.Charts.Volume.Minimize
public import OAI.ArithmeticGeometry.Langlands.PreCompletion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
## Metric of a safe score

By tail control any safe score yields a BT lattice on each row (after quotienting).
We also give an explicit formula `du` for its distance.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

open Set MeasureTheory Filter Topology

private theorem exp_integrable :
    IntegrableOn (fun r : ℝ => Real.exp (-(r/2))) (Ici 0) := by
  simp_rw [show ∀ r : ℝ, -(r/2) = (-1/2) * r by intro; ring]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by norm_num) 0)

variable {s : V.Score}

theorem Valid.anti_dg (hs : Valid s) (x y : V.Term A) :
    Antitone (fun r => dg s x (sh y r)) :=
  fun _ _ h => hs.dg_anti x (sh_mono le_rfl h)

theorem Safe.integrable_dg (hs : Safe s) (hT : V.Tails) (x y : V.Term A) :
    IntegrableOn (fun r => dg s x (sh y r)) (Ici 0) := by
  obtain ⟨c, hc⟩ := tail_dg hT x y
  refine (exp_integrable.integrable.const_mul c).mono'
    (hs.anti_dg x y).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  rw [Real.norm_of_nonneg (hs.dg_nonneg ..)]
  exact hc _ hs r hr

def area (s : V.Score) (x y : V.Term A) : ℝ :=
  ∫ r in Ici 0, dg s x (sh y r)

def du (s : V.Score) (x y : V.Term A) : ℝ :=
  Real.sqrt (2 * (area s y x + area s x y))

theorem Valid.area_nonneg (hs : Valid s) (x y : V.Term A) : 0 ≤ area s x y :=
  integral_nonneg (fun _ => hs.dg_nonneg ..)

theorem Valid.du_sq (hs : Valid s) (x y : V.Term A) :
    du s x y ^ 2 = 2 * (area s y x + area s x y) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (add_nonneg (hs.area_nonneg ..) (hs.area_nonneg ..)))

structure Good (s : V.Score) : Prop extends Safe s where
  tails : V.Tails

namespace Good

variable (hs : Good s)
include hs

def bt (A : Row C) : PreBT (V.Term A) where
  rk := .ofFn (s A) hs.mono hs.modular
  sh := sh
  sh_zero := sh_zero
  sh_sh := sh_sh
  sh_mono := sh_mono
  rk_sh := hs.on_sh
  integrable_gap x y := by
    simpa only [hs.dg_inf] using! hs.integrable_dg hs.tails y x

abbrev q := (hs.bt A).q

theorem rk_q (x : V.Term A) : rk (hs.q x) = s _ x := rfl

theorem gap_q (x y : V.Term A) : Langlands.gap (hs.q x) (hs.q y) = dg s x y :=
  (hs.dg_inf x y).symm

theorem q_sh (x : V.Term A) (t : ℝ) : hs.q (sh x t) = BT.shift (hs.q x) t := rfl

theorem dist_q (x y : V.Term A) : dist (hs.q x) (hs.q y) = du s x y := by
  simp only [dist_eq_d₂, d₂, du, area, ← hs.q_sh, hs.gap_q]

theorem q_le_q (x y : V.Term A) : hs.q x ≤ hs.q y ↔ dg s x y = 0 := by
  rw [← gap_q hs, gap_eq_zero]

theorem continuous_dg (x y : V.Term A) : Continuous (fun t => dg s x (sh y t)) := by
  simp only [← hs.gap_q, hs.q_sh]
  exact BTMetric.continuous_gap.comp
    (continuous_const.prodMk (BTMetric.continuous_shift.comp
      (continuous_const.prodMk continuous_id')))

theorem du_triangle (x y z : V.Term A) : du s x z ≤ du s x y + du s y z := by
  simp only [← hs.dist_q]
  exact dist_triangle ..

theorem dg_le_du (x y : V.Term A) : dg s x y ≤ du s x y := by
  simpa [hs.gap_q, hs.dist_q] using BTMetric.gap_le_dist (hs.q x) (hs.q y)

end Good

/-- Rational samples suffice for convergence of the area. -/
private theorem area_tendsto {u : ℕ → V.Score} (hs : Good s) (hu : ∀ n, Safe (u n))
    (x y : V.Term A)
    (ht : ∀ q : ℚ, Tendsto (fun n => dg (u n) x (sh y q)) atTop (𝓝 (dg s x (sh y q)))) :
    Tendsto (fun n => area (u n) x y) atTop (𝓝 (area s x y)) := by
  obtain ⟨c, hc⟩ := tail_dg hs.tails x y
  apply tendsto_integral_of_dominated_convergence (fun r => c * Real.exp (-(r/2)))
  · intro n
    exact ((hu n).anti_dg x y).measurable.aestronglyMeasurable
  · exact exp_integrable.integrable.const_mul c
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_of_nonneg ((hu n).dg_nonneg ..)]
    exact hc _ (hu n) r hr
  · filter_upwards with r
    rw [tendsto_order]
    have h := (hs.continuous_dg x y).continuousAt (x := r)
    constructor
    · intro a ha
      obtain ⟨_, _, ⟨l, r'⟩, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h (Ioi_mem_nhds ha))
      obtain ⟨q, ql, qu⟩ := exists_rat_btwn r'
      have k : a < dg s x (sh y q) := h' ⟨l.trans ql, qu⟩
      filter_upwards [(ht q).eventually_const_lt k] with n hn
      exact hn.trans_le ((hu n).anti_dg _ _ ql.le)
    · intro a ha
      obtain ⟨_, _, ⟨l, r'⟩, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h (Iio_mem_nhds ha))
      obtain ⟨q, ql, qu⟩ := exists_rat_btwn l
      have k : dg s x (sh y q) < a := h' ⟨ql, qu.trans r'⟩
      filter_upwards [(ht q).eventually_lt_const k] with n hn
      exact lt_of_le_of_lt ((hu n).anti_dg _ _ qu.le) hn

/-- Approximation of any one distance. -/
theorem exists_seq_du (hT : V.Tails) (hs : s ∈ closure V.catalysts) (x y : V.Term A) :
    ∃ u : ℕ → V.Score, (∀ n, u n ∈ V.catalysts) ∧
      Tendsto (fun n => du (u n) x y) atTop (𝓝 (du s x y)) := by
  let f (s : V.Score) (q : ℚ) := (dg s x (sh y q), dg s y (sh x q))
  have hf : Continuous f := by unfold f dg; fun_prop
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    (image_closure_subset_closure_image hf ⟨s, hs, rfl⟩)
  choose u hu e using hv
  rw [← show (fun n => f (u n)) = v from funext e] at ht
  replace ht := tendsto_pi_nhds.mp ht
  have h : Good s := ⟨safe_closure hs, hT⟩
  have k n := catalysts_safe (hu n)
  have hx (q : ℚ) := (ht q).fst_nhds
  have hy (q : ℚ) := (ht q).snd_nhds
  have ha := area_tendsto h k x y hx
  have hb := area_tendsto h k y x hy
  exact ⟨u, hu, ((hb.add ha).const_mul 2).sqrt⟩

/-! ### Distances with fixed factors -/

theorem dg_inc (x : V.Term A) (y z : V.Term B) :
    dg (inc x s) y z = dg s (tensor x y) (tensor x z) := by
  rw [dg, inc, inc, tensor_sup, sub_sub_sub_cancel_right, dg]

theorem area_inc (x : V.Term A) (y z : V.Term B) :
    area (inc x s) y z = area s (tensor x y) (tensor x z) := by
  simp only [area, dg_inc, sh_tensor_right]

theorem du_inc (x : V.Term A) (y z : V.Term B) :
    du (inc x s) y z = du s (tensor x y) (tensor x z) := by
  simp only [du, area_inc]

namespace Valid
variable (hs : Valid s)
include hs

theorem du_tensor_left (a : H A) (y z : V.Term B) :
    du s (tensor (V.chart a) y) (tensor (V.chart a) z) = du s y z := by
  rw [← du_inc, hs.inc_chart]

theorem dg_act (e : A.Iso B) (x y : V.Term A) :
    dg s (act e x) (act e y) = dg s x y := by
  rw [dg, ← act_sup, hs.on_act, hs.on_act, dg]

theorem du_act (e : A.Iso B) (x y : V.Term A) :
    du s (act e x) (act e y) = du s x y := by
  simp only [du, area, sh_act, hs.dg_act]

theorem du_tensor_right (x y : V.Term A) (b : H B) :
    du s (tensor x (V.chart b)) (tensor y (V.chart b)) = du s x y := by
  rw [← chart_central, ← chart_central b y, hs.du_act, hs.du_tensor_left]

end Valid

theorem du_nonneg (s : V.Score) (x y : V.Term A) : 0 ≤ du s x y := Real.sqrt_nonneg _

theorem du_comm (s : V.Score) (x y : V.Term A) : du s x y = du s y x := by
  simp only [du, add_comm]

theorem good_first (hT : V.Tails) : Good V.first := ⟨V.safe_first, hT⟩

theorem du_first_le (hT : V.Tails) (hs : s ∈ V.catalysts) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A : Row C} (a b : H A),
      du V.first (V.chart a) (V.chart b) ≤ du s (V.chart a) (V.chart b) + c := by
  obtain ⟨D, x, rfl⟩ := hs
  have h := good_first hT
  let o := V.chart (H.origin D)
  refine ⟨du V.first o x + du V.first x o, add_nonneg (du_nonneg ..) (du_nonneg ..), ?_⟩
  intro A a b
  rw [du_inc, ← h.du_tensor_left (H.origin D) (V.chart a)]
  have i := h.du_triangle (tensor o (V.chart a)) (tensor x (V.chart a)) (tensor o (V.chart b))
  have j := h.du_triangle (tensor x (V.chart a)) (tensor x (V.chart b)) (tensor o (V.chart b))
  rw [h.du_tensor_right] at i j
  linarith

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Realizing the tensor score

To obtain a full LMS after quotienting, we need commutation of ordered products
up to zero gap. We prove this first-variable grading induction. The one-sided
compatibility of a flipped product with grading suffices, as strict inequalities
are excluded by rank.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

variable {s : V.Score}

namespace Good

variable (hs : Good s)

theorem q_mono : Monotone (hs.q (A := A)) := (hs.bt A).q_monotone

theorem q_act_le (e : A.Iso B) {x y : V.Term A} (h : hs.q x ≤ hs.q y) :
    hs.q (act e x) ≤ hs.q (act e y) := by
  rwa [q_le_q, hs.dg_act, ← hs.q_le_q]

theorem q_proj_le (h : A.Same B) {x y : V.Term h.sum} (k : hs.q x ≤ hs.q y) :
    hs.q (proj (.fst h) x) ≤ hs.q (proj (.fst h) y) := by
  have d := hs.dg_proj h x y
  rw [(hs.q_le_q ..).mp k, mul_zero] at d
  exact (hs.q_le_q ..).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right d A.dim_pos) (hs.dg_nonneg ..))

theorem q_res_le (h : A.Same B) {x y : V.Term h.sum} (k : hs.q x ≤ hs.q y) :
    hs.q (res h x) ≤ hs.q (res h y) := by
  have d := hs.dg_res h x y
  rw [(hs.q_le_q ..).mp k, mul_zero] at d
  exact (hs.q_le_q ..).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right d B.dim_pos) (hs.dg_nonneg ..))

private theorem agree {F : Base C} (S : V.Action F)
    (g : ∀ {A : Row C}, V.Term A → V.Term (F.row A))
    (maps : ∀ {A B : Row C} {x : V.Term A} {y : V.Term B} {f}, Maps x f y →
      Maps (g x) (F.map f) (g y))
    (rk_eq : ∀ {A : Row C} (x : V.Term A), s _ (g x) = s _ (S.run x))
    (base : ∀ {A : Row C} (a : H A), g (V.chart a) = S.run (V.chart a))
    (x : V.Term A) :
    hs.q (g x) = hs.q (S.run x) := by
  induction x using grade_induction with
  | base a => rw [base]
  | grade h x ih =>
    constructor
    · symm
      apply eq_of_le_of_rk_ge _ (rk_eq _).le
      rw [S.run_fst]
      exact (hs.q_proj_le _ (hs.q_act_le _ ih.ge)).trans
        (hs.q_mono (F.fst_le g maps h x))
    · apply eq_of_le_of_rk_ge _ (rk_eq _).ge
      rw [S.run_res]
      exact (hs.q_mono (F.res_le g maps h x)).trans (hs.q_res_le _ (hs.q_act_le _ ih.le))

theorem q_comm (add : Additive s) (x : V.Term A) (y : V.Term B) :
    hs.q (act (.mulComm ..) (tensor x y)) = hs.q (tensor y x) := by
  refine agree hs (left y) (flip y) (fun w => flip_maps y w) ?_
    (fun a => chart_central a y) x
  intro D z
  change s _ (flip y z) = s _ (tensor y z)
  rw [flip, hs.on_act, add, add, add_comm]

def preLMS (hs : Good s) (add : Additive s) : PreLMS C where
  Pt := V.Term
  val := hs.bt
  rk_zero := hs.on_zero
  act := act
  sum := block
  mul := tensor
  act_refl := act_refl
  act_trans := act_trans
  act_zero := act_zero
  act_sum := act_sum
  act_sumAssoc := act_sumAssoc
  act_sumComm := act_sumComm
  sum_zero_zero := block_zero_zero
  act_mul := act_mul
  act_mulAssoc := act_mulAssoc
  act_mulComm := hs.q_comm add
  act_oneMul := act_oneMul
  act_mulOne := act_mulOne
  act_sumMul := act_sumMul
  act_mulSum h x y z := act_mulSum x h y z
  mul_zero_zero := tensor_zero_zero
  rk_act := hs.on_act
  act_shift e x t := (sh_act e x t).symm
  act_mono := act_mono
  rk_sum := hs.on_block
  sum_shift h x y t := (sh_block h x y t).symm
  sum_sup := block_sup
  rk_mul x y := add x y
  shift_mul := sh_tensor_left
  mul_mono := tensor_mono
  mul_sup_right := tensor_sup
  sum_interval := block_interval
  inf_shear := inf_shear

end Good

/-- A realization of the term system: one side of recovery. -/
structure Output (V : H.Volume) where
  S : LMS C
  score : V.Score
  approx : score ∈ closure V.catalysts
  ev {A : Row C} : V.Term A → S A
  dense (A : Row C) : DenseRange (ev (A := A))
  rk_ev {A : Row C} (x : V.Term A) : rk (ev x) = score _ x
  dist_ev {A : Row C} (x y : V.Term A) : dist (ev x) (ev y) = du score x y
  ev_zero (A : Row C) : ev (0 : V.Term A) = 0
  ev_sup {A : Row C} (x y : V.Term A) : ev (x ⊔ y) = ev x ⊔ ev y
  ev_inf {A : Row C} (x y : V.Term A) : ev (x ⊓ y) = ev x ⊓ ev y
  ev_sh {A : Row C} (x : V.Term A) (t : ℝ) : ev (sh x t) = BT.shift (ev x) t
  ev_act {A B : Row C} (e : A.Iso B) (x) : ev (act e x) = S.act e (ev x)
  ev_block {A B : Row C} (h : A.Same B) (x y) : ev (block h x y) = S.sum h (ev x) (ev y)
  ev_tensor {A B : Row C} (x : V.Term A) (y : V.Term B) :
    ev (tensor x y) = S.mul (ev x) (ev y)

theorem exists_output [LMS.CompletionTheory.{u}] (hT : V.Tails) :
    Nonempty V.Output := by
  obtain ⟨s, hs, add⟩ := exists_additive hT
  have h : Good s := ⟨safe_closure hs, hT⟩
  obtain ⟨K⟩ := (h.preLMS add).exists_completion
  exact ⟨{
    S := K.space
    score := s
    approx := hs
    ev := K.send
    dense := K.dense
    rk_ev := K.rk_send
    dist_ev x y := (K.dist_send x y).trans (h.dist_q ..)
    ev_zero := K.send_zero
    ev_sup := K.send_sup
    ev_inf := K.send_inf
    ev_sh := K.send_sh
    ev_act := K.send_act
    ev_block := K.send_sum
    ev_tensor := K.send_mul
  }⟩

namespace Output

variable (o : V.Output)

theorem safe : Safe o.score := safe_closure o.approx

theorem gap_ev (x y : V.Term A) : Langlands.gap (o.ev x) (o.ev y) = dg o.score x y := by
  rw [o.safe.dg_inf, Langlands.gap, ← o.ev_inf, o.rk_ev, o.rk_ev]

/-- Chart points. -/
def pt (x : H A) := o.ev (V.chart x)

theorem pt_origin (A : Row C) : o.pt (H.origin A) = 0 := o.ev_zero A
theorem pt_shift (x : H A) (t : ℝ) :
    o.pt (H.shift x t) = BT.shift (o.pt x) t := by
  rw [pt, ← sh_chart, o.ev_sh, pt]
theorem pt_act (e : A.Iso B) (x : H A) :
    o.pt (H.act e x) = o.S.act e (o.pt x) := by
  rw [pt, chart_act, o.ev_act, pt]
theorem pt_sum (h : A.Same B) (x : H A) (y : H B) :
    o.pt (H.sum h x y) = o.S.sum h (o.pt x) (o.pt y) := by
  rw [pt, chart_sum, o.ev_block, pt, pt]
theorem pt_mul (x : H A) (y : H B) :
    o.pt (H.mul x y) = o.S.mul (o.pt x) (o.pt y) := by
  rw [pt, chart_mul, o.ev_tensor, pt, pt]

theorem rk_pt (x : H A) : rk (o.pt x) = V.v x (.refl A) :=
  (o.rk_ev _).trans (o.safe.on_chart x)

theorem gap_pt (x y : H A) : Langlands.gap (o.pt x) (o.pt y) ≤ V.gap x y :=
  (o.gap_ev ..).le.trans (o.safe.dg_chart x y)

theorem dist_pt (x y : H A) :
    dist (o.pt x) (o.pt y) = du o.score (V.chart x) (V.chart y) := o.dist_ev ..

end Output

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Quadrilateral inequality for chart products
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

/-- The quadrilateral inequality for BT metrics (consequence of CAT(0) completion). -/
class Quad : Prop where
  quad {L : Type u} [Lattice L] [Ranked L] [BT L] [MetricSpace L] [BTMetric L] (a b c d : L) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist a d ^ 2 + dist c b ^ 2 + dist c d ^ 2

/-- Distance of charts. -/
def cd (s : V.Score) (x y : H A) : ℝ := du s (V.chart x) (V.chart y)

theorem Good.quad [Quad.{u}] {s : V.Score} (hs : Good s) (x y : H A) :
    cd s (H.mul x x) (H.mul y y) ^ 2 + cd s (H.mul x y) (H.mul y x) ^ 2 ≤
      4 * cd s x y ^ 2 := by
  simp only [cd, chart_mul, ← hs.dist_q]
  apply (Quad.quad ..).trans
  simp only [hs.dist_q, hs.du_tensor_right, hs.du_tensor_left, du_comm s (V.chart y)]
  linarith

end OAI.NumberTheory.Langlands.Charts.Volume
