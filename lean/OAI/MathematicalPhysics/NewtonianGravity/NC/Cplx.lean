module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.At
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.Lagrange

/-!
# Complex continuation

Univariate extrapolation from a short interval lets us jump inside an analytic disk.
This proves both closure of NC under complexification and qualitative propagation
of NC evaluation throughout a connected analytic domain.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter Metric
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]

instance : Coord (Cplx X) := Coord.ofEquiv Cplx.equivProd

omit [Coord X] in
private theorem equivProd_pair (z : Cplx X) :
    Cplx.equivProd z = (z.re, z.im) := rfl

private theorem rr_cplx {z : α → Cplx X} :
    RunsR m C z ↔ RunsR m C (fun a => ((z a).re, (z a).im)) := by
  simp only [← equivProd_pair]
  exact runsR_ofEquiv (x := z) (X := X × X) Cplx.equivProd

private theorem at_cplx {y : Y} {z : Y → Cplx X} :
    NCAt z y ↔ NCAt (fun a => ((z a).re, (z a).im)) y := by
  simp only [← equivProd_pair]
  exact ncAt_ofEquiv (f := z) (X := X × X) Cplx.equivProd

namespace RunsR

variable {u v : α → X} {z : α → Cplx X}

@[nc] theorem cplx_mk (hu : RunsR m C u) (hv : RunsR m C v) :
    RunsR m C (fun a => Cplx.mk (u a) (v a)) :=
  rr_cplx.mpr (hu.pair hv)

@[nc] theorem cplx_ofReal (hu : RunsR m C u) :
    RunsR m C (fun a => Cplx.ofReal (u a)) :=
  hu.cplx_mk zero

@[nc] theorem cplx_re (hz : RunsR m C z) :
    RunsR m C (fun a => (z a).re) :=
  (rr_cplx.mp hz).fst

@[nc] theorem cplx_im (hz : RunsR m C z) :
    RunsR m C (fun a => (z a).im) :=
  (rr_cplx.mp hz).snd

@[nc] theorem cplx_realEquiv {w : α → Cplx ℝ} (hw : RunsR m C w) :
    RunsR m C (fun a => Cplx.realEquiv (w a)) :=
  hw.cplx_re.complex_mk hw.cplx_im

@[nc] theorem cplx_realEquiv_symm {w : α → ℂ} (hw : RunsR m C w) :
    RunsR m C (fun a => Cplx.realEquiv.symm (w a)) :=
  hw.re.cplx_mk hw.im

end RunsR

namespace NCAt

variable {y : Y} {u v : Y → X} {z : Y → Cplx X}

@[nc] theorem cplx_mk (hu : NCAt u y) (hv : NCAt v y) :
    NCAt (fun a => Cplx.mk (u a) (v a)) y :=
  at_cplx.mpr (hu.pair hv)

@[nc] theorem cplx_ofReal (hu : NCAt u y) :
    NCAt (fun a => Cplx.ofReal (u a)) y :=
  hu.cplx_mk zero

@[nc] theorem cplx_re (hz : NCAt z y) :
    NCAt (fun a => (z a).re) y :=
  (at_cplx.mp hz).fst

@[nc] theorem cplx_im (hz : NCAt z y) :
    NCAt (fun a => (z a).im) y :=
  (at_cplx.mp hz).snd

@[nc] theorem cplx_realEquiv {w : Y → Cplx ℝ} (hw : NCAt w y) :
    NCAt (fun a => Cplx.realEquiv (w a)) y :=
  hw.cplx_re.complex_mk hw.cplx_im

@[nc] theorem cplx_realEquiv_symm {w : Y → ℂ} (hw : NCAt w y) :
    NCAt (fun a => Cplx.realEquiv.symm (w a)) y :=
  hw.re.cplx_mk hw.im

end NCAt

@[nc] theorem RunsR.cplx_ofRealL :
    RunsR m C (fun _ => (Cplx.ofRealL : X →L[ℝ] Cplx X)) :=
  .clm fun _ hu => hu.cplx_ofReal

@[nc] theorem RunsR.cplx_reL :
    RunsR m C (fun _ => (Cplx.reL : Cplx X →L[ℝ] X)) :=
  .clm fun _ hu => hu.cplx_re

@[nc] theorem RunsR.cplx_imL :
    RunsR m C (fun _ => (Cplx.imL : Cplx X →L[ℝ] X)) :=
  .clm fun _ hu => hu.cplx_im

instance : NCComplex (Cplx X) where
  smul := by
    intro _ _ _ h _
    exact ((h.fst.re.smul h.snd.cplx_re).sub (h.fst.im.smul h.snd.cplx_im)).cplx_mk
      ((h.fst.re.smul h.snd.cplx_im).add (h.fst.im.smul h.snd.cplx_re))

/-! ### Lagrange error bound

On reducing the sample count by one, we can factor out the displacement
from that node and replace the function by its dslope.
-/

section

open Finset

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F} {v : ℕ → ℂ} {M : ℝ}

private def weight (v : ℕ → ℂ) (n : ℕ) (z : ℂ) (i : ℕ) :=
  ∏ j ∈ range n, if j = i then 1 else (v i - v j)⁻¹ * (z - v j)

open Polynomial in
private theorem sum_weight (hv : Function.Injective v) (n : ℕ) (z : ℂ) :
    ∑ i ∈ range (n + 1), weight v (n + 1) z i = 1 := by
  have hs : (range (n + 1)).Nonempty := ⟨n, mem_range.mpr (Nat.lt_succ_self _)⟩
  rw [← eval_one (x := z), ← Lagrange.sum_basis hv.injOn hs, eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [weight, ← mul_prod_erase _ _ hi, ite_eq_left rfl, one_mul, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.mp hj).1, Lagrange.basisDivisor, eval_mul,
    eval_sub, eval_X, eval_C, eval_C]

private def residual (v : ℕ → ℂ) (n : ℕ) (z : ℂ) (f : ℂ → F) :=
  f z - ∑ i ∈ range n, weight v n z i • f (v i)

private theorem residual_succ (hv : Function.Injective v) (n : ℕ) (z : ℂ) :
    residual v (n + 1) z f = (z - v n) • residual v n z (dslope f (v n)) := by
  unfold residual
  rw [smul_sub, sub_smul_dslope, sub_sub, sub_right_inj, ← sub_eq_iff_eq_add']
  conv => lhs; rhs; rw [← one_smul ℂ (f (v n)), ← sum_weight hv n z, sum_smul]
  simp only [← sum_sub_distrib, ← smul_sub]
  rw [sum_range_succ, sub_self, smul_zero, add_zero, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sub_smul_dslope, smul_smul, smul_smul]
  congr 1
  have hne := (mem_range.mp hi).ne
  unfold weight
  rw [prod_range_succ, ite_eq_right hne.symm, mul_assoc, mul_right_comm (v i - v n)⁻¹,
    inv_mul_cancel₀ (sub_ne_zero.mpr (hv.ne hne)), one_mul, mul_comm]

variable [CompleteSpace F]

private theorem unit_ball {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ ball (0 : ℂ) 9 := by
  rw [mem_ball, dist_zero_right]; exact hz.trans_lt (by norm_num)

private theorem dslope_bound (hf : HolBound 9 f 0 M) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    HolBound 9 (dslope f t) 0 (2 * M / 8) := by
  have ht' := unit_ball ht
  have hd := hf.analytic.differentiableOn
  constructor
  · exact ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ht')).mpr hd).analyticOnNhd
      isOpen_ball
  have hs : ball t 8 ⊆ ball 0 9 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hdist (z) (hz : z ∈ ball (0 : ℂ) 9) : dist (f z) (f t) ≤ 2 * M := by
    rw [two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add (hf.bound _ hz) (hf.bound _ ht'))
  intro z hz
  by_cases hz' : dist z t < 8
  · exact Complex.norm_dslope_le_div_of_mapsTo_ball (hd.mono hs)
      (fun _ hw => mem_closedBall.mpr (hdist _ (hs hw))) (mem_ball.mpr hz')
  · rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 8)]
    apply (mul_le_mul_of_nonneg_right (not_lt.mp hz') (norm_nonneg _)).trans
    rw [dist_eq_norm, ← norm_smul, sub_smul_dslope, ← dist_eq_norm]
    exact hdist z hz

private theorem residual_bound (hv : Function.Injective v)
    (hf : HolBound 9 f 0 M) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (n : ℕ) (ht : ∀ i < n, ‖v i‖ ≤ 1) :
    ‖residual v n z f‖ ≤ M * (1 / 2) ^ n := by
  induction n generalizing f M with
  | zero => simpa [residual] using hf.bound z (unit_ball hz)
  | succ n ih =>
    rw [residual_succ hv, norm_smul]
    have hn := ht n (Nat.lt_succ_self _)
    apply (mul_le_mul _ (ih (dslope_bound hf hn) (fun i hi => ht i (Nat.lt_succ_of_lt hi)))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    · rw [pow_succ]; exact le_of_eq (by ring)
    · calc
        _ ≤ 1 + 1 := (norm_sub_le ..).trans (add_le_add hz hn)
        _ = 2 := by norm_num

end

/-! ### Jumping from a short interval -/

private theorem weight_runs {n i : α → ℕ} {z : α → ℂ} {δ : α → ℝ}
    (hn : Runs m C n) (hp : C.Poly n) (hi : Runs m C i) (hz : RunsR m C z)
    (hδ : RunsQ m C δ) :
    RunsR m C (fun a => weight (fun k => (k * δ a : ℝ)) (n a) (z a) (i a)) := by
  unfold weight
  apply RunsR.prod_range hn hp
  intro β D p e j hj _
  apply RunsR.ite (hj.up.eq (hi.lift e)) .one
  have hti := (RunsQ.natCast (hi.lift e)).mul (hδ.lift e)
  have htj := (RunsQ.natCast hj.up).mul (hδ.lift e)
  refine RunsR.mul ?_ ((hz.lift e).sub htj.runsR.ofReal)
  simpa only [Complex.ofReal_inv, Complex.ofReal_sub] using
    (hti.sub htj).inv.runsR.ofReal

private theorem base_runs (k : ℕ) : Runs m C (fun a => (C.n a + 2) ^ k) :=
  (Runs.n.add (.const 2)).pow (.const k) (.const _)

private theorem eps_runs (k : ℕ) : RunsQ m C (C.eps k) :=
  ((RunsQ.ofNat 2).pow (base_runs k) (.base k)).inv

/-- Extrapolation in one complex variable from a (possibly tiny) real interval. -/
theorem RunsR.extrapolate [NormedSpace ℂ Y] [NCComplex Y]
    {f : α → ℂ → Y} {r M : α → ℝ}
    (hf : RunsROn m C (fun a (t : ℝ) => f a t) (fun a => Set.Icc 0 (r a)))
    (ha : ∀ᶠ a in C.l, HolBound 9 (f a) 0 (M a))
    (hM : Moderate C M) (hr : Guarded C r)
    {z : α → ℂ} (hz : RunsR m C z) (he : ∀ᶠ a in C.l, ‖z a‖ ≤ 1) :
    RunsR m C (fun a => f a (z a)) := by
  apply of_approx
  intro k
  obtain ⟨j, hj⟩ := hM.guard k
  let n a := (C.n a + 2) ^ j
  have hn : Runs m C n := base_runs j
  have hp : C.Poly n := .base j
  -- Equally spaced dyadic nodes
  obtain ⟨l, hl⟩ := hr
  obtain ⟨s, hs⟩ := (Moderate.natCast hn.small).guard l
  let t a (i : ℕ) := i * C.eps s a
  let v a i : ℂ := t a i
  have ht : ∀ᶠ a in C.l, ∀ i < n a, t a i ∈ Set.Icc 0 (r a) ∧ ‖v a i‖ ≤ 1 := by
    filter_upwards [hl, hs] with a hl hs i hi
    have h0 : 0 ≤ t a i := mul_nonneg (Nat.cast_nonneg _) (C.eps_pos ..).le
    have h1 : t a i ≤ C.eps l a :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (C.eps_pos ..).le).trans hs
    exact ⟨⟨h0, h1.trans hl⟩, by
      simpa [v, abs_of_nonneg h0] using h1.trans (C.eps_le_one ..)⟩
  refine ⟨fun a => ∑ i ∈ Finset.range (n a), weight (v a) (n a) (z a) i • f a (v a i), ?_, ?_⟩
  · apply sum_range hn hp
    intro β D p e i hi hil
    have hδ := (eps_runs (C := C) (m := m) s).lift e
    exact (weight_runs (hn.lift e) (e.poly hp) hi.up (hz.lift e) hδ).csmul
      (hf e ((real_natCast hi.up).mul hδ.runsR) (by
        filter_upwards [e.tendsto.eventually ht, hil] with b hb hi using (hb _ hi).1))
  · have := Coord.finiteDimensional Y
    have := FiniteDimensional.complete ℝ Y
    filter_upwards [ht, hj, he, ha] with a ht hj he ha
    have hv : Function.Injective (v a) := fun i i' h =>
      Nat.cast_injective (mul_right_cancel₀ (C.eps_pos s a).ne' (Complex.ofReal_injective h))
    rw [dist_eq_norm]
    apply (residual_bound hv ha he (n a) (fun i hi => (ht i hi).2)).trans
    rw [one_div, inv_pow]
    exact hj

/-! ### Evaluation on complex lines -/

private theorem line_mem {K E : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {x y v : E} {r : ℝ} (hy : dist y x < r / 16) (hv : ‖v‖ < r / 16)
    {t : K} (ht : ‖t‖ ≤ 9) :
    y + t • v ∈ ball x r := by
  apply mem_ball.mpr
  apply (dist_triangle _ y _).trans_lt
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg v), norm_nonneg v]

private theorem line_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x y v : E} {r M : ℝ}
    (hf : HolBound r f x M) (hy : dist y x < r / 16) (hv : ‖v‖ < r / 16) :
    HolBound 9 (fun t : ℂ => f (y + t • v)) 0 M := by
  have hm : Set.MapsTo (fun t : ℂ => y + t • v) (ball 0 9) (ball x r) := by
    intro t ht; rw [mem_ball, dist_zero_right] at ht
    exact line_mem hy hv ht.le
  exact ⟨hf.analytic.comp (fun _ _ =>
    analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)) hm,
    fun _ ht => hf.bound _ (hm ht)⟩

open Cplx

theorem RunsROn.extend {f : α → X → Y} {x : α → X} {r M : α → ℝ}
    (hf : RunsROn m C f (fun a => Metric.ball (x a) (r a)))
    (ha : ∀ᶠ a in C.l, ABound (r a) (f a) (x a) (M a)) (hM : Moderate C M) :
    RunsROn m C (fun a => Cplx.extend (f a))
      (fun a => Metric.ball (Cplx.ofReal (x a)) (r a / 16)) := by
  intro β D p e z hz hm
  have hparts : ∀ᶠ b in D.l, dist (z b).re (x (p b)) < r (p b) / 16 ∧
      ‖(z b).im‖ < r (p b) / 16 := by
    filter_upwards [hm] with b hb
    rw [mem_ball, dist_eq_norm] at hb
    rw [dist_eq_norm]
    exact ⟨(norm_re_le _).trans_lt hb, by simpa using (norm_im_le _).trans_lt hb⟩
  refine (RunsR.extrapolate
    (f := fun b t => Cplx.extend (f (p b)) (ofReal (z b).re + t • ofReal (z b).im))
    ?_ ?_ (hM.lift e) (.const zero_lt_one) .I
    (Eventually.of_forall fun _ => Complex.norm_I.le)).congr
      (Eventually.of_forall fun _ => congrArg _ (mk_eq _ _))
  · intro γ D' q e' t ht htm
    simp only [Complex.coe_smul, ← ofReal_smul, ← ofReal_add, extend_ofReal]
    have hz' := hz.lift e'
    refine (hf (e.trans e') (hz'.cplx_re.add (ht.smul hz'.cplx_im)) ?_).cplx_ofReal
    filter_upwards [e'.tendsto.eventually hparts, htm] with c hp hc
    refine line_mem hp.1 hp.2 ?_
    rw [Real.norm_of_nonneg hc.1]
    exact hc.2.trans (by norm_num)
  · filter_upwards [e.tendsto.eventually ha, hparts] with b hb hp
    apply line_bound hb
    · rw [dist_eq_norm, ← ofReal_sub, norm_ofReal, ← dist_eq_norm]; exact hp.1
    · rw [norm_ofReal]; exact hp.2

theorem NCAt.extend {f : X → Y} {x : X} (hf : NCAt f x) :
    NCAt (Cplx.extend f) (Cplx.ofReal x) := by
  have := Coord.finiteDimensional Y
  have := FiniteDimensional.complete ℝ Y
  obtain ⟨r, hr, M, _, ha⟩ := exists_aBound hf.analyticAt
  obtain ⟨s, hs, hn⟩ := hf.nc
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨(HolBound.analytic ha _ (mem_ball_self hr)).restrictScalars,
    ball (Cplx.ofReal x) (min r r' / 16), ball_mem_nhds _ (by positivity), ?_⟩
  intro α C z hz he
  have h : RunsROn .nc C (fun _ => f) (fun _ => ball x (min r r')) :=
    fun _ _ _ _ _ hw => hn.mono ((ball_subset_ball (min_le_right ..)).trans hsub) hw
  exact (h.extend (Eventually.of_forall fun _ => ha.shrink (min_le_left ..)) (.const M)).apply
    hz he

variable {f : X → Y} {x : X} {s : Set X}

private theorem ncAt_closed [NormedSpace ℂ X] [NormedSpace ℂ Y]
    [NCComplex X] [NCComplex Y]
    (ha : AnalyticAt ℂ f x) (hx : x ∈ closure {y | NCAt f y}) :
    NCAt f x := by
  have := Coord.finiteDimensional Y
  have := FiniteDimensional.complete ℝ Y
  obtain ⟨M, hM⟩ := exists_gt ‖f x‖
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.norm.eventually (ge_mem_nhds hM)))
  have h : HolBound r f x M := ⟨fun _ hz => (hs hz).1, fun _ hz => (hs hz).2⟩
  have hr' : 0 < r / 16 := by positivity
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x hr')
  obtain ⟨y, ⟨hy, hy'⟩, hc⟩ := mem_closure_iff_nhds.mp (dense_ncConst X w) _
    (inter_mem (isOpen_ball.mem_nhds hw) (NCAt.eventually hw'))
  obtain ⟨s, hs, hn⟩ := NCAt.nc hy'
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ha.restrictScalars, ball y (r / 16), isOpen_ball.mem_nhds (mem_ball'.mpr hy), ?_⟩
  intro α C z hz he
  have hv : ∀ᶠ a in C.l, ‖z a - y‖ < r / 16 := by simpa only [mem_ball, dist_eq_norm] using he
  have hline : RunsROn .nc C (fun a (t : ℝ) => f (y + (t : ℂ) • (z a - y)))
      (fun _ => Set.Icc 0 (ρ / (r / 16))) := by
    intro β D p e t ht htm
    refine hn ((hc D).add (ht.ofReal.csmul ((hz.lift e).sub (hc D)))) ?_
    filter_upwards [e.tendsto.eventually hv, htm] with b hb htb
    apply hsub
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg htb.1]
    exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos htb.2 hb (norm_nonneg _)
      (div_pos hρ hr')).trans_eq (div_mul_cancel₀ _ hr'.ne')
  simpa using RunsR.extrapolate (f := fun a t => f (y + t • (z a - y))) hline
    (hv.mono fun _ hb => line_bound h hy hb) (.const M) (.const (div_pos hρ hr'))
    .one (Eventually.of_forall fun _ => norm_one.le)

/-- Propagation throughout a connected holomorphic region (also follows from
the real result below). -/
theorem NCAt.propagate_hol [NormedSpace ℂ X] [NormedSpace ℂ Y]
    [NCComplex X] [NCComplex Y] (hf : NCAt f x)
    (ha : AnalyticOnNhd ℂ f s) (hs : IsPreconnected s) (hx : x ∈ s) :
    ∀ z ∈ s, NCAt f z := by
  let t := {y | NCAt f y}
  have ht : IsOpen t := isOpen_iff_mem_nhds.mpr (fun _ hy => NCAt.eventually hy)
  have hsub : s ⊆ t ∪ (closure t)ᶜ := by
    intro y hy
    by_cases h : y ∈ closure t
    · exact Or.inl (ncAt_closed (ha y hy) h)
    · exact Or.inr h
  intro z hz
  rcases hsub hz with h | h
  · exact h
  obtain ⟨w, _, hw, hw'⟩ := hs _ _ ht isClosed_closure.isOpen_compl hsub
    ⟨x, hx, hf⟩ ⟨z, hz, h⟩
  exact (hw' (subset_closure hw)).elim

/-- Propagation throughout a connected real analytic region. -/
theorem NCAt.propagate (hf : NCAt f x)
    (ha : AnalyticOnNhd ℝ f s) (hs : IsPreconnected s) (hx : x ∈ s) :
    ∀ z ∈ s, NCAt f z := by
  have := Coord.finiteDimensional Y
  have := FiniteDimensional.complete ℝ Y
  have ht : AnalyticOnNhd ℂ (Cplx.extend f) (Cplx.ofReal '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, hr, _, _, h⟩ := exists_aBound (ha y hy)
    exact HolBound.analytic h _ (mem_ball_self hr)
  intro z hz
  have h := hf.extend.propagate_hol ht (hs.image _ ofRealL.continuous.continuousOn)
    ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  simpa using (h.fun_comp (id (x := z)).cplx_ofReal).cplx_re

end OAI.MathematicalPhysics.NewtonianGravity.NC
