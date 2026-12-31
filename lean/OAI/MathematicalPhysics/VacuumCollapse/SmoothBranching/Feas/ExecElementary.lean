module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD

/-!
# Elementary computable functions

We integrate for arctangent and log. Invert the former on a
short fixed interval to get sine and cosine (argument reduction
first); invert the latter to get exponential (use closure to allow
negligibly small outputs). These are all small-space, even when e.g.
the trigonometric argument is very large (but still moderate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

variable {x y a b : Var ℝ}
open _root_.Set

/-! ## A simple inverse theorem -/
private theorem mean {a b x y : ℝ} (f g : ℝ → ℝ)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ t ∈ Icc a b, g t * (y - x) = f y - f x := by
  have aux {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (lt : x < y) :
      ∃ t ∈ Icc a b, g t * (y - x) = f y - f x := by
    have sub := Icc_subset_Icc hx.1 hy.2
    have sub' : Ioo x y ⊆ Icc a b := Ioo_subset_Icc_self.trans sub
    obtain ⟨t, m, e⟩ := exists_hasDerivAt_eq_slope f g lt
      (fun z hz => (h z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => h z (sub' hz))
    exact ⟨t, sub' m, (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e⟩
  rcases lt_trichotomy x y with l | rfl | l
  · exact aux hx hy l
  · exact ⟨x, hx, by simp⟩
  · obtain ⟨t, m, e⟩ := aux hy hx l
    exact ⟨t, m, by linarith⟩

/-- Invert on an interval with moderate, separated derivative. -/
theorem Comp.of_image
    (ca : Comp P W a) (cb : Comp P W b)
    (f g : Var (ℝ → ℝ))
    (diff : Here W (∀ t ∈ Icc a b, HasDerivAt f (g t) t))
    (size : ∀ [Point], Active W → ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → g t ≐[P.poly] 1)
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, Comp P U t →
      Here U (t ∈ Icc a b) → Comp P U (f t))
    (mem : Here W (x ∈ Icc a b)) (image : Comp P W (f x)) :
    Comp P W x := by
  refine ca.root_Icc cb mem (fun t => f t - f x) ?_
    (fun _ r t c m => (sample r t c m).sub (image.mono r))
  intro _ w y my
  have : Ev (∃ t ∈ Icc a b, g t * (y - x) = f y - f x) :=
    filter_all _ => mean f g ¡(diff.ev w) ¡(mem.ev w) ¡my
  obtain ⟨t, h⟩ := ev_exists.mp this
  constructor <;> intro d <;> ugrow [d, h.right, size w t h.left]

/-- Compute a primitive at the second endpoint by integration. -/
theorem Comp.by_integrating
    (ca : Comp P W a) (cb : Comp P W b) (f g : Var (ℝ → ℝ))
    (diff : Here W (∀ t ∈ uIcc a b, HasDerivAt f (g t) t))
    (cont : Here W (ContinuousOn g (uIcc a b)))
    (stable : ∀ [Point], Active W → StableOn P.poly g (uIcc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, Comp P U t →
      Here U (t ∈ uIcc a b) → Comp P U (g t))
    (start : Comp P W (f a)) :
    Comp P W (f b) := by
  refine ((ca.intervalIntegral cb g (here_all (¿cont).intervalIntegrable)
    stable sample).add start).congr ?_
  exact here_all (eq_sub_iff_add_eq.mp
    (intervalIntegral.integral_eq_sub_of_hasDerivAt ¿diff (¿cont).intervalIntegrable))

private theorem middle {B : Budget} {a b t : Hy ℝ} (ha : a ≲[B] 1) (hb : b ≲[B] 1)
    (h : Ev (t ∈ uIcc a b)) : t ≲[B] 1 := by
  have : Ev (|t| ≤ |a| + |b|) := filter_all _ => by
    rcases mem_uIcc.mp ¡h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      exact abs_le.mpr (by constructor <;>
        linarith [le_abs_self a, le_abs_self b, neg_le_abs a, neg_le_abs b])
  ugrow [this, ha, hb]

private theorem near_inv {B : Budget} {x y : Hy ℝ} (sx : 1 ≲[B] x) (sy : 1 ≲[B] y)
    (d : x - y ≺[B] 1) : x⁻¹ - y⁻¹ ≺[B] 1 := by
  have nx : Ev (x ≠ 0) := by ugrow [sx]
  have ny : Ev (y ≠ 0) := by ugrow [sy]
  have : Ev (x⁻¹ - y⁻¹ = -(x - y) / (x * y)) :=
    filter_all _ => by field_simp [¡nx, ¡ny]; ring
  ugrow [this, d, sx, sy]

/-! ## Logarithms and exponentials -/

theorem Comp.log (cx : Comp P W x)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] x) :
    Comp P W (Real.log x) := by
  have pos : Here W (0 < |x|) := .of fun w => by ugrow [sep w]
  have ne : Here W (∀ t ∈ uIcc 1 |x|, t ≠ 0) :=
    here_all fun t m => ((lt_min one_pos ¿pos).trans_le m.1).ne'
  have mid [Point] (w : Active W) (t : Hy ℝ) (m : Ev (t ∈ uIcc 1 |x|)) :
      1 ≲[P.poly] t := by
    rcases ev_or.mp (m.mono mem_uIcc.mp) with h | h
    · ugrow [h.left]
    · ugrow [h.left, sep w]
  refine (by_integrating one cx.abs Real.log (·⁻¹)
    (here_all fun t m => Real.hasDerivAt_log ((¿ne) t m))
    (here_all continuousOn_id.inv₀ ¿ne) ?_
    (fun _ r t c m => c.inv fun w => mid (w.up r) t (m.ev w))
    (zero.congr (here_all Real.log_one.symm))).congr (here_all Real.log_abs _)
  intro _ w y my z mz d
  simp only [Real.norm_eq_abs] at d ⊢
  have := near_inv (mid w y my) (mid w z mz) (by ugrow [d])
  ugrow [this]

theorem Comp.exp (cx : Comp P W x)
    (modest : ∀ [Point], Active W → Real.exp x ≲[P.poly] 1) :
    Comp P W (Real.exp x) := by
  obtain ⟨n, sn, bound⟩ : Modest P W (Real.exp x) := modest_iff.mpr modest
  refine closed_real fun m sm => ?_
  let a : Var ℝ := P.step m
  let b : Var ℝ := a ⊔ (P.base : ℝ) ^ n
  have ca : Comp P W a := .step sm
  have cb : Comp P W b := ca.max (.base_pow sn)
  have pos : Here W (0 < a) := here_all ¡(P.step_pos m)
  have sep [Point] : 1 ≲[P.poly] a := (P.same_step sm).2
  have size [Point] (w : Active W) (t : Hy ℝ) (m : Ev (t ∈ Icc a b)) : t ≐[P.poly] 1 := by
    ugrow [sep, pos.ev w, m.left, m.right, cb.bound w]
  refine ⟨a ⊔ Real.exp x, ca.of_image cb Real.log (·⁻¹)
    (here_all fun t ht => Real.hasDerivAt_log ((¿pos).trans_le ht.1).ne')
    (fun w t mt => by ugrow [size w t mt])
    (fun _ r t c mt => c.log fun w => (size (w.up r) t (mt.ev w)).2)
    (here_all ⟨le_max_left _ _, max_le_max le_rfl ((le_abs_self _).trans ¿bound)⟩)
    (((ca.log fun _ => sep).max cx).congr ?_), ?_⟩
  · exact here_all by
      dsimp only
      conv => rhs; rw [← Real.exp_log ¿pos, ← Real.exp_monotone.map_max, Real.log_exp]
  · intro _ w
    have : Ev (|Real.exp x - (a ⊔ Real.exp x)| ≤ a) :=
      filter_all _ => by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
        exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left (¡(pos.ev w)).le))
    change _ ≲ a
    ugrow [this]

theorem Comp.rpow (cx : Comp P W x) (cy : Comp P W y)
    (pos : Here W (0 < x))
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] x)
    (modest : ∀ [Point], Active W → x ^ y ≲[P.poly] 1) :
    Comp P W (x ^ y) := by
  have e : Here W (Real.exp (Real.log x * y) = x ^ y) :=
    here_all (Real.rpow_def_of_pos ¿pos _).symm
  exact (((cx.log sep).mul cy).exp (fun w => by ugrow [modest w, e.ev w])).congr e

/-! ## Trigonometric functions -/

private theorem sq_den {z : Hy ℝ} {B : Budget} : 1 ≲[B] 1 + z ^ 2 := by
  have : Ev (1 ≤ 1 + z ^ 2) := .of_forall (le_add_of_nonneg_right (sq_nonneg _))
  ugrow [this]

theorem Comp.arctan (cx : Comp P W x) :
    Comp P W (Real.arctan x) := by
  refine by_integrating zero cx Real.arctan (fun t => 1 / (1 + t ^ 2))
    (here_all fun t _ => Real.hasDerivAt_arctan t)
    (here_all continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.pow 2)) (fun t _ => by positivity))
    ?_
    (fun _ _ t c _ => one.div (one.add (c.pow 2)) (fun _ => sq_den))
    (zero.congr (here_all Real.arctan_zero.symm))
  intro _ w y my z mz d
  change Hy ℝ at y z
  simp only [Real.norm_eq_abs, one_div] at d ⊢
  have delta : (1 + y ^ 2) - (1 + z ^ 2) ≺[P.poly] 1 := by
    have : Ev ((1 + y ^ 2) - (1 + z ^ 2) = (y + z) * (y - z)) := filter_all _ => by ring
    have b : 0 ≲[P.poly] 1 := by ugrow []
    ugrow [this, d, middle b (cx.bound w) my, middle b (cx.bound w) mz]
  ugrow [near_inv sq_den sq_den delta]

namespace Comp

theorem real_pi : Comp P W Real.pi :=
  ((ofNat (n := 4)).mul one.arctan).congr (here_all by dsimp only; rw [Real.arctan_one]; ring)

private theorem cos_short (cx : Comp P W x)
    (h : Here W (|x| ≤ Real.pi / 4)) : Comp P W (Real.cos x) := by
  have e : Here W (Real.arctan (Real.tan x) = x) :=
    here_all by
      obtain ⟨l, r⟩ := abs_le.mp (¿h)
      exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ct : Comp P W (Real.tan x) := by
    refine one.neg.of_image one Real.arctan (fun t => 1 / (1 + t ^ 2))
      (here_all fun t _ => Real.hasDerivAt_arctan t) ?_
      (fun _ _ _ c _ => c.arctan) ?_
      (cx.congr (here_all (¿e).symm))
    · intro _ _ t m
      have : Ev (|t| ≤ 1) := m.mono (fun h => abs_le.mpr h)
      ugrow [this, sq_den (B := P.poly) (z := t)]
    · exact here_all by
        dsimp only at *
        rw [Set.mem_Icc, ← Real.arctan_le_arctan_iff (x := -1),
          ← Real.arctan_le_arctan_iff (y := 1), ¿e, Real.arctan_neg, Real.arctan_one]
        exact abs_le.mp (¿h)
  refine (one.div (one.add (ct.pow 2)).sqrt ?_).congr
    (here_all by dsimp only; rw [← Real.cos_arctan, ¿e])
  intro _ _
  have : Ev (1 ≤ Real.sqrt (1 + Real.tan x ^ 2)) :=
    filter_all _ => Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  change 1 ≲[P.poly] Real.sqrt (1 + Real.tan x ^ 2)
  ugrow [this]

private theorem dup (h : Comp P W (Real.cos x)) :
    Comp P W (Real.cos (2 * x)) :=
  (((ofNat (n := 2)).mul (h.pow 2)).sub one).congr (here_all (Real.cos_two_mul _).symm)

theorem cos (cx : Comp P W x) : Comp P W (Real.cos x) := by
  have cp : Comp P W (2 * Real.pi) := ofNat.mul real_pi
  have cq : Comp P W (x / (2 * Real.pi)) :=
    cx.div cp fun _ => by
      have : Ev (1 ≤ Real.pi) := .of_forall (by intro; linarith [Real.two_le_pi])
      ugrow [this]
  obtain ⟨n, cn, h⟩ := cq.round_int 1 (by norm_num)
  let z : Var ℝ := (x - n * (2 * Real.pi)) / 8
  have cz : Comp P W z := (cx.sub (cn.mul cp)).div ofNat fun _ => by ugrow []
  have small : Here W (|z| ≤ Real.pi / 4) :=
    here_all by
      dsimp only [z] at *
      obtain ⟨l, r⟩ := abs_lt.mp (¿h)
      have lp := (lt_div_iff₀ Real.two_pi_pos).mp (lt_sub_iff_add_lt.mp l)
      have rp := (div_lt_iff₀ Real.two_pi_pos).mp (sub_lt_iff_lt_add.mp r)
      exact abs_le.mpr (by constructor <;> linarith)
  refine (dup (dup (dup (cos_short cz small)))).congr ?_
  exact here_all by
    dsimp only [z]
    rw [← Real.cos_add_int_mul_two_pi _ n]
    congr 1
    ring

theorem sin (cx : Comp P W x) : Comp P W (Real.sin x) :=
  ((real_pi.div (ofNat (n := 2)) (fun _ => by change 1 ≲[P.poly] 2; ugrow [])).sub cx).cos.congr
    (here_all Real.cos_pi_div_two_sub x)

theorem exp_complex {z : Var ℂ} (cz : Comp P W z)
    (modest : ∀ [Point], Active W → ‖Complex.exp z‖ ≲[P.poly] 1) :
    Comp P W (Complex.exp z) := by
  simp only [Complex.norm_exp] at modest
  have e := cz.re.exp modest
  exact .complex ((e.mul cz.im.cos).congr (here_all (Complex.exp_re z).symm))
    ((e.mul cz.im.sin).congr (here_all (Complex.exp_im z).symm))

theorem exp_I (cx : Comp P W x) : Comp P W (Complex.exp (x * Complex.I)) := by
  refine (cx.ofReal.mul_complex I).exp_complex fun _ => ?_
  simp only [Complex.norm_exp_ofReal_mul_I]
  ugrow []

/-! ## Cutoffs -/

private theorem clip {t d : ℝ} (p : 0 < d) :
    |expNegInvGlue t - Real.exp (-(t ⊔ d)⁻¹)| ≤ d := by
  rcases le_total d t with h | h
  · simpa [max_eq_left h, expNegInvGlue, (p.trans_le h).not_ge] using p.le
  · have m := expNegInvGlue.monotone h
    rw [show expNegInvGlue d = Real.exp (-d⁻¹) by simp [expNegInvGlue, p.not_ge]] at m
    rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr m)]
    apply le_trans (sub_le_self _ (expNegInvGlue.nonneg t))
    rw [Real.exp_neg, ← inv_le_inv₀ p (inv_pos.mpr (Real.exp_pos _)), inv_inv]
    linarith [Real.add_one_le_exp (d⁻¹)]

protected theorem expNegInvGlue (cx : Comp P W x) : Comp P W (expNegInvGlue x) := by
  refine closed_real fun m sm => ?_
  have sep [Point] : 1 ≲[P.poly] (x ⊔ P.step m) := by
    have : Ev (P.step m ≤ x ⊔ P.step m) := .of_forall (le_max_right _ _)
    ugrow [this, P.same_step sm, (P.step_pos m).ev]
  refine ⟨_, ((cx.max (step sm)).inv (fun _ => sep)).neg.exp ?_, ?_⟩
  · intro _ _
    have b : Ev (Real.exp (-(x ⊔ P.step m)⁻¹) ∈ Icc 0 1) :=
      filter_all _ => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (inv_nonneg.mpr ((¡(P.step_pos m).ev).le.trans (le_max_right _ _))))⟩
    ugrow [b.left, b.right]
  · intro _ _
    have : Ev (|_root_.expNegInvGlue x - Real.exp (-(x ⊔ P.step m)⁻¹)| ≤ P.step m) :=
      filter_all _ => clip ¡(P.step_pos m).ev
    ugrow [this]

end Comp

private theorem denom_lower (x : ℝ) :
    expNegInvGlue (1 / 2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  rcases le_total (1 / 2) x with h | h
  · exact (expNegInvGlue.monotone h).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · have l : 1 / 2 ≤ 1 - x := by linarith
    exact (expNegInvGlue.monotone l).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

theorem Comp.smoothTransition (cx : Comp P W x) :
    Comp P W (Real.smoothTransition x) := by
  have cg := cx.expNegInvGlue
  refine cg.div (cg.add (one.sub cx).expNegInvGlue) (fun _ => ?_)
  let c := _root_.expNegInvGlue (1 / 2)
  have p : Ev (0 < c) := .of_forall (_root_.expNegInvGlue.pos_of_pos (by norm_num))
  have b : c⁻¹ ≲[P.poly] 1 := (Std.level_bound (Std.const _)).mono P.stage_le_poly
  have : Ev (c ≤ _root_.expNegInvGlue x + _root_.expNegInvGlue (1 - x)) :=
    .of_forall (denom_lower _)
  ugrow [p, b, this]

open scoped Topology

theorem jnorm_transition (k : ℕ) :
    ∃ C, ∀ t, jnorm k Real.smoothTransition t ≤ C := by
  have cd : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff
  have cp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, h⟩ := (cp.image cd.continuous_jnorm).bddAbove
  refine ⟨max 1 C, fun t => ?_⟩
  rcases lt_or_ge t 0 with l | l
  · have eq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds l] with t ht
      exact Real.smoothTransition.zero_of_nonpos ht.le
    rw [jnorm_congr eq, jnorm_const, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases lt_or_ge 1 t with g | g
  · have eq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds g] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    rw [jnorm_congr eq, jnorm_const, norm_one]
    exact le_max_left _ _
  exact (h (mem_image_of_mem _ ⟨l, g⟩)).trans (le_max_right _ _)

theorem jet_transition {k : ℕ} {d : Hy ℕ} (sd : Std k d) (t : Hy ℝ) :
    JetAt (Budget.level k) d 1 Real.smoothTransition t := by
  obtain ⟨C, s, h⟩ := (sd.map (fun d C => ∀ t, jnorm d Real.smoothTransition t ≤ C)).ev_exists.mp
    (.of_forall (jnorm_transition _))
  exact .of_bound s.level_bound (filter_all _ =>
    ⟨Real.smoothTransition.contDiffAt, (¡h) t⟩)

theorem Comp.iter_transition (cx : Comp P W x) {d : Hy ℕ} (sd : Std P.stage d) :
    Comp P W (iteratedDeriv d Real.smoothTransition x) :=
  Comp.iteratedDeriv _ sd
    (fun _ _ _ => (jet_transition (sd.map (2 * ·)) _).mono_budget P.stage_le_poly)
    (fun _ c _ => (cx.add c).smoothTransition)

theorem Comp.deriv_transition (cx : Comp P W x) :
    Comp P W (deriv Real.smoothTransition x) := by
  simpa only [iteratedDeriv_one] using cx.iter_transition (.const 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
