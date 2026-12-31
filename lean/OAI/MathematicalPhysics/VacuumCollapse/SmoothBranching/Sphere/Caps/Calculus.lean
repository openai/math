module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Problem
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar calculus helpers for the caps

In particular, smoothly interpolate two increasing label germs. Compare
CLK S8e and S9b. Also differentiation of potentials, vacuum uniqueness
in a germ (including through Scri) and its continuation along a null ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Real
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Interpolation -/

/-- Increasing smooth germ (of finite order). -/
structure Increasing (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  cd : ContDiffAt ℝ n f x
  pos : 0 < deriv f x

namespace Increasing

variable {n : ℕ} {a b x : ℝ} {f g : ℝ → ℝ}

lemma eventually (h : Increasing n f x) (hn : n ≠ 0) :
    ∀ᶠ t in 𝓝 x, Increasing n f t := by
  have c : ContinuousAt (deriv f) x :=
    (h.cd.continuousAt_fderiv (by exact_mod_cast hn)).clm_apply continuousAt_const
  exact ((h.cd.eventually (by simp)).and (c.eventually (lt_mem_nhds h.pos))).mono
    fun _ s => ⟨s.1, s.2⟩

lemma congr (h : Increasing n f x) (e : g =ᶠ[𝓝 x] f) : Increasing n g x :=
  ⟨h.cd.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ h.pos⟩

lemma hasDerivAt (h : Increasing n f x) : HasDerivAt f (deriv f x) x :=
  (differentiableAt_of_deriv_ne_zero h.pos.ne').hasDerivAt

private def mix (f g : ℝ → ℝ) (a b t : ℝ) :=
  let p := smoothTransition ((t - a)/(b - a))
  (1 - p) * f t + p * g t

private lemma left (ab : a < b) (hx : x < a) : mix f g a b =ᶠ[𝓝 x] f := by
  filter_upwards [gt_mem_nhds hx] with y hy
  have e := smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_nonneg.mpr ab.le)
  simp only [mix, e, sub_zero, one_mul, zero_mul, add_zero]

private lemma right (ab : a < b) (hx : b < x) : mix f g a b =ᶠ[𝓝 x] g := by
  filter_upwards [lt_mem_nhds hx] with y hy
  have e := smoothTransition.one_of_one_le <|
    (one_le_div (sub_pos.mpr ab)).mpr (sub_le_sub_right hy.le a)
  simp only [mix, e, sub_self, zero_mul, one_mul, zero_add]

private lemma mixed (ab : a < b) (hf : Increasing n f x) (hg : Increasing n g x)
    (h : f x ≤ g x) : Increasing n (mix f g a b) x := by
  let p (x : ℝ) := smoothTransition ((x-a)/(b-a))
  change Increasing n (fun y => (1 - p y) * f y + p y * g y) x
  have cd (k : ℕ) : ContDiffAt ℝ k p x := smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_id.sub contDiffAt_const).div_const _)
  refine ⟨((contDiffAt_const.sub (cd n)).mul hf.cd).add ((cd n).mul hg.cd), ?_⟩
  have d := ((cd 1).differentiableAt (by simp)).hasDerivAt
  have hp : Monotone p := fun _ _ h => smoothTransition.monotone <|
    div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_nonneg.mpr ab.le)
  have d₁ := ((d.const_sub 1).mul hf.hasDerivAt).add (d.mul hg.hasDerivAt)
  apply lt_of_lt_of_eq _ d₁.deriv.symm
  have h₁ := mul_nonneg (hp.deriv_nonneg (x := x)) (sub_nonneg.mpr h)
  have h₂ : 0 ≤ p x := smoothTransition.nonneg _
  have h₃ : 0 ≤ 1 - p x := sub_nonneg.mpr (smoothTransition.le_one _)
  rcases h₂.eq_or_lt with e | hpos
  · rw [← e]
    linarith only [hf.pos, h₁]
  · linarith only [mul_pos hpos hg.pos, mul_nonneg h₃ hf.pos.le, h₁]

/-- Join two ordered increasing germs by two blends with a line of positive
slope. Outside the interpolation region the input functions are unaltered. -/
lemma interpolate (hn : n ≠ 0) (ab : a < b)
    (hf : Increasing n f a) (hg : Increasing n g b) (h : f a < g b) :
    ∃ k : ℝ → ℝ, (∀ x ≤ a, k =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, k =ᶠ[𝓝 x] g) ∧
      ∀ x ∈ Icc a b, Increasing n k x := by
  obtain ⟨s, fs, sg⟩ := exists_between h
  obtain ⟨t, st, tg⟩ := exists_between sg
  obtain ⟨m, am, mb⟩ := exists_between ab
  let u x := s + (x-a)/(b-a)*(t-s)
  have hu (x) : Increasing n u x := by
    constructor
    · exact contDiffAt_const.add (((contDiffAt_id.sub contDiffAt_const).div_const _).mul
        contDiffAt_const)
    · unfold u
      exact ((((hasDerivAt_id' x).sub_const _).div_const _).mul_const _).const_add _
        |>.deriv.symm ▸ mul_pos (div_pos one_pos (sub_pos.mpr ab)) (sub_pos.mpr st)
  have fa : f a < u a := by simpa [u] using fs
  have gb : u b < g b := by simpa [u, div_self (sub_pos.mpr ab).ne'] using tg
  -- Choose intervals [A, A'], [B, B'] for the blends in small neighborhoods.
  obtain ⟨i, I, ai, hA⟩ := mem_nhds_iff_exists_Ioo_subset.mp <|
    ((hf.eventually hn).and (hf.cd.continuousAt.eventually_lt (hu a).cd.continuousAt fa)).and
      (eventually_lt_nhds am)
  obtain ⟨j, J, bj, hB⟩ := mem_nhds_iff_exists_Ioo_subset.mp <|
    ((hg.eventually hn).and ((hu b).cd.continuousAt.eventually_lt hg.cd.continuousAt gb)).and
      (eventually_gt_nhds mb)
  obtain ⟨A', ha', hI⟩ := exists_between ai.2
  obtain ⟨A, ha, AA⟩ := exists_between ha'
  obtain ⟨B, hj, hb⟩ := exists_between bj.1
  obtain ⟨B', BB, hb'⟩ := exists_between hb
  have am' := (hA ⟨ai.1.trans ha', hI⟩).2
  have mb' := (hB ⟨hj, hb.trans bj.2⟩).2
  let v := mix f u A A'
  refine ⟨mix v g B B', fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (left BB (hx.trans_lt (am.trans mb'))).trans (left AA (hx.trans_lt ha))
  · exact right BB (hb'.trans_le hx)
  · rcases lt_or_ge x B with hB₀ | hB₀
    · refine congr ?_ (left BB hB₀)
      rcases le_or_gt x A' with hx' | hx'
      · obtain ⟨h₁, h₂⟩ := (hA ⟨ai.1.trans_le hx.1, hx'.trans_lt hI⟩).1
        exact mixed AA h₁ (hu _) h₂.le
      · exact (hu x).congr (right AA hx')
    obtain ⟨h₁, h₂⟩ := (hB ⟨hj.trans_le hB₀, hx.2.trans_lt bj.2⟩).1
    have e : v =ᶠ[𝓝 x] u := right AA ((am'.trans mb').trans_le hB₀)
    exact mixed BB ((hu x).congr e) h₁ (e.self_of_nhds.le.trans h₂.le)

end Increasing

private lemma bound_transition :
    ∃ C, 0 < C ∧ ∀ x, deriv smoothTransition x ≤ C := by
  have cd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc : Continuous (deriv smoothTransition) :=
    (cd.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds hx).mono fun _ h => smoothTransition.zero_of_nonpos h.le
    rw [e.deriv_eq, deriv_const]
    exact zero_le_one.trans (le_max_left ..)
  rcases le_or_gt x 1 with hx' | hx'
  · exact (le_abs_self _).trans ((hC x ⟨hx, hx'⟩).trans (le_max_right ..))
  have e : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
    (eventually_gt_nhds hx').mono fun _ h => smoothTransition.one_of_one_le h.le
  rw [e.deriv_eq, deriv_const]
  exact zero_le_one.trans (le_max_left ..)

/-- A slow adjustment of a seam location. -/
lemma slow_transition {b c k : ℝ} (S : ℝ) (bc : b ≤ c) (hk : 0 < k) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Icc b c) ∧
      (∀ t ≤ S, f t = b) ∧ (∀ᶠ t in atTop, f t = c) ∧ (∀ t, deriv f t < k) := by
  obtain ⟨C, cpos, hC⟩ := bound_transition
  obtain ⟨A, hA⟩ := exists_gt (C*(c-b)/k)
  have d : 0 ≤ c-b := sub_nonneg.mpr bc
  have a : 0 < A := lt_of_le_of_lt (div_nonneg (mul_nonneg cpos.le d) hk.le) hA
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨fun t => b + smoothTransition ((t-S)/A)*(c-b), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add ((h.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      contDiff_const)
  · intro t
    exact ⟨le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) d),
      (add_le_add le_rfl (mul_le_of_le_one_left d (smoothTransition.le_one _))).trans
        (add_sub_cancel _ _).le⟩
  · intro t ht
    dsimp only
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) a.le),
      zero_mul, add_zero]
  · filter_upwards [eventually_ge_atTop (A+S)] with t ht
    rw [smoothTransition.one_of_one_le ((one_le_div a).mpr (le_sub_iff_add_le.mpr ht)),
      one_mul, add_sub_cancel]
  · intro t
    have h' := (h.differentiable (by simp) ((t-S)/A)).hasDerivAt
    have h'' := ((h'.comp t (((hasDerivAt_id' t).sub_const S).div_const A)).mul_const
      (c-b)).const_add b
    apply lt_of_eq_of_lt h''.deriv
    rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_lt_iff₀ a]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hC _) d)
      ((div_lt_iff₀' hk).mp hA)

section
variable {n : ℕ} {f k U : ℝ → ℝ} {a b : ℝ}

private lemma primitive_deriv {s : Set ℝ} (ho : IsOpen s) (hc : s.OrdConnected)
    (hf : ContinuousOn f s) (ha : a ∈ s) (hb : b ∈ s) :
    HasDerivAt (fun x => ∫ z in a..x, f z) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hc.uIcc_subset ha hb)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter ho _ hb)
    (hf.continuousAt (ho.mem_nhds hb))

/-- Local primitive with prescribed initial value. -/
lemma exists_primitive (hk : ContDiffAt ℝ n k a) (c : ℝ) :
    ∃ f, ContDiffAt ℝ (n+1 : ℕ) f a ∧ f a = c ∧ deriv f =ᶠ[𝓝 a] k := by
  obtain ⟨x, y, h, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hk.eventually (by simp))
  change ∀ ⦃t⦄, t ∈ Ioo x y → ContDiffAt ℝ n k t at h'
  have cd : ContDiffOn ℝ n k (Ioo x y) := fun _ ht => (h' ht).contDiffWithinAt
  have co := cd.continuousOn
  let f u := c + ∫ z in a..u, k z
  have d (t) (ht : t ∈ Ioo x y) : HasDerivAt f (k t) t :=
    (primitive_deriv isOpen_Ioo ordConnected_Ioo co h ht).const_add _
  have e : ∀ᶠ t in 𝓝 a, t ∈ Ioo x y := isOpen_Ioo.mem_nhds h
  refine ⟨f, ?_, by simp [f], e.mono (fun t ht => (d t ht).deriv)⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨fun t ht => (d t ht).differentiableAt.differentiableWithinAt, by simp,
      cd.congr (fun t ht => (d t ht).deriv)⟩).contDiffAt (isOpen_Ioo.mem_nhds h)

lemma exists_inverse (hf : ContDiffAt ℝ n f a) (hn : n ≠ 0) (h : deriv f a ≠ 0) :
    ∃ g, ContDiffAt ℝ n g (f a) ∧ (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have d := (hf.hasStrictDerivAt hn').hasStrictFDerivAt_equiv h
  exact ⟨_, hf.to_localInverse d.hasFDerivAt hn', d.eventually_left_inverse,
    d.eventually_right_inverse⟩

/-- Retune one decreasing label to have prescribed derivative in a small
neighborhood, transitioning back to no change by point b. -/
lemma retune (ab : a < b)
    (hU : ContDiffAt ℝ (n+1 : ℕ) U a) (hU' : deriv U a < 0)
    (hk : ContDiffAt ℝ n k a) (hk' : 0 < k a) :
    ∃ f : ℝ → ℝ, f a = a ∧ (∀ x ≥ a, Increasing (n+1) f x) ∧
      (∀ x ≥ b, f =ᶠ[𝓝 x] id) ∧ deriv (U ∘ f) =ᶠ[𝓝 a] -k := by
  obtain ⟨F, cd, val, eq⟩ := exists_primitive hk.neg (U a)
  obtain ⟨g, cg, left, right⟩ := exists_inverse hU (by simp) hU'.ne
  rw [← val] at cg right
  let h := g ∘ F
  have ch : ContDiffAt ℝ (n+1 : ℕ) h a := cg.comp a cd
  have ha : h a = a := by rw [show h a = g (F a) from rfl, val, left.self_of_nhds]
  have e : U ∘ h =ᶠ[𝓝 a] F := cd.continuousAt.eventually right
  have inc : Increasing (n+1) h a := by
    refine ⟨ch, ?_⟩
    have dU : HasDerivAt U (deriv U a) (h a) :=
      ha.symm ▸ (hU.differentiableAt (by simp)).hasDerivAt
    have de := (dU.comp a (ch.differentiableAt (by simp)).hasDerivAt).deriv
    rw [e.deriv_eq, eq.self_of_nhds] at de
    by_contra z
    have hn := mul_nonneg_of_nonpos_of_nonpos hU'.le (le_of_not_gt z)
    rw [← de] at hn
    exact (neg_neg_of_pos hk').not_ge hn
  have good_id (x : ℝ) : Increasing (n+1) id x := ⟨contDiffAt_id, by simp⟩
  obtain ⟨f, e₁, e₂, cf⟩ :=
    Increasing.interpolate (by simp) ab inc (good_id _) (ha.trans_lt ab)
  refine ⟨f, (e₁ a le_rfl).self_of_nhds.trans ha, ?_, e₂, ?_⟩
  · intro x hx
    rcases le_total x b with h | h
    · exact cf x ⟨hx, h⟩
    · exact (good_id x).congr (e₂ _ h)
  · exact (((e₁ a le_rfl).fun_comp U).trans e).deriv.trans eq

/-! ## Scalar vacuum ODE uniqueness -/

lemma same_of_deriv_zero (h : ∀ x ∈ uIcc a b, HasDerivAt f 0 x) : f b = f a :=
  sub_eq_zero.mp ((intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) h
    intervalIntegrable_const).symm.trans intervalIntegral.integral_zero)

variable {s : Set ℝ}

private lemma zero_linear (ho : IsOpen s) (hc : s.OrdConnected) (hk : ContinuousOn k s)
    (hf : ∀ x ∈ s, HasDerivAt f (k x * f x) x)
    (ha : a ∈ s) (hb : b ∈ s) (h : f a = 0) : f b = 0 := by
  let w x := exp (-∫ z in a..x, k z)
  have d (x) (hx : x ∈ s) : HasDerivAt (w * f) 0 x := by
    have dw : HasDerivAt w (w x * -k x) x := (primitive_deriv ho hc hk ha hx).neg.exp
    rw [show 0 = w x * -k x * f x + w x * (k x * f x) by ring]
    exact dw.mul (hf x hx)
  have eq : (w * f) b = (w * f) a := same_of_deriv_zero
    (fun x hx => d x (hc.uIcc_subset ha hb hx))
  rw [Pi.mul_apply, Pi.mul_apply, h, mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (exp_ne_zero _)

lemma radius_unique {m g : ℝ → ℝ}
    (ho : IsOpen s) (hc : s.OrdConnected)
    (hk : ContinuousOn k s) (hm : ContinuousOn m s)
    (hf : ∀ x ∈ s, HasDerivAt f (k x * (1 - 2 * m x * f x) * f x ^ 2 / 2) x)
    (hg : ∀ x ∈ s, HasDerivAt g (k x * (1 - 2 * m x * g x) * g x ^ 2 / 2) x)
    (ha : a ∈ s) (hb : b ∈ s) (h : f a = g a) : f b = g b := by
  have cf : ContinuousOn f s := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g s := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  let K x := k x * ((f x + g x) - 2 * m x * (f x ^ 2 + f x * g x + g x ^ 2)) / 2
  have cK : ContinuousOn K s := (hk.mul
    ((cf.add cg).sub ((continuousOn_const.mul hm).mul
      (((cf.pow 2).add (cf.mul cg)).add (cg.pow 2))))).div_const 2
  refine sub_eq_zero.mp (zero_linear (f := f - g) ho hc cK ?_ ha hb (sub_eq_zero.mpr h))
  intro x hx
  convert! (hf x hx).sub (hg x hx) using 1
  rw [Pi.sub_apply]; dsimp [K]; ring

lemma radius_unique_germ {m g : ℝ → ℝ} (start : f a = g a)
    (h : ∀ᶠ x in 𝓝 a, ContinuousAt k x ∧ ContinuousAt m x ∧
      HasDerivAt f (k x * (1 - 2 * m x * f x) * f x ^ 2 / 2) x ∧
      HasDerivAt g (k x * (1 - 2 * m x * g x) * g x ^ 2 / 2) x) :
    f =ᶠ[𝓝 a] g := by
  obtain ⟨_, _, ha, H⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
  exact radius_unique (k := k) (m := m) isOpen_Ioo ordConnected_Ioo
    (fun _ hx => (H hx).1.continuousWithinAt)
    (fun _ hx => (H hx).2.1.continuousWithinAt)
    (fun _ hx => (H hx).2.2.1) (fun _ hx => (H hx).2.2.2) ha hb start

end

/-! ## Double-null calculus -/

variable {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

lemma hasDerivAt_du (h : DifferentiableAt ℝ f z) :
    HasDerivAt (fun x => f (x,z.2)) (du f z) z.1 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2))

lemma hasDerivAt_dv (h : DifferentiableAt ℝ f z) :
    HasDerivAt (fun x => f (z.1,x)) (dv f z) z.2 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))

lemma dv_zero {c : ℝ} (h : ∀ᶠ v in 𝓝 z.2, f (z.1,v) = c) : dv f z = 0 := by
  by_cases d : DifferentiableAt ℝ f z
  · exact (hasDerivAt_dv d).unique ((hasDerivAt_const _ c).congr_of_eventuallyEq h)
  rw [dv, fderiv_zero_of_not_differentiableAt d]; rfl

lemma du_congr (e : f =ᶠ[𝓝 z] g) : du f z = du g z :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0)) e.fderiv_eq

lemma dv_congr (e : f =ᶠ[𝓝 z] g) : dv f z = dv g z :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0,1)) e.fderiv_eq

lemma cd_du {m n : ℕ∞ω} (h : ContDiffAt ℝ n f z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (du f) z :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

lemma cd_dv {m n : ℕ∞ω} (h : ContDiffAt ℝ n f z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (dv f) z :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

lemma comm (h : ContDiffAt ℝ 2 f z) : dv (du f) z = du (dv f) z := by
  have d := (h.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have eq (u v) : fderiv ℝ (fun x => fderiv ℝ f x u) z v =
      fderiv ℝ (fderiv ℝ f) z v u := by
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const ..)).fderiv]
    simp
  exact (eq ..).trans ((h.isSymmSndFDerivAt (by simp) _ _).trans (eq ..).symm)

/-- Nonzero v-derivative rules out vanishing on a neighborhood. -/
lemma frequently_ne (hv : dv f z ≠ 0) : ∃ᶠ t in 𝓝 z, f t ≠ 0 := by
  contrapose! hv
  exact (dv_congr (g := fun _ => 0) hv).trans (by simp [dv])

lemma box {P : ℝ × ℝ → Prop} (h : ∀ᶠ x in 𝓝 z, P x) :
    ∃ a b c d, z.1 ∈ Ioo a b ∧ z.2 ∈ Ioo c d ∧
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo c d, P (u,v) := by
  obtain ⟨s, hs, t, ht, h'⟩ := (mem_nhds_prod_iff (x := z.1) (y := z.2)).mp h
  obtain ⟨a, b, hu, sub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨c, d, hv, sub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  exact ⟨a,b,c,d, hu, hv, fun _ hx _ hy => h' ⟨sub₁ hx,sub₂ hy⟩⟩

lemma independent (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x ∧ dv f x = 0) :
    ∀ᶠ x in 𝓝 z, f x = f (x.1,z.2) := by
  obtain ⟨_, _, _, _, hu, hv, hf⟩ := box h
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hu),
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hv)] with x hx hy
  refine same_of_deriv_zero (f := fun v => f (x.1,v)) ?_
  intro v hv'
  obtain ⟨d, e⟩ := hf _ hx _ (ordConnected_Ioo.uIcc_subset hv hy hv')
  exact e ▸ hasDerivAt_dv d

lemma clopen {α : Type*} [TopologicalSpace α] {s : Set α} {x y : α} (hs : IsPreconnected s)
    (hx : x ∈ s) (hy : y ∈ s) (P : α → Prop)
    (op : ∀ t ∈ s, P t → ∀ᶠ u in 𝓝 t, P u)
    (cl : ∀ t ∈ s, (∃ᶠ u in 𝓝 t, P u) → P t) : P x → P y := by
  refine (hs.induction₂ (fun t u => P t ↔ P u) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy).mp
  intro t ht
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  by_cases h : P t
  · exact (op t ht h).mono fun _ h' => iff_of_true h h'
  · exact (not_frequently.mp (mt (cl t ht) h)).mono fun _ h' => iff_of_false h h'

/-! ## Vacuum uniqueness -/

namespace DN

variable {F G : DN} {m : ℝ} {n k : ℕ}

lemma eq_h (e : F =ᶠ[𝓝 z] G) : F.h =ᶠ[𝓝 z] G.h :=
  e.fun_comp Pixel.h

lemma eq_ρ (e : F =ᶠ[𝓝 z] G) : F.ρ =ᶠ[𝓝 z] G.ρ :=
  e.fun_comp Pixel.ρ

lemma eq_φ (e : F =ᶠ[𝓝 z] G) : F.φ =ᶠ[𝓝 z] G.φ :=
  e.fun_comp Pixel.φ

lemma jac_eq (e : F =ᶠ[𝓝 z] G) : F.jac z = G.jac z := by
  rw [jac, jac, (eq_h e).eq_of_nhds, dv_congr (eq_ρ e)]

lemma eq_jac (e : F =ᶠ[𝓝 z] G) : F.jac =ᶠ[𝓝 z] G.jac :=
  e.eventuallyEq_nhds.mono fun _ => jac_eq

namespace Vacuum

variable (h : F.Vacuum n m z)
include h

lemma mono (le : k ≤ n) : F.Vacuum k m z :=
  { h with cd_h := h.cd_h.of_le (by exact_mod_cast le)
           cd_ρ := h.cd_ρ.of_le (by exact_mod_cast le) }

lemma congr (e : G =ᶠ[𝓝 z] F) : G.Vacuum n m z where
  cd_h := h.cd_h.congr_of_eventuallyEq (eq_h e)
  cd_ρ := h.cd_ρ.congr_of_eventuallyEq (eq_ρ e)
  pos := by rw [(eq_h e).eq_of_nhds]; exact h.pos
  dv_neg := by rw [dv_congr (eq_ρ e)]; exact h.dv_neg
  dark := (eq_φ e).eq_of_nhds.trans h.dark
  du_eq := by rw [du_congr (eq_ρ e), jac_eq e, (eq_ρ e).eq_of_nhds]; exact h.du_eq
  dv_jac := by rw [dv_congr (eq_jac e)]; exact h.dv_jac

lemma jac_pos : 0 < F.jac z :=
  div_pos_of_neg_of_neg (neg_neg_of_pos h.pos) h.dv_neg

lemma jac_mul : F.jac z * dv F.ρ z = -F.h z :=
  div_mul_cancel₀ _ h.dv_neg.ne

lemma cd_jac (le : k+1 ≤ n) : ContDiffAt ℝ k F.jac z :=
  (h.cd_h.of_le (by exact_mod_cast (show k ≤ n by omega))).neg.div
    (cd_dv h.cd_ρ (by exact_mod_cast le)) h.dv_neg.ne

lemma diff_jac (hn : 2 ≤ n) : DifferentiableAt ℝ F.jac z :=
  (h.cd_jac (k := 1) hn).differentiableAt (by decide)

lemma hasDerivAt (hn : 2 ≤ n) : HasDerivAt (fun u => F.ρ (u,z.2))
    (F.jac z * (1 - 2*m*F.ρ z) * F.ρ z ^ 2 / 2) z.1 :=
  h.du_eq ▸ hasDerivAt_du (h.cd_ρ.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega)))

end Vacuum

/-- Vacuum in a neighborhood, as needed for uniqueness. -/
def Clear (F : DN) (m : ℝ) (z : ℝ × ℝ) := ∀ᶠ x in 𝓝 z, F.Vacuum 2 m x

lemma clear (hn : 2 ≤ n) (h : ∀ᶠ x in 𝓝 z, F.Vacuum n m x) : F.Clear m z :=
  h.mono fun _ hx => hx.mono hn

namespace Clear

lemma eventually (h : F.Clear m z) : ∀ᶠ x in 𝓝 z, F.Clear m x :=
  eventually_eventually_nhds.mpr h

lemma congr (h : F.Clear m z) (e : G =ᶠ[𝓝 z] F) : G.Clear m z :=
  (h.and e.eventuallyEq_nhds).mono fun _ hx => hx.1.congr hx.2

lemma mass_unique {M : ℝ} (h : F.Clear m z) (h' : F.Clear M z) : m = M := by
  obtain ⟨x, ne, hx, hx'⟩ := ((frequently_ne h.self_of_nhds.dv_neg.ne).and_eventually
    (h.and h')).exists
  apply mul_right_cancel₀ (mul_ne_zero hx.jac_pos.ne' (pow_ne_zero 3 ne))
  rarith [hx.du_eq, hx'.du_eq]

lemma independent_jac (h : F.Clear m z) :
    ∀ᶠ x in 𝓝 z, F.jac x = F.jac (x.1,z.2) :=
  independent (h.mono fun _ hx => ⟨hx.diff_jac le_rfl, hx.dv_jac⟩)

/-- The trace and Killing label determine a vacuum germ, even at Scri. -/
lemma unique (hf : F.Clear m z) (hg : G.Clear m z)
    (trace : ∀ᶠ v in 𝓝 z.2, F.ρ (z.1,v) = G.ρ (z.1,v))
    (hj : F.jac =ᶠ[𝓝 z] G.jac) : F =ᶠ[𝓝 z] G := by
  have e : F.ρ =ᶠ[𝓝 z] G.ρ := by
    obtain ⟨a, b, c, d, hu, hv, h⟩ := box ((hf.and hg).and hj)
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hu),
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hv), continuousAt_snd.eventually trace]
      with x hx hy ht
    refine radius_unique (f := fun u => F.ρ (u,x.2)) (g := fun u => G.ρ (u,x.2))
      (k := fun u => F.jac (u,x.2)) (m := fun _ => m) isOpen_Ioo ordConnected_Ioo
      ?_ continuousOn_const ?_ ?_ hu hx ht
    · exact fun u hu => (((h u hu _ hy).1.1.diff_jac le_rfl).continuousAt.tendsto.comp
        (continuousAt_id.prodMk_nhds continuousAt_const)).mono_left nhdsWithin_le_nhds
    · exact fun u hu => (h u hu _ hy).1.1.hasDerivAt le_rfl
    · intro u hu
      rw [(h u hu _ hy).2]
      exact (h u hu _ hy).1.2.hasDerivAt le_rfl
  filter_upwards [hf, hg, hj, e.eventuallyEq_nhds] with x hf hg hj e
  refine Pixel.ext ?_ e.eq_of_nhds (hf.dark.trans hg.dark.symm)
  exact neg_injective (hf.jac_mul.symm.trans (by rw [hj, dv_congr e]; exact hg.jac_mul))

lemma unique_along (hf : F.Clear m z) (hg : G.Clear m z)
    (trace : ∀ᶠ v in 𝓝 z.2, F.ρ (z.1,v) = G.ρ (z.1,v))
    (V : ℝ → ℝ) (lim : Tendsto V (𝓝 z.1) (𝓝 z.2))
    (hj : ∀ᶠ u in 𝓝 z.1, F.jac (u, V u) = G.jac (u, V u)) : F =ᶠ[𝓝 z] G := by
  have i := hf.independent_jac.and hg.independent_jac
  have e : ∀ᶠ u in 𝓝 z.1, F.jac (u,z.2) = G.jac (u,z.2) :=
    (((tendsto_id.prodMk_nhds lim).eventually i).and hj).mono fun _ h =>
      h.1.1.symm.trans (h.2.trans h.1.2)
  exact hf.unique hg trace ((i.and (continuousAt_fst.eventually e)).mono fun _ h =>
    h.1.1.trans (h.2.trans h.1.2.symm))

lemma unique_frequently {M : ℝ} (hf : F.Clear m z) (hg : G.Clear M z)
    (trace : ∀ᶠ v in 𝓝 z.2, F.ρ (z.1,v) = G.ρ (z.1,v))
    (e : ∃ᶠ v in 𝓝 z.2, F =ᶠ[𝓝 (z.1,v)] G) : F =ᶠ[𝓝 z] G := by
  have i := hf.independent_jac.and hg.independent_jac
  obtain ⟨v, ev, hf', hg', iv⟩ := (e.and_eventually
    ((continuousAt_const.prodMk_nhds tendsto_id).eventually
      (hf.eventually.and (hg.eventually.and (eventually_eventually_nhds.mpr i))))).exists
  have eqm := hf'.mass_unique (hg'.congr ev)
  subst M
  refine hf.unique_along hg trace (fun _ => z.2) tendsto_const_nhds ?_
  exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (iv.and (eq_jac ev))).mono fun _ h => h.1.1.symm.trans (h.2.trans h.1.2)

end Clear

lemma unique_on {s : Set ℝ} (hs : IsPreconnected s) {u a : ℝ}
    (hf : ∀ v ∈ s, ∃ m, F.Clear m (u,v))
    (hg : ∀ v ∈ s, ∃ m, G.Clear m (u,v))
    (trace : ∀ v ∈ s, ∀ᶠ w in 𝓝 v, F.ρ (u,w) = G.ρ (u,w))
    (ha : a ∈ s) (init : F =ᶠ[𝓝 (u,a)] G) : ∀ v ∈ s, F =ᶠ[𝓝 (u,v)] G := by
  intro v hv
  refine clopen hs ha hv (fun v => F =ᶠ[𝓝 (u,v)] G) (fun w _ hw => ?_) (fun w hw => ?_) init
  · exact (continuousAt_const.prodMk_nhds tendsto_id).eventually hw.eventuallyEq_nhds
  · obtain ⟨_, h₁⟩ := hf w hw
    obtain ⟨_, h₂⟩ := hg w hw
    exact h₁.unique_frequently h₂ (trace w hw)

/-! ## Flat potential in double-null coordinates -/

variable {b : ℝ → ℝ}

private lemma flat_eqs
    (c : ContDiffAt ℝ 1 b z.1) (d : ContDiffAt ℝ 1 b z.2)
    (ne : b z.1 - b z.2 ≠ 0) :
    du (flat b).ρ z = -2 * deriv b z.1 * (b z.2)^2 / (b z.1 - b z.2)^2 ∧
    dv (flat b).ρ z =  2 * deriv b z.2 * (b z.1)^2 / (b z.1 - b z.2)^2 := by
  have c' := c.comp z contDiffAt_fst
  have d' := d.comp z contDiffAt_snd
  have cd : ContDiffAt ℝ 1 (flat b).ρ z :=
    ((contDiffAt_const.mul c').mul d').div (c'.sub d') ne
  have df := cd.differentiableAt (by decide)
  have h := (c.differentiableAt (by decide)).hasDerivAt
  have h' := (d.differentiableAt (by decide)).hasDerivAt
  constructor
  · refine ((hasDerivAt_du df).unique (((h.const_mul 2).mul_const _).div (h.sub_const _) ne)).trans ?_
    rarith
  · refine ((hasDerivAt_dv df).unique ((h'.const_mul _).div (h'.const_sub _) ne)).trans ?_
    rarith

private lemma flat_jac
    (c : ContDiffAt ℝ 1 b z.1) (d : ContDiffAt ℝ 1 b z.2) (hv : deriv b z.2 < 0)
    (ne : b z.1 - b z.2 ≠ 0) :
    (flat b).jac z = -deriv b z.1 / (b z.1)^2 := by
  rw [jac, (flat_eqs c d ne).2]
  simp only [DN.h, flat]
  field_simp [ne, hv.ne]

lemma flat_vacuum (hn : 1 ≤ n)
    (c : ContDiffAt ℝ (n+1 : ℕ) b z.1) (d : ContDiffAt ℝ (n+1 : ℕ) b z.2)
    (hu : deriv b z.1 < 0) (hv : deriv b z.2 < 0)
    (ne : b z.1 - b z.2 ≠ 0) (nz : b z.1 ≠ 0) : (flat b).Vacuum n 0 z := by
  have le : (n : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast n.le_succ
  have le' : (1 : ℕ∞ω) ≤ (n+1 : ℕ) := (by exact_mod_cast hn : (1 : ℕ∞ω) ≤ n).trans le
  have c' := (c.of_le le).comp z contDiffAt_fst
  have d' := (d.of_le le).comp z contDiffAt_snd
  have cc : ContDiffAt ℝ n (deriv b) z.1 := (c.fderiv_right (by simp)).clm_apply contDiffAt_const
  have dd : ContDiffAt ℝ n (deriv b) z.2 := (d.fderiv_right (by simp)).clm_apply contDiffAt_const
  obtain ⟨e, e'⟩ := flat_eqs (c.of_le le') (d.of_le le') ne
  constructor
  · exact ((contDiffAt_const.mul (cc.comp z contDiffAt_fst)).mul
      (dd.comp z contDiffAt_snd)).div ((c'.sub d').pow 2) (pow_ne_zero _ ne)
  · exact ((contDiffAt_const.mul c').mul d').div (c'.sub d') ne
  · exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hu) hv)
      (sq_pos_of_ne_zero ne)
  · rw [e']
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hv) (sq_pos_of_ne_zero nz)) (sq_pos_of_ne_zero ne)
  · rfl
  · rw [e, flat_jac (c.of_le le') (d.of_le le') hv ne]
    simp only [DN.ρ, flat]
    field_simp [ne, nz]
    rarith
  · refine dv_zero (c := -deriv b z.1 / (b z.1)^2) ?_
    filter_upwards [d.eventually (by simp), dd.continuousAt.eventually (gt_mem_nhds hv),
      (continuousAt_const.sub d.continuousAt).eventually_ne ne] with v cd neg nz
    exact flat_jac (c.of_le le') (cd.of_le le') neg nz

end DN

/-! ## Mass in a product chart -/

variable {p : Pulse} {n : ℕ}

/-- Derivative along an arbitrary parametrized curve, in the two null directions. -/
lemma along (p : Pulse) {J : ℝ → ℝ × ℝ} {x S Y : ℝ}
    (h : HasDerivAt J (S,Y) x) (d : DifferentiableAt ℝ f (J x)) :
    HasDerivAt (f ∘ J) (S * p.K f (J x) + (Y - S * p.q (J x)) * Pulse.dy f (J x)) x := by
  have H := d.hasFDerivAt.comp_hasDerivAt x h
  have e : (S,Y) = S • ((1 : ℝ), p.q (J x)) + (Y - S * p.q (J x)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rwa [e, map_add, map_smul, map_smul] at H

/-- Equations where the physical metric is regular. -/
structure Physical (p : Pulse) (n : ℕ) (z : ℝ × ℝ) : Prop
    extends p.Regular n z, p.Solves 0 z where
  nz : p.R z ≠ 0

namespace Physical

variable (h : Physical p n z) (hn : n ≠ 0)
include h

lemma cd_mass : ContDiffAt ℝ n (schwarzMass p) z :=
  (contDiffAt_const.sub ((contDiffAt_const.mul h.cd_l).mul h.cd_P)).div
    (contDiffAt_const.mul h.cd_R) (mul_ne_zero two_ne_zero h.nz)

lemma mass_eq : p.A z = 1 - 2 * schwarzMass p z * p.R z := by
  rarith [show schwarzMass p z * (2 * p.R z) = _ from div_mul_cancel₀ _
    (mul_ne_zero two_ne_zero h.nz)]

lemma smooth : SmoothPulse p n (schwarzMass p) z :=
  ⟨h.toBaseRegular, h.toLaw, h.cd_mass, fun _ => ⟨h.toRegular, h.toSolves, h.mass_eq⟩⟩

include hn

private lemma d_mass (w : ℝ × ℝ) :
    p.R z * fderiv ℝ (schwarzMass p) z w + schwarzMass p z * fderiv ℝ p.R z w =
      -(p.l z * fderiv ℝ p.P z w + p.P z * fderiv ℝ p.l z w) := by
  have e : (schwarzMass p * p.R) =ᶠ[𝓝 z] fun t => 1/2 - p.l t * p.P t := by
    filter_upwards [h.cd_R.continuousAt.eventually_ne h.nz] with t ht
    have : schwarzMass p t * (2 * p.R t) = 1 - 2 * p.l t * p.P t :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ht)
    rw [Pi.mul_apply]
    rarith [this]
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have H := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_mul (h.cd_mass.differentiableAt nn) (h.cd_R.differentiableAt nn),
    fderiv_const_sub, fderiv_fun_mul (h.cd_l.differentiableAt nn) (h.cd_P.differentiableAt nn)] at H
  simpa [add_comm] using H

lemma dy_mass :
    2 * p.R z * Pulse.dy (schwarzMass p) z = p.l z * p.C z + 2 * p.P z * p.D z := by
  have e : p.R z * Pulse.dy (schwarzMass p) z + schwarzMass p z * Pulse.dy p.R z =
    -(p.l z * Pulse.dy p.P z + p.P z * Pulse.dy p.l z) := h.d_mass hn _
  have a := h.mass_eq
  rw [h.dy_R, h.dy_P, h.dy_l] at e
  rw [Pulse.A] at e a
  rarith [e, a * (p.l z)]

lemma K_mass :
    2 * p.R z * p.K (schwarzMass p) z = -(p.P z * p.C z + p.l z * p.U z / 2) := by
  have e : p.R z * p.K (schwarzMass p) z + schwarzMass p z * p.K p.R z =
    -(p.l z * p.K p.P z + p.P z * p.K p.l z) := h.d_mass hn _
  have a := h.mass_eq
  rw [h.K_R, h.K_P, h.K_l] at e
  rw [Pulse.A] at e a
  rarith [e, a * (p.P z)]

end Physical

/-- Vacuum at a radial fiber. -/
def Dark (p : Pulse) (z : ℝ × ℝ) := ∀ u, p.gas (z,u) = 0

namespace Dark

variable (h : Dark p z)
include h

lemma μ (i : ℕ) : p.μ i z = 0 := by
  unfold Dark at h
  simp [Pulse.μ, Pulse.moment, h]

lemma C : p.C z = 0 := by rw [Pulse.C, h.μ, mul_zero]

lemma D : p.D z = 0 := by rw [Pulse.D, h.μ, mul_zero]

lemma U : p.U z = 0 := by rw [Pulse.U, h.μ, mul_zero]

lemma f_eq : p.f z = 0 := funext fun _ => by
  unfold Dark at h
  simp [Pulse.f, h]

omit h in
lemma of_f_eq (h : p.f z = 0) (hc : p.BaseRegular n z) : Dark p z := by
  intro u
  by_contra ne
  have ⟨_, hz⟩ := hc.support
  have hu := (hz.self_of_nhds u ne).1
  have e := congrFun h (√u)
  rw [Pulse.f, ite_eq_left (sqrt_pos.2 hu), sq_sqrt hu.le] at e
  exact mul_ne_zero hu.ne' ne e

end Dark

lemma Physical.dm_zero (h : Physical p n z) (hn : n ≠ 0) (d : Dark p z) :
    fderiv ℝ (schwarzMass p) z = 0 := by
  have y := h.dy_mass hn
  have k := h.K_mass hn
  rw [d.C, d.D, mul_zero, mul_zero, add_zero] at y
  rw [d.C, d.U, mul_zero, mul_zero, zero_div, add_zero, neg_zero] at k
  have ne := mul_ne_zero two_ne_zero h.nz
  have y' := (mul_eq_zero.mp y).resolve_left ne
  have k' := (mul_eq_zero.mp k).resolve_left ne
  rw [Pulse.dy] at y'
  rw [Pulse.K] at k'
  apply ContinuousLinearMap.ext
  rintro ⟨s,t⟩
  have e : (s,t) = s • ((1:ℝ), p.q z) + (t-s*p.q z) • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  rw [zero_apply, e, map_add, map_smul, map_smul, k', y',
    smul_zero, smul_zero, add_zero]

lemma constant_germ
    (h : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ fderiv ℝ f t = 0) :
    ∀ᶠ t in 𝓝 z, f t = f z := by
  obtain ⟨_, hε, H⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds z hε] with t ht
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball ..).isPreconnected
    (fun _ hx => (H hx).1.differentiableWithinAt) (fun _ hx => (H hx).2) ht
    (Metric.mem_ball_self hε)

lemma constant_mass (hn : n ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, Physical p n t ∧ Dark p t) :
    ∀ᶠ t in 𝓝 z, schwarzMass p t = schwarzMass p z :=
  constant_germ (h.mono fun _ hx => ⟨hx.1.cd_mass.differentiableAt (by exact_mod_cast hn),
    hx.1.dm_zero hn hx.2⟩)

/-! ## Null-coordinate charts -/

lemma cd_deriv {m n : ℕ∞ω} {x : ℝ} {b : ℝ → ℝ} (h : ContDiffAt ℝ n b x)
    (hm : m + 1 ≤ n) : ContDiffAt ℝ m (deriv b) x :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

namespace Lens

def pulledMass (W : Lens) (z : ℝ × ℝ) := W.mass (W.coords z)

def gain (W : Lens) (z : ℝ × ℝ) :=
  deriv (deriv W.s) z.2 / deriv W.s z.2 - W.p.k (W.coords z) * deriv W.s z.2

variable {W : Lens}

namespace Good

variable (h : W.Good n z)
include h

lemma pos : 0 < W.dn.h z :=
  mul_pos_of_neg_of_neg h.neg h.du_neg

lemma cd : ContDiffAt ℝ n W.coords z :=
  (h.cd_s.comp z contDiffAt_snd).prodMk h.cd_y

lemma cd_mass : ContDiffAt ℝ n W.pulledMass z :=
  h.smooth.cd_mass.comp z h.cd

lemma cd_ρ : ContDiffAt ℝ n W.dn.ρ z :=
  h.smooth.base.cd_R.comp z h.cd

lemma cd_h {k : ℕ} (le : k+1 ≤ n) : ContDiffAt ℝ k W.dn.h z := by
  have le' : (k : ℕ∞ω) + 1 ≤ n := by exact_mod_cast le
  exact ((cd_deriv h.cd_s le').comp z contDiffAt_snd).mul (cd_du h.cd_y le')

lemma hasDerivAt_s : HasDerivAt W.s (deriv W.s z.2) z.2 :=
  (differentiableAt_of_deriv_ne_zero h.neg.ne).hasDerivAt

lemma physical (ne : W.dn.ρ z ≠ 0) : Physical W.p n (W.coords z) :=
  ⟨(h.smooth.signed ne).1, (h.smooth.signed ne).2.1, ne⟩

lemma mass_eq (ne : W.dn.ρ z ≠ 0) :
    W.pulledMass z = schwarzMass W.p (W.coords z) := by
  unfold pulledMass
  have e := (h.physical ne).mass_eq
  rw [(h.smooth.signed ne).2.2] at e
  apply mul_right_cancel₀ (show W.p.R (W.coords z) ≠ 0 from ne)
  rarith [e]

lemma dark_iff : W.dn.φ z = 0 ↔ Dark W.p (W.coords z) := by
  refine ⟨fun d => Dark.of_f_eq (funext fun x => ?_) h.smooth.base, fun d => ?_⟩
  · have e := congrFun d (-(x * deriv W.s z.2) / 2)
    change W.p.f (W.coords z) (-2 * _ / deriv W.s z.2) = 0 at e
    have : -2 * (-(x * deriv W.s z.2) / 2) / deriv W.s z.2 = x :=
      (div_eq_iff h.neg.ne).mpr (by rarith)
    rw [this] at e
    exact e
  · exact funext fun _ => congrFun d.f_eq _

variable (hn : n ≠ 0)
include hn

lemma d_u : HasDerivAt (fun u => W.coords (u,z.2)) (0, du W.y z) z.1 :=
  (hasDerivAt_const _ (W.s z.2)).prodMk
    (hasDerivAt_du (h.cd_y.differentiableAt (by exact_mod_cast hn)))

lemma d_v : HasDerivAt (fun v => W.coords (z.1,v))
    (deriv W.s z.2, W.p.q (W.coords z) * deriv W.s z.2) z.2 :=
  h.hasDerivAt_s.prodMk
    (h.flow ▸ hasDerivAt_dv (h.cd_y.differentiableAt (by exact_mod_cast hn)))

lemma d_y (d : DifferentiableAt ℝ f (W.coords z)) :
    HasDerivAt (fun u => f (W.coords (u,z.2))) (du W.y z * Pulse.dy f (W.coords z)) z.1 := by
  have H := along W.p (h.d_u hn) d
  rw [zero_mul, zero_mul, sub_zero, zero_add] at H
  exact H

lemma d_K (d : DifferentiableAt ℝ f (W.coords z)) :
    HasDerivAt (fun v => f (W.coords (z.1,v))) (deriv W.s z.2 * W.p.K f (W.coords z)) z.2 := by
  have H := along W.p (h.d_v hn) d
  simp only [Prod.mk.eta] at H
  rw [mul_comm (W.p.q _), sub_self, zero_mul, add_zero] at H
  exact H

lemma du_ρ (ne : W.dn.ρ z ≠ 0) :
    du W.dn.ρ z = du W.y z * (-W.p.l (W.coords z) * W.dn.ρ z) := by
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hp := h.physical ne
  have e := h.d_y hn (hp.cd_R.differentiableAt nn)
  rw [hp.dy_R] at e
  exact (hasDerivAt_du (h.cd_ρ.differentiableAt nn)).unique e

lemma dv_ρ (ne : W.dn.ρ z ≠ 0) :
    dv W.dn.ρ z = deriv W.s z.2 * (W.p.P (W.coords z) * W.dn.ρ z) := by
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hp := h.physical ne
  have e := h.d_K hn (hp.cd_R.differentiableAt nn)
  rw [hp.K_R, sub_zero] at e
  exact (hasDerivAt_dv (h.cd_ρ.differentiableAt nn)).unique e

lemma jac_times (ne : W.dn.ρ z ≠ 0) (dv_ne : dv W.dn.ρ z ≠ 0) :
    W.dn.jac z * (W.p.P (W.coords z) * W.dn.ρ z) = -du W.y z := by
  have e : W.dn.jac z * dv W.dn.ρ z = -(deriv W.s z.2 * du W.y z) :=
    div_mul_cancel₀ _ dv_ne
  rw [h.dv_ρ hn ne] at e
  apply mul_left_cancel₀ h.neg.ne
  rarith [e]

lemma du_eq (ne : W.dn.ρ z ≠ 0) (dv_ne : dv W.dn.ρ z ≠ 0) :
    du W.dn.ρ z =
      W.dn.jac z * (1 - 2 * W.pulledMass z * W.dn.ρ z) * W.dn.ρ z ^ 2 / 2 := by
  have e : W.p.A (W.coords z) = 1 - 2 * W.pulledMass z * W.dn.ρ z :=
    (h.smooth.signed ne).2.2
  rw [← e, Pulse.A, h.du_ρ hn ne]
  rarith [h.jac_times hn ne dv_ne * (W.p.l (W.coords z) * W.dn.ρ z)]

end Good

lemma transverse (hw : ∀ᶠ t in 𝓝 z, W.Good n t) (hn : 2 ≤ n) :
    HasDerivAt (fun v => du W.y (z.1,v))
      (-du W.y z * W.p.k (W.coords z) * deriv W.s z.2) z.2 := by
  have h := hw.self_of_nhds
  have n0 : n ≠ 0 := by omega
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast n0
  have cd := h.cd_y.of_le (show (2 : ℕ∞ω) ≤ n by exact_mod_cast hn)
  have dy := h.d_y n0 (h.smooth.base.cd_q.differentiableAt nn)
  rw [h.smooth.law.dy_q, mul_neg, ← neg_mul] at dy
  have dh := hasDerivAt_du ((cd_dv (m := 1) cd le_rfl).differentiableAt (by decide))
  have eq := dh.unique ((dy.mul_const (deriv W.s z.2)).congr_of_eventuallyEq
    (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hw).mono (fun _ hz => hz.flow)))
  have dh' := hasDerivAt_dv ((cd_du (m := 1) cd le_rfl).differentiableAt (by decide))
  rwa [comm cd, eq] at dh'

lemma dv_h (hw : ∀ᶠ t in 𝓝 z, W.Good n t) (hn : 2 ≤ n) :
    dv W.dn.h z = W.gain z * W.dn.h z := by
  have h := hw.self_of_nhds
  have cd := cd_deriv (m := 1) h.cd_s (show (2 : ℕ∞ω) ≤ n by exact_mod_cast hn)
  have dy := (cd.differentiableAt (by decide)).hasDerivAt.mul (transverse hw hn)
  have dh := hasDerivAt_dv ((h.cd_h (k := 1) hn).differentiableAt (by decide))
  rw [dh.unique dy]
  simp only [gain, DN.h, dn]
  rarith [div_mul_cancel₀ (deriv (deriv W.s) z.2) h.neg.ne * (du W.y z)]

lemma cd_jac {k : ℕ} (h : W.Good n z) (le : k+1 ≤ n) (dv_ne : dv W.dn.ρ z ≠ 0) :
    ContDiffAt ℝ k W.dn.jac z :=
  (h.cd_h le).neg.div (cd_dv h.cd_ρ (by exact_mod_cast le)) dv_ne

private lemma d_PR (h : W.Good n z) (n0 : n ≠ 0)
    (ne : W.dn.ρ z ≠ 0) (dark : Dark W.p (W.coords z)) :
    HasDerivAt (fun v => W.p.P (W.coords (z.1,v)) * W.dn.ρ (z.1,v))
      (-(W.p.P (W.coords z) * W.dn.ρ z) * W.p.k (W.coords z) * deriv W.s z.2) z.2 := by
  have hp := h.physical ne
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast n0
  have H := (h.d_K n0 (hp.cd_P.differentiableAt nn)).mul
    (h.d_K n0 (hp.cd_R.differentiableAt nn))
  rw [hp.K_R, hp.K_P, dark.U] at H
  simp only [DN.ρ, dn]
  convert! H using 1
  simp only [Prod.mk.eta]
  rarith

private lemma dv_jac (hn : 2 ≤ n)
    (hw : ∀ᶠ t in 𝓝 z, W.Good n t ∧ dv W.dn.ρ t ≠ 0 ∧ W.dn.ρ t ≠ 0)
    (dark : Dark W.p (W.coords z)) : dv W.dn.jac z = 0 := by
  obtain ⟨h, dv_ne, ne⟩ := hw.self_of_nhds
  have n0 : n ≠ 0 := by omega
  have dj := hasDerivAt_dv ((cd_jac (k := 1) h hn dv_ne).differentiableAt (by decide))
  have H := dj.mul (d_PR h n0 ne dark)
  have H' := (transverse (hw.mono (fun _ hx => hx.1)) hn).neg
  have e := H.unique (H'.congr_of_eventuallyEq
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hw).mono fun _ hx =>
      hx.1.jac_times n0 hx.2.2 hx.2.1))
  simp only [Prod.mk.eta] at e
  apply mul_right_cancel₀ (mul_ne_zero_iff.mp (by rwa [← h.dv_ρ n0 ne])).2
  rarith [e, h.jac_times n0 ne dv_ne * (W.p.k (W.coords z) * deriv W.s z.2)]

private lemma dm_zero (n0 : n ≠ 0) (hw : ∀ᶠ t in 𝓝 z, W.Good n t ∧ W.dn.ρ t ≠ 0)
    (dark : Dark W.p (W.coords z)) :
    fderiv ℝ W.pulledMass z = 0 := by
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast n0
  obtain ⟨h, ne⟩ := hw.self_of_nhds
  have hp := h.physical ne
  have e : W.pulledMass =ᶠ[𝓝 z] schwarzMass W.p ∘ W.coords :=
    hw.mono fun _ hx => hx.1.mass_eq hx.2
  rw [e.fderiv_eq, fderiv_comp z (hp.cd_mass.differentiableAt nn)
    (h.cd.differentiableAt nn), hp.dm_zero n0 dark]
  rfl

private lemma vacuum_point (hn : 3 ≤ n)
    (hw : ∀ᶠ t in 𝓝 z, W.Good n t ∧ dv W.dn.ρ t < 0 ∧ W.dn.φ t = 0) :
    W.dn.Vacuum 2 (W.pulledMass z) z ∧
      DifferentiableAt ℝ W.pulledMass z ∧ fderiv ℝ W.pulledMass z = 0 := by
  obtain ⟨h, hv, d⟩ := hw.self_of_nhds
  have n0 : n ≠ 0 := by omega
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast n0
  have le : (2 : ℕ∞ω) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have c := h.cd_ρ.of_le le
  have j := cd_jac (k := 2) h hn hv.ne
  -- points away from Scri with a margin also away from Scri
  have fr : ∃ᶠ t in 𝓝 z, ∀ᶠ u in 𝓝 t, W.Good n u ∧ Dark W.p (W.coords u) ∧
      dv W.dn.ρ u ≠ 0 ∧ W.dn.ρ u ≠ 0 := by
    refine ((frequently_ne hv.ne).and_eventually (eventually_eventually_nhds.mpr hw)).mono ?_
    rintro t ⟨ne, ht⟩
    filter_upwards [ht, ht.self_of_nhds.1.cd_ρ.continuousAt.eventually_ne ne] with u hu hz
    exact ⟨hu.1, hu.1.dark_iff.mp hu.2.2, hu.2.1.ne, hz⟩
  refine ⟨⟨h.cd_h hn, c, h.pos, hv, d, ?_, ?_⟩, h.cd_mass.differentiableAt nn, ?_⟩
  · have cr := c.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (cd_du (m := 1) c le_rfl).continuousAt
      (((j.continuousAt.mul (continuousAt_const.sub
        ((continuousAt_const.mul h.cd_mass.continuousAt).mul cr))).mul (cr.pow 2)).div_const _) ?_
    refine fr.mono fun t ht => ?_
    obtain ⟨ht, _, v, r⟩ := ht.self_of_nhds
    exact ht.du_eq n0 r v
  · exact tendsto_nhds_unique_of_frequently_eq (cd_dv (m := 1) j le_rfl).continuousAt
      tendsto_const_nhds (fr.mono fun _ ht => dv_jac (by omega)
        (ht.mono fun _ hx => ⟨hx.1,hx.2.2⟩) ht.self_of_nhds.2.1)
  · exact tendsto_nhds_unique_of_frequently_eq (h.cd_mass.continuousAt_fderiv nn)
      tendsto_const_nhds (fr.mono fun _ ht => dm_zero n0
        (ht.mono fun _ hx => ⟨hx.1,hx.2.2.2⟩) ht.self_of_nhds.2.1)

lemma clear (hn : 3 ≤ n)
    (hw : ∀ᶠ t in 𝓝 z, W.Good n t ∧ dv W.dn.ρ t < 0 ∧ W.dn.φ t = 0) :
    W.dn.Clear (W.pulledMass z) z := by
  have f := (eventually_eventually_nhds.mpr hw).mono (fun _ => vacuum_point hn)
  filter_upwards [f, constant_germ (f.mono fun _ => And.right)] with t ht e
  rw [← e]
  exact ht.1

namespace Presents

variable {F G : DN} (h : W.Presents n F z)
include h

lemma eq : F =ᶠ[𝓝 z] W.dn := h.1

lemma good : W.Good n z := h.2.self_of_nhds

lemma eventually : ∀ᶠ t in 𝓝 z, W.Presents n F t :=
  h.eq.eventuallyEq_nhds.and (eventually_eventually_nhds.mpr h.2)

lemma congr (e : G =ᶠ[𝓝 z] F) : W.Presents n G z :=
  ⟨e.trans h.eq, h.2⟩

lemma cd_h {k : ℕ} (le : k+1 ≤ n) : ContDiffAt ℝ k F.h z :=
  (h.good.cd_h le).congr_of_eventuallyEq (DN.eq_h h.eq)

lemma cd_ρ : ContDiffAt ℝ n F.ρ z :=
  h.good.cd_ρ.congr_of_eventuallyEq (DN.eq_ρ h.eq)

lemma clear (hn : 3 ≤ n) (hv : dv F.ρ z < 0) (dark : ∀ᶠ t in 𝓝 z, F.φ t = 0) :
    F.Clear (W.pulledMass z) z := by
  have le : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (Lens.clear hn ?_).congr h.eq
  filter_upwards [h.eventually, dark, (cd_dv (m := 0) h.cd_ρ le).continuousAt.eventually
    (gt_mem_nhds hv)] with x hx d hv
  exact ⟨hx.good, (dv_congr (DN.eq_ρ hx.eq)).symm.trans_lt hv,
    (DN.eq_φ hx.eq).eq_of_nhds.symm.trans d⟩

end Presents
end Lens

/-! ## Non-axis regularity helpers -/

namespace DN

variable {F G : DN}

lemma regular_vacuum {m : ℝ} (h : ∀ᶠ t in 𝓝 z, F.Vacuum n m t) : F.Regular n z :=
  ⟨h.self_of_nhds.dv_neg, .inr ⟨m,h⟩⟩

namespace Regular

variable (h : F.Regular n z)
include h

lemma neg : dv F.ρ z < 0 := h.1

lemma cd_h {k : ℕ} (le : k+1 ≤ n) : ContDiffAt ℝ k F.h z := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · exact p.cd_h le
  · exact v.self_of_nhds.cd_h.of_le (by exact_mod_cast (show k ≤ n by omega))

lemma cd_ρ : ContDiffAt ℝ n F.ρ z := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · exact p.cd_ρ
  · exact v.self_of_nhds.cd_ρ

lemma pos : 0 < F.h z := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · rw [(eq_h p.eq).eq_of_nhds]
    exact p.good.pos
  · exact v.self_of_nhds.pos

lemma eventually (hn : 1 ≤ n) : ∀ᶠ x in 𝓝 z, F.Regular n x := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · exact (((cd_dv (m := 0) h.cd_ρ (by simpa using hn)).continuousAt.eventually
      (gt_mem_nhds h.neg)).and p.eventually).mono fun _ hx => ⟨hx.1, .inl ⟨_,hx.2⟩⟩
  · exact (eventually_eventually_nhds.mpr v).mono fun _ => regular_vacuum

lemma congr (e : G =ᶠ[𝓝 z] F) : G.Regular n z := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · exact ⟨(dv_congr (eq_ρ e)).trans_lt h.neg, .inl ⟨_, p.congr e⟩⟩
  · exact regular_vacuum ((v.and e.eventuallyEq_nhds).mono fun _ hx => hx.1.congr hx.2)

lemma exists_clear (hn : 3 ≤ n) (d : ∀ᶠ x in 𝓝 z, F.φ x = 0) : ∃ m, F.Clear m z := by
  rcases h.2 with ⟨_, p⟩|⟨_, v⟩
  · exact ⟨_, p.clear hn h.neg d⟩
  · exact ⟨_, clear (by omega) v⟩

end Regular

variable {T : ℝ}

lemma Good.congr (h : F.Good n T z) (e : G =ᶠ[𝓝 z] F) : G.Good n T z where
  regular := h.regular.congr e
  pos hv := by rw [(eq_ρ e).eq_of_nhds]; exact h.pos hv
  scri := by
    filter_upwards [h.scri,
      (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := z.2))).eventually (eq_ρ e)]
      with u h₁ h₂ he
    subst T
    exact h₂.trans (h₁ rfl)

lemma Axis.congr {v : ℝ} (h : F.Axis n T v) (e : G =ᶠ[𝓝 (v,v)] F) : G.Axis n T v := by
  obtain ⟨_, c, d, p, q, g⟩ := h
  exact ⟨_, c,d,p,q,(e.and g).mono (fun _ hx hv => hx.1.trans (hx.2 hv))⟩

end DN

/-! ## Chart inversion -/

namespace Lens.Good

variable {W : Lens} (h : W.Good n z) (hn : n ≠ 0)
include h hn

lemma jac (a b : ℝ) :
    fderiv ℝ W.coords z (a,b) =
      (b * deriv W.s z.2, a * du W.y z + b * (W.p.q (W.coords z) * deriv W.s z.2)) := by
  have dh := (h.cd.differentiableAt (by exact_mod_cast hn)).hasFDerivAt
  have hu := (dh.comp_hasDerivAt (l := W.coords) _ ((hasDerivAt_id' z.1).prodMk
    (hasDerivAt_const _ z.2))).unique (h.d_u hn)
  have hv := (dh.comp_hasDerivAt (l := W.coords) _ ((hasDerivAt_const _ z.1).prodMk
    (hasDerivAt_id' z.2))).unique (h.d_v hn)
  rw [show (a,b) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, hu, hv]
  ext <;> simp

lemma injective : Function.Injective (fderiv ℝ W.coords z) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ e
  rw [h.jac hn, h.jac hn, Prod.mk.injEq] at e
  have eb := mul_right_cancel₀ h.neg.ne e.1
  subst b'
  exact Prod.ext (mul_right_cancel₀ h.du_neg.ne (add_right_cancel e.2)) rfl

lemma inverse : ∃ J, ContDiffAt ℝ n J (W.coords z) ∧
    (∀ᶠ x in 𝓝 z, J (W.coords x) = x) ∧
    (∀ᶠ t in 𝓝 (W.coords z), W.coords (J t) = t) := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ W.coords z).toLinearMap
    (h.injective hn)).toContinuousLinearEquiv
  have nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have dh : HasStrictFDerivAt W.coords (e : _ →L[ℝ] _) z :=
    h.cd.hasStrictFDerivAt nn
  exact ⟨_, h.cd.to_localInverse dh.hasFDerivAt nn, dh.eventually_left_inverse,
    dh.eventually_right_inverse⟩

end Lens.Good

/-! ## Reverse chart in vacuum

Even signed Schwarzschild data are covered by a product chart. Here
we take a retarded time as first coordinate, so we must apply the lens
to the reversed orientation. This lets the chart geometry criteria cover
the vacuum alternative in `DN.Regular`, including at Scri.
-/

def flip (t : ℝ × ℝ) := (-t.2, -t.1)

@[simp] lemma flip_flip (z) : flip (flip z) = z := by simp [flip]

lemma cd_flip {k : ℕ∞ω} : ContDiff ℝ k flip :=
  contDiff_snd.neg.prodMk contDiff_fst.neg

lemma du_flip (h : DifferentiableAt ℝ f (flip z)) :
    du (f ∘ flip) z = -dv f (flip z) := by
  have h' := hasDerivAt_du (h.comp z ((cd_flip (k := 1)).differentiable (by decide) z))
  have d := (hasDerivAt_dv h).comp z.1 (hasDerivAt_id' z.1).neg
  exact (h'.unique d).trans (mul_neg_one _)

lemma dv_flip (h : DifferentiableAt ℝ f (flip z)) :
    dv (f ∘ flip) z = -du f (flip z) := by
  have h' := hasDerivAt_dv (h.comp z ((cd_flip (k := 1)).differentiable (by decide) z))
  have d := (hasDerivAt_du h).comp z.2 (hasDerivAt_id' z.2).neg
  exact (h'.unique d).trans (mul_neg_one _)

namespace Retreat

variable (m : ℝ)

def q (y : ℝ) := -(y^2/2 + m*(y^2*y))
def k (y : ℝ) := y + 3*m*y^2
def R (y : ℝ) := -y
def l (y : ℝ) := -(1/y)
def P (y : ℝ) := -(y/2 + m*y^2)

def pulse : Pulse := ⟨q m ∘ Prod.snd, k m ∘ Prod.snd, R ∘ Prod.snd, l ∘ Prod.snd,
  P m ∘ Prod.snd, fun _ => 0⟩

lemma dark (z) : Dark (pulse m) z := fun _ => rfl

lemma base : (pulse m).BaseRegular n z where
  cd_q := (((contDiffAt_snd.pow 2).div_const 2).add
    (contDiffAt_const.mul ((contDiffAt_snd.pow 2).mul contDiffAt_snd))).neg
  cd_k := contDiffAt_snd.add (contDiffAt_const.mul (contDiffAt_snd.pow 2))
  cd_R := contDiffAt_snd.neg
  cd_gas _ := contDiffAt_const
  support := ⟨1, .of_forall (fun _ _ h => False.elim (h rfl))⟩

private lemma derivs {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a z.2) :
    Pulse.dy (g ∘ Prod.snd) z = a ∧
    (pulse m).K (g ∘ Prod.snd) z = (pulse m).q z * a := by
  rw [Pulse.dy, Pulse.K, (hg.hasFDerivAt.comp z (hasFDerivAt_snd ..)).fderiv]
  simp

lemma law : (pulse m).Law 0 z where
  dy_q := by
    refine (derivs m (g := q m) ?_).1
    have d := hasDerivAt_id' z.2
    convert! (((d.pow 2).div_const 2).add (((d.pow 2).mul d).const_mul m)).neg using 1
    simp [pulse, k]
    rarith
  transport u := by simp [pulse]

lemma smooth : SmoothPulse (pulse m) n (fun _ => m) z := by
  refine ⟨base m, law m, contDiffAt_const, fun nz => ?_⟩
  have ne : z.2 ≠ 0 := neg_ne_zero.mp nz
  have A : (pulse m).A z = 1 + 2*m*z.2 := by
    simp only [Pulse.A, pulse, Function.comp_apply, l, P]
    field_simp
  refine ⟨⟨base m, (contDiffAt_const.div contDiffAt_snd ne).neg,
    ((contDiffAt_snd.div_const 2).add (contDiffAt_const.mul (contDiffAt_snd.pow 2))).neg⟩,
    ?_, A.trans (by simp [pulse, R])⟩
  have d := hasDerivAt_id' z.2
  have dk := derivs m (g := k m) (d.add ((d.pow 2).const_mul _))
  have dR := derivs m (g := R) d.neg
  have dl := derivs m (g := l) (((hasDerivAt_const _ 1).div d ne).neg)
  have dP := derivs m (g := P m) (((d.div_const 2).add ((d.pow 2).const_mul m)).neg)
  refine ⟨⟨law m, dk.1.trans ?_, dR.1.trans ?_, dl.1.trans ?_, dP.1.trans ?_⟩,
    ⟨dR.2.trans ?_, dl.2.trans ?_, dP.2.trans ?_⟩⟩
  all_goals
    try simp only [A, (dark m z).D, (dark m z).C, (dark m z).U]
  all_goals
    simp [pulse, k, q, R, l, P]
    first | rarith | field_simp <;> rarith

end Retreat

namespace DN

variable {F : DN} {m : ℝ} {s : ℝ → ℝ}

def retreat (F : DN) (m : ℝ) (s : ℝ → ℝ) : Lens :=
  ⟨Retreat.pulse m, fun _ => m, s, fun t => -F.ρ (flip t)⟩

private lemma fit (h : F.Vacuum n m (flip z)) (hn : n ≠ 0)
    (cd : ContDiffAt ℝ n s z.2) (d : deriv s z.2 = -F.jac (flip z)) :
    (F ∘ flip) z = (F.retreat m s).dn z ∧ (F.retreat m s).Good n z := by
  let W := F.retreat m s
  have c := h.cd_ρ.differentiableAt (by exact_mod_cast hn)
  have u : du W.y z = dv F.ρ (flip z) := by
    rw [show W.y = -(F.ρ ∘ flip) from rfl, du, fderiv_neg, neg_apply]
    rw [← du, du_flip c, neg_neg]
  have v : dv W.y z = du F.ρ (flip z) := by
    rw [show W.y = -(F.ρ ∘ flip) from rfl, dv, fderiv_neg, neg_apply]
    rw [← dv, dv_flip c, neg_neg]
  change deriv W.s z.2 = _ at d
  refine ⟨Pixel.ext ?_ ?_ ?_, cd, (h.cd_ρ.comp z cd_flip.contDiffAt).neg,
    d.trans_lt (neg_neg_of_pos h.jac_pos), u.trans_lt h.dv_neg, ?_, Retreat.smooth m⟩
  · change F.h (flip z) = deriv W.s z.2 * du W.y z
    rw [d, u, neg_mul, h.jac_mul, neg_neg]
  · exact (neg_neg (F.ρ (flip z))).symm
  · refine h.dark.trans (funext fun a => ?_)
    exact (congrFun (Retreat.dark m (W.coords z)).f_eq (-2 * a / deriv s z.2)).symm
  · change dv W.y z = Retreat.q m (-F.ρ (flip z)) * deriv W.s z.2
    rw [v, h.du_eq, Retreat.q, d]
    rarith

lemma presents_flip (hn : 2 ≤ n) (h : ∀ᶠ t in 𝓝 z, F.Vacuum n m t) :
    ∃ W : Lens, W.Presents n (F ∘ flip) (flip z) := by
  obtain _|k := n
  · omega
  have c := h.self_of_nhds.cd_jac (k := k) le_rfl
  have c' : ContDiffAt ℝ k (fun x => -F.jac (-x,z.2)) (-z.1) := by
    apply ContDiffAt.neg
    exact (show ContDiffAt ℝ k F.jac (- -z.1,z.2) by simpa).comp
      (f := fun x => (-x,z.2)) (-z.1)
      (contDiffAt_id.neg.prodMk contDiffAt_const)
  obtain ⟨s, cd, _, d⟩ := exists_primitive c' 0
  have f : Tendsto flip (𝓝 (flip z)) (𝓝 z) := by
    simpa only [flip_flip] using (cd_flip (k := 1)).continuous.tendsto (flip z)
  have g : Tendsto Prod.snd (𝓝 (flip z)) (𝓝 (-z.1)) := continuousAt_snd
  refine ⟨F.retreat m s, eventually_and.mp ?_⟩
  filter_upwards [f.eventually h, g.eventually (cd.eventually (by simp)), g.eventually d,
    f.eventually (clear hn h).independent_jac] with t ht ct dt e
  exact fit ht (by omega) ct (dt.trans (congrArg Neg.neg e.symm))

end DN

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
