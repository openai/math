module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
Scaled jets used to black out a gravitational wave near the centre
(ADS, knobs; SB ADb2).

* `W` is an algebra of jets with amplitudes and weights (frequency scales).
* `Tame` means unit amplitude and frequency on the entire sphere.
* `Tame.at_double`: a 2-power gain near a double zero.
* `cut_W`: sharp cutoff bounds.
* `erase_double`, `Tame.erase`: remove the 1-jet of a symmetric tracefree
  tensor modulo conformal gradients. This will let us modify a free wave's
  transverse-traceless data at the level of a potential, before applying
  a Cotton operator (order 3): at scale R the cost in sup norm is only like
  1/R times the input cost. Good enough to make the change small in L².

All smooth orders are standard. No need to saturate: the operators
we use on nonstandard families are already given by explicit formulas
or the ordinary real theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.Auction
open Ultra _root_.Filter
open scoped _root_.ContDiff Topology FastInstances

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Scaled frame derivatives at q; smooth on the whole sphere. No
inclusion of lower orders here so product bounds are straightforward. -/
structure W (b : Budget) (s A : Hy ℝ) (q : Hy S3) (f : Hy (S3 → E)) : Prop where
  smooth : Ev (Cm S3 ∞ f)
  bound (l : List (Fin 3)) : ‖Qderivs l f q‖ ≲[b] s ^ l.length * A

variable {b b' : Budget} {s t A B : Hy ℝ} {q : Hy S3}
  {f f' : Hy (S3 → E)} {g : Hy (S3 → F)}

theorem W.norm (h : W b s A q f) : ‖f q‖ ≲[b] A := by
  simpa only [Qderivs, frDs_nil, List.length_nil, pow_zero, one_mul] using h.bound []

-- Some short bound manipulations.

theorem switch {a a' r : Hy ℝ} (h : a ≲[b] r) (he : Ev (a = a')) : a' ≲[b] r :=
  Budget.Bound.trans (b.of_bound (.of_abs_le (he.mono fun e => by rw [e]))) h

theorem smaller {a a' r : Hy ℝ} (h : a ≲[b] r) (hle : Ev (0 ≤ a' ∧ a' ≤ a)) : a' ≲[b] r :=
  Budget.Bound.trans (b.of_bound (.of_abs_le (hle.mono fun e =>
    (abs_of_nonneg e.1).le.trans (e.2.trans (le_abs_self _))))) h

theorem W.congr (h : W b s A q f) (he : Ev (f = f')) : W b s A q f' where
  smooth := by filter_upwards [h.smooth, he] with _ h he using he ▸ h
  bound l := switch (h.bound l) (he.mono fun e => by rw [e])

theorem W.mono (h : W b s A q f) (hle : b ≤ b') : W b' s A q f :=
  ⟨h.smooth, fun l => (h.bound l).mono hle⟩

theorem W.weaken (h : W b s A q f) (hs : s ≲[b] t) (ha : A ≲[b] B) : W b t B q f :=
  ⟨h.smooth, fun l => (h.bound l).trans (.mul (by aprice [hs]) ha)⟩

theorem W.grow (h : W b s A q f) (ha : A ≲[b] B) : W b s B q f :=
  h.weaken (.refl _) ha

omit [NormedSpace ℝ E] in
theorem add_bound {x y : Hy E} (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A) :
    ‖x + y‖ ≲[b] A :=
  smaller (a := ‖x‖ + ‖y‖) (by aprice [hx, hy]) (.of_forall ⟨norm_nonneg _, norm_add_le ..⟩)

omit [NormedSpace ℝ E] in
theorem sum_bound {ι : Type} {u : Hy (ι → E)} (S : Finset ι)
    (h : ∀ i ∈ S, ‖u i‖ ≲[b] A) : ‖∑ i ∈ S, u i‖ ≲[b] A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    aprice []
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_bound (h _ (by simp)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem times_bound (c : ℝ) {x : Hy ℝ} (h : x ≲[b] A) : c * x ≲[b] A := by
  aprice [h]

theorem W.const {x : Hy E} (h : ‖x‖ ≲[b] A) : W b s A q (fun _ => x) where
  smooth := .of_forall cm_const
  bound l := by
    by_cases hl : l = []
    · subst l
      simpa only [Qderivs, frDs_nil, List.length_nil, pow_zero, one_mul] using h
    simp only [Qderivs, frDs_const _ hl, Pi.zero_apply, norm_zero]
    aprice []

theorem W.zero : W b s A q (fun _ => (0 : E)) :=
  .const (by simp only [norm_zero]; aprice [])

theorem W.clm (hf : W b s A q f) (L : E →L[ℝ] F) :
    W b s A q (fun x => L (f x)) where
  smooth := hf.smooth.mono fun h => h.postcomp L.contDiff
  bound l := by
    refine smaller (times_bound ‖L‖ (hf.bound l)) ?_
    filter_upwards [hf.smooth] with _ h
    unfold Qderivs
    rw [S3.isDFrame.frDs_clm l ((h q).order _)]
    exact ⟨norm_nonneg _, L.le_opNorm _⟩

theorem W.add (hf : W b s A q f) (hg : W b s A q f') :
    W b s A q (fun x => f x + f' x) where
  smooth := by filter_upwards [hf.smooth, hg.smooth] with _ h k using h.add k
  bound l := by
    refine switch (add_bound (hf.bound l) (hg.bound l)) ?_
    filter_upwards [hf.smooth, hg.smooth] with _ h k
    unfold Qderivs
    rw [S3.isDFrame.frDs_add l ((h q).order _) ((k q).order _)]

theorem W.neg (hf : W b s A q f) : W b s A q (fun x => - f x) :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

theorem W.sub (hf : W b s A q f) (hg : W b s A q f') :
    W b s A q (fun x => f x - f' x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem W.D (hf : W b s A q f) (i : Fin 3) :
    W b s (s * A) q (Qderiv i f) where
  smooth := hf.smooth.mono fun h => h.Qderiv _
  bound l := by
    simpa [Qderivs, Qderiv, frDs_append, frDs_cons, frDs_nil, pow_succ, mul_assoc] using hf.bound (l ++ [i])

theorem W.bilin (hf : W b s A q f) (hg : W b s B q g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    W b s (A * B) q (fun x => L (f x) (g x)) where
  smooth := by
    filter_upwards [hf.smooth, hg.smooth] with _ h k using (h.postcomp L.contDiff).clm_apply k
  bound l := by
    let u : Hy (FrSplit l → G) := fun k => L (Qderivs k.left f q) (Qderivs k.right g q)
    refine switch (sum_bound (u := u) Finset.univ ?_) ?_
    · intro k _
      have h := (times_bound ‖L‖ (hf.bound k.left)).mul (hg.bound k.right)
      refine smaller (h.trans ?_) (.of_forall ⟨norm_nonneg _, L.le_opNorm₂ ..⟩)
      apply b.of_bound
      apply Bound.of_abs_le
      exact .of_forall (by intro; rw [mul_mul_mul_comm, ← pow_add, k.length_add])
    · filter_upwards [hf.smooth, hg.smooth] with _ h k
      unfold Qderivs
      rw [S3.isDFrame.frDs_bilin l ((h q).order _) ((k q).order _)]

theorem W.smul {u : Hy (S3 → ℝ)} (hu : W b s A q u) (hf : W b s B q f) :
    W b s (A * B) q (fun x => u x • f x) :=
  hu.bilin hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem W.sum {ι : Type} {u : Hy (ι → S3 → E)} (S : Finset ι)
    (hu : ∀ i ∈ S, W b s A q (u i)) :
    W b s A q (fun x => ∑ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu _ (by simp)).add (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))

theorem W.pi {ι : Type} [Fintype ι] {v : Hy (S3 → ι → E)}
    (h : ∀ i, W b s A q (fun x => v x i)) : W b s A q v := by
  classical
  let L := ContinuousLinearMap.single ℝ (fun _ : ι => E)
  refine (W.sum (u := fun i x => L i (v x i)) Finset.univ
    (fun i _ => (h i).clm (L i))).congr (.of_forall ?_)
  intro
  funext x i
  simp [L, Pi.single_apply]

/-- All jets bounded on the sphere (within the budget). -/
def Tame (b : Budget) (f : Hy (S3 → E)) : Prop :=
  ∀ q : Hy S3, W b 1 1 q f

theorem Tame.smooth (h : Tame b f) : Ev (Cm S3 ∞ f) :=
  (h 1).smooth

theorem Tame.D (h : Tame b f) (i : Fin 3) : Tame b (Qderiv i f) := fun q => by
  simpa only [mul_one] using (h q).D i

theorem Tame.jet (h : Tame b f) (n : ℕ) (q : Hy S3) :
    qNorm n f q ≲[b] 1 := by
  induction n generalizing f with
  | zero => simpa only [qNorm, frNorm_zero] using (h q).norm
  | succ n ih =>
    let a : Hy (Fin 3 → ℝ) := fun i => qNorm n (Qderiv i f) q
    have ht : ‖∑ i, a i‖ ≲[b] 1 := by
      refine sum_bound _ fun i _ => switch (ih (h.D i)) ?_
      exact .of_forall (Real.norm_of_nonneg frNorm_nonneg).symm
    refine smaller (a := ‖f q‖ + ∑ i, a i) (by aprice [ht, (h q).norm]) ?_
    apply Ev.of_forall
    intro
    have ha (i) : 0 ≤ a i := frNorm_nonneg
    refine ⟨frNorm_nonneg, frNorm_succ_le_iff.mpr ⟨?_, fun i => ?_⟩⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ha i)
    · exact (Finset.single_le_sum (f := a) (fun i _ => ha i) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (norm_nonneg _))

theorem Tame.sup (h : Tame b f) (n : ℕ) : qSup n f Set.univ ≲[b] 1 := by
  obtain ⟨c, hc, hp, he⟩ := b.uniform (fun _ => True) (qNorm n f) (fun _ => 1)
    (fun q _ => h.jet n q)
  refine b.of_at hc ?_
  filter_upwards [hp, he] with _ hp he
  rw [abs_of_nonneg frSup_nonneg]
  exact frSup_le (mul_nonneg hp.le (abs_nonneg _)) (fun q _ => (le_abs_self _).trans (he q trivial))

theorem jet_sup {f : S3 → E} (hf : Cm S3 ∞ f) (n : ℕ) (q : S3) :
    qNorm n f q ≤ qSup n f Set.univ :=
  S3.isDFrame.frNorm_le_frSup isCompact_univ (fun x _ => (hf x).order _) (Set.mem_univ q)

theorem W.of_jet (hf : Ev (Cm S3 ∞ f)) (h : ∀ n : ℕ, qNorm n f q ≲[b] s ^ n * A) :
    W b s A q f :=
  ⟨hf, fun _ => smaller (h _) (.of_forall ⟨norm_nonneg _, norm_frDs_le_frNorm le_rfl⟩)⟩

theorem Tame.of_jet (hf : Ev (Cm S3 ∞ f)) (h : ∀ n (q : Hy S3), qNorm n f q ≲[b] 1) :
    Tame b f :=
  fun q => .of_jet hf fun n => by simpa only [one_pow, mul_one] using h n q

theorem Tame.of_sup (hf : Ev (Cm S3 ∞ f)) (h : ∀ n, qSup n f Set.univ ≲[b] 1) :
    Tame b f :=
  .of_jet hf fun n _ => smaller (h n) (hf.mono fun k => ⟨frNorm_nonneg, jet_sup k ..⟩)

theorem Tame.fixed {u : S3 → E} (h : Cm S3 ∞ u) : Tame b u :=
  .of_sup (.of_forall h) fun _ => b.bound_one.mpr (b.const _)

theorem Tame.clm (h : Tame b f) (L : E →L[ℝ] F) : Tame b (fun x => L (f x)) :=
  fun q => (h q).clm L

theorem Tame.bilin (hf : Tame b f) (hg : Tame b g) (L : E →L[ℝ] F →L[ℝ] G) :
    Tame b (fun x => L (f x) (g x)) :=
  fun q => by simpa only [mul_one] using (hf q).bilin (hg q) L

theorem Tame.sub (h : Tame b f) (h' : Tame b f') : Tame b (f - f') :=
  fun q => (h q).sub (h' q)

theorem order_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)

/-! ### Fixed geometry transformations -/

theorem Tame.comp (h : Tame b f) {P : S3 → S3} (hP : Cd S3 S3 ∞ P) :
    Tame b (f ∘ P) := by
  refine .of_jet (h.smooth.mono fun k => k.comp hP) fun n q => ?_
  obtain ⟨C, -, hC⟩ := S3.isDFrame.exists_frNorm_comp (k := n)
    S3.isDFrame E isCompact_univ (fun x _ => (hP x).of_le (order_infty _))
  refine smaller (times_bound C (h.jet n (P q))) ?_
  exact h.smooth.mono fun k => ⟨frNorm_nonneg, hC q (Set.mem_univ _) f ((k _).order _)⟩

theorem Tame.vary [FiniteDimensional ℝ E] (h : Tame b f) (L : S3 → E →ₗ[ℝ] F)
    (hL : ∀ y, Cm S3 ∞ (fun x => L x y)) : Tame b (fun x => L x (f x)) := by
  let e := Module.finBasis ℝ E
  let u : Hy (Fin (Module.finrank ℝ E) → S3 → F) :=
    fun i x => e.coord i (f x) • L x (e i)
  intro q
  refine (W.sum (u := u) Finset.univ ?_).congr (.of_forall ?_)
  · intro i _
    have k := ((h q).clm (e.coord i).toContinuousLinearMap).smul
      (Tame.fixed (hL (e i)) q)
    simp only [mul_one] at k
    exact k
  · intro
    funext x
    have he := congrArg (L x) (e.sum_repr (f x))
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he

/-! ### A double zero -/
open scoped Real

private theorem ray {f : S3 → E} (h : Cm S3 ∞ f) (hz : f 1 = 0)
    {v : V 3} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, ‖Qderiv i f (S3.exp (t • v))‖ ≤ C)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖f (S3.exp (t • v))‖ ≤ 3 * (rad v * C) := by
  let u (t : ℝ) := f (S3.exp (t • v))
  let w (t : ℝ) := ∑ i, v i • Qderiv i f (S3.exp (t • v))
  have der (t) : HasDerivAt u (w t) t :=
    S3.hasDerivAt_basis (c := fun t => S3.exp (t • v)) ((h _).one)
      (S3.hasDerivAt_exp_smul ..)
  have step : ‖u t - u 0‖ ≤ 3 * (rad v * C) * (t - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x _ => (der x).hasDerivWithinAt) ?_ t ht
    intro x hx
    have hle (i) : ‖v i • Qderiv i f (S3.exp (x • v))‖ ≤ rad v * C := by
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm v i).trans (norm_le_rad v))
        (hb x ⟨hx.1, hx.2.le⟩ i) (norm_nonneg _) (rad_nonneg v)
    simpa [w] using (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i))
  simp only [u, zero_smul, S3.exp_zero, hz, sub_zero] at step
  exact step.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num)
    (mul_nonneg (rad_nonneg v) hC)) ht.2)

def DoubleZero (f : S3 → E) : Prop :=
  f 1 = 0 ∧ ∀ i, Qderiv i f 1 = 0

theorem DoubleZero.estimate {f : S3 → E} (hz : DoubleZero f)
    (h : Cm S3 ∞ f) {x : S3} (hx : S3.chi x < π) :
    ‖f x‖ ≤ 9 * S3.chi x ^ 2 * qSup 2 f Set.univ ∧
    ∀ i, ‖Qderiv i f x‖ ≤ 3 * (S3.chi x * qSup 2 f Set.univ) := by
  have hs : 0 ≤ qSup 2 f Set.univ := frSup_nonneg
  have step (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) i :
      ‖Qderiv i f (S3.exp (t • S3.log x))‖ ≤ 3 * (rad (S3.log x) * qSup 2 f Set.univ) := by
    refine ray (h.Qderiv i) (hz.2 i) hs ?_ t ht
    intro u _ j
    exact (norm_frDs_le_frNorm (is := [j, i]) le_rfl).trans (jet_sup h 2 _)
  have hr := ray h hz.1 (mul_nonneg (by norm_num) (mul_nonneg (rad_nonneg _) hs))
    step 1 ⟨zero_le_one, le_rfl⟩
  specialize step 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul, S3.exp_log hx, S3.rad_log hx] at hr step
  exact ⟨hr.trans_eq (by ring), step⟩

theorem Tame.at_double (h : Tame b f) (hz : Ev (DoubleZero f))
    {R : Hy ℝ} (hp : Ev (0 < R)) (hs : R ≺ 1) (hq : S3.chi q ≲ R) :
    W b R⁻¹ (R^2) q f where
  smooth := h.smooth
  bound l := by
    have hl : Ev (S3.chi q < π) := by aprice [hq, hs, Real.pi_pos]
    match l with
    | [] =>
      refine smaller (a := 9 * S3.chi q ^ 2 * qSup 2 f Set.univ) ?_ ?_
      · simp only [List.length_nil, pow_zero, one_mul]
        aprice [hq, h.sup 2]
      · filter_upwards [h.smooth, hz, hl] with _ h hz hl
        exact ⟨norm_nonneg _, (hz.estimate h hl).1⟩
    | [i] =>
      refine smaller (a := 3 * (S3.chi q * qSup 2 f Set.univ)) ?_ ?_
      · simp only [List.length_singleton, pow_one]
        aprice [hq, hp, h.sup 2]
      · filter_upwards [h.smooth, hz, hl] with _ h hz hl
        exact ⟨norm_nonneg _, (hz.estimate h hl).2 i⟩
    | i :: j :: l =>
      refine ((h q).bound _).trans ?_
      simp only [List.length_cons, one_pow, one_mul, pow_succ]
      aprice [hp, hs]

/-! ### Small cutoffs on ℝ⁴ and S³ -/

def theta (x : V 4) : ℝ :=
  Real.smoothTransition (2 - rad x ^ 2)

def bump (r : ℝ) (x : V 4) : ℝ :=
  theta (r⁻¹ • x)

theorem theta_zero {x : V 4} (h : 2 ≤ rad x) : theta x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

theorem bump_zero {r : ℝ} (hp : 0 < r) {x : V 4} (h : 2*r ≤ rad x) : bump r x = 0 := by
  apply theta_zero
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  exact (le_div_iff₀ hp).mpr h

theorem bump_one {r : ℝ} (hp : 0 < r) {x : V 4} (h : rad x ≤ r) : bump r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hle : rad (r⁻¹ • x) ≤ 1 := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact (div_le_one hp).mpr h
  linarith only [pow_le_pow_left₀ (rad_nonneg _) hle 2]

theorem bump_mem (r : ℝ) (x : V 4) : bump r x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem theta_contDiff : ContDiff ℝ ∞ theta := by
  unfold theta
  simp only [rad_sq]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.dotProduct contDiff_id))

theorem bump_contDiff (r : ℝ) : ContDiff ℝ ∞ (bump r) :=
  theta_contDiff.comp (contDiff_id.const_smul r⁻¹)

theorem theta_compact : HasCompactSupport theta := by
  apply (isCompact_closedBall (0 : V 4) 2).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_rad x).trans (le_of_not_ge ?_)
  exact fun h => hx (theta_zero h)

theorem bump_jet (n : ℕ) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ 1 → ∀ x, jnorm n (bump r) x ≤ r⁻¹ ^ n * C := by
  have hi (i : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ i theta x‖ ≤ C :=
    (theta_compact.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (theta_contDiff.continuous_iteratedFDeriv (order_infty _))
  choose c hc using hi
  obtain ⟨C, hC⟩ := ((Set.finite_le_nat n).image c).bddAbove
  refine ⟨C, fun r hp hr x => jnorm_le_iff.mpr fun i hi => ?_⟩
  have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hp).mpr hr
  unfold bump
  rw [iteratedFDeriv_comp_const_smul _ (theta_contDiff.of_le (order_infty i)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _)]
  exact mul_le_mul (pow_le_pow_right₀ h1 hi) ((hc i _).trans (hC ⟨i, hi, rfl⟩))
    (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hp.le) _)

def fromOne (x : S3) : V 4 := x.val - oneQ

theorem fromOne_cm : Cm S3 ∞ fromOne :=
  ((sph.cd_incl (n := 3) ∞).cm).sub cm_const

def cut (r : ℝ) (x : S3) : ℝ :=
  bump r (fromOne x)

theorem cut_cm (r : ℝ) : Cm S3 ∞ (cut r) :=
  fromOne_cm.postcomp (bump_contDiff r)

theorem chord_le {x : S3} (hlt : S3.chi x < π) :
    rad (fromOne x) ≤ S3.chi x := by
  have h := S3.chord_exp_le (S3.log x)
  rw [S3.exp_log hlt, S3.rad_log hlt] at h
  exact h

theorem half_le_chord (x : S3) : S3.chi x / 2 ≤ rad (fromOne x) := by
  rcases (S3.chi_le_pi x).lt_or_eq with hl | he
  · have h := S3.chord_exp_ge (S3.log x) (by rw [S3.rad_log hl]; exact hl.le)
    rw [S3.exp_log hl, S3.rad_log hl] at h
    exact h
  · refine le_trans ?_ ((norm_le_pi_norm (fromOne x) 3).trans (norm_le_rad _))
    change _ ≤ ‖S3.z x - 1‖
    rw [← S3.cos_chi, he, Real.cos_pi]
    norm_num
    linarith only [Real.pi_le_four]

theorem polar_shift {x : S3} (hx : S3.chi x < π) (t : ℝ) (u : S2) :
    S3.chi (S3.polar t u * x) / 2 ≤ |t| + S3.chi x := by
  let p := S3.polar t u
  refine (half_le_chord (p * x)).trans ?_
  have h : rad ((p * x).val - x.val) ≤ |t| := by
    have hu : rad u.val = 1 := by rw [rad, u.property, Real.sqrt_one]
    have he := S3.chord_right p 1 x
    rw [one_mul] at he
    rw [he]
    unfold p
    rw [S3.polar_exp, S3.val_one]
    simpa only [rad_smul, hu, mul_one] using S3.chord_exp_le (t • u.val)
  unfold fromOne
  rw [← sub_add_sub_cancel (p * x).val x.val]
  exact (rad_add_le ..).trans (add_le_add h (chord_le hx))

theorem cut_one {r : ℝ} (hp : 0 < r) (hs : r < π) {x : S3} (hx : S3.chi x ≤ r) :
    cut r x = 1 :=
  bump_one hp ((chord_le (hx.trans_lt hs)).trans hx)

theorem cut_zero {r : ℝ} (hp : 0 < r) {x : S3} (hx : 4*r ≤ S3.chi x) :
    cut r x = 0 :=
  bump_zero hp (le_trans (by linarith only [hx]) (half_le_chord x))

theorem cut_W {R : Hy ℝ} (hp : Ev (0 < R)) (hs : Ev (R ≤ 1)) :
    W b R⁻¹ 1 q (cut R) := by
  refine .of_jet (.of_forall (cut_cm _)) fun n => ?_
  obtain ⟨C, hC⟩ := bump_jet n
  obtain ⟨D, hpos, hD⟩ := S3.isDFrame.exists_frNorm_comp (k := n)
    (isDFrame_flat 4) ℝ isCompact_univ
    (fun x _ => (fromOne_cm.order n).cd (flat 4) x)
  refine smaller (a := D * (R⁻¹ ^ n * C)) (by aprice []) ?_
  filter_upwards [hp, hs] with _ hp hs
  have h := (bump_contDiff R).of_le (order_infty n)
  refine ⟨frNorm_nonneg, (hD q (Set.mem_univ _) (bump R)
    ((cm_iff_contDiff (flat 4)).mpr h _)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((frNorm_flat_le_jnorm h.contDiffAt).trans (hC R hp hs _)) hpos.le

/-! ### Clearing the 1-jet modulo conformal gradients -/
open Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

def coord (i : Fin 3) (x : S3) := S3.xyz x i

private theorem coord_cm (i : Fin 3) : Cm S3 ∞ (coord i) :=
  S3.cm_xyz.apply i

private theorem coord_center (i) : coord i 1 = 0 := by simp [coord, S3.xyz_one]

private theorem coord_D (i j) : Qderiv i (coord j) 1 = if j = i then 1 else 0 := by
  have h : Qderiv i (coord j) 1 = Qderiv i S3.xyz 1 j :=
    frD_apply _ (S3.cm_xyz (k := 1) 1) j i
  rw [h, Qderiv_xyz, S3.xyz_one, S3.z_one]
  have hv : cross3 (Pi.single i (1 : ℝ)) 0 = 0 := map_zero (cross3L (Pi.single i 1))
  simp [hv, Pi.single_apply]

def ramp (v : Fin 3 → S3 → E) (x : S3) : E :=
  ∑ i, coord i x • v i x

section
variable {v : Fin 3 → S3 → E}

theorem ramp_cm (h : ∀ i, Cm S3 ∞ (v i)) : Cm S3 ∞ (ramp v) :=
  .sum (fun i _ => (coord_cm i).smul (h i))

theorem Tame.ramp {w : Hy (Fin 3 → S3 → E)} (h : ∀ i, Tame b (w i)) :
    Tame b (Light.ramp w) := by
  refine fun q => W.sum Finset.univ fun i _ => ?_
  simpa only [mul_one] using (Tame.fixed (coord_cm i) q).smul (h i q)

theorem ramp_center : ramp v 1 = 0 := by simp [ramp, coord_center]

private theorem ramp_D (h : ∀ i, Cm S3 ∞ (v i)) (j : Fin 3) :
    Qderiv j (ramp v) = fun x => ∑ i,
      (Qderiv j (coord i) x • v i x + coord i x • Qderiv j (v i) x) := by
  funext x
  unfold ramp Qderiv
  rw [frD_sum _ (fun i _ => ((coord_cm i x).smul (h i x)).one)]
  exact Finset.sum_congr rfl (fun i _ => frD_smul _ (coord_cm i x).one (h i x).one j)

theorem ramp_D_center (h : ∀ i, Cm S3 ∞ (v i)) (j : Fin 3) :
    Qderiv j (ramp v) 1 = v j 1 := by
  rw [ramp_D h]
  simp [coord_center, coord_D, ite_smul]

theorem ramp_DD (h : ∀ i, Cm S3 ∞ (v i)) (hz : ∀ i, v i 1 = 0) (k j : Fin 3) :
    Qderiv k (Qderiv j (ramp v)) 1 = Qderiv k (v j) 1 + Qderiv j (v k) 1 := by
  let w (i) (x) := Qderiv j (coord i) x • v i x + coord i x • Qderiv j (v i) x
  have a (i) := (coord_cm i 1).one
  have a' (i) := ((coord_cm i).Qderiv j 1).one
  have c (i) := (h i 1).one
  have c' (i) := ((h i).Qderiv j 1).one
  have hw (i) : CmAt S3 1 (w i) 1 :=
    ((a' i).smul (c i)).add ((a i).smul (c' i))
  have step (i) : Qderiv k (w i) 1 =
      Qderiv j (coord i) 1 • Qderiv k (v i) 1 +
        Qderiv k (coord i) 1 • Qderiv j (v i) 1 := by
    change frD _ _ _ (w i) _ = _
    unfold w
    rw [frD_add _ ((a' i).smul (c i)) ((a i).smul (c' i)),
      frD_smul _ (a' i) (c i), frD_smul _ (a i) (c' i), hz,
      coord_center, smul_zero, zero_smul, zero_add, add_zero]
  rw [ramp_D h]
  have H : Qderiv k (fun x => ∑ i, w i x) 1 = ∑ i, Qderiv k (w i) 1 :=
    frD_sum _ (fun i _ => hw i) k
  refine H.trans ?_
  simp [step, Finset.sum_add_distrib, coord_D, ite_smul]

end

def prC : CM 3 →ₗ[ℂ] CM 3 where
  toFun A := (2 : ℂ)⁻¹ • (A + Aᵀ) - (A.trace / 3) • 1
  map_add' A B := by
    rw [transpose_add, trace_add, add_div, add_smul]
    simp only [smul_add]
    abel
  map_smul' c A := by
    rw [transpose_smul, trace_smul, ← smul_add, RingHom.id_apply, smul_sub,
      smul_comm c, smul_smul c, smul_eq_mul, mul_div_assoc]

def pr : CM 3 →L[ℝ] CM 3 :=
  (prC.restrictScalars ℝ).toContinuousLinearMap

theorem pr_eq (T : CM 3) : pr T = (2 : ℂ)⁻¹ • (T + Tᵀ) - (T.trace / 3) • 1 :=
  rfl

theorem pr_stf (T : CM 3) : IsSTF (pr T) := by
  rw [pr_eq]
  constructor
  · rw [transpose_sub, transpose_smul, transpose_add, transpose_transpose,
      transpose_smul, transpose_one, add_comm]
  · rw [trace_sub, trace_smul, trace_add, trace_transpose, trace_smul, trace_one]
    simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring

theorem pr_of_sym {T U : CM 3} (hu : IsSTF U)
    (he : T + Tᵀ = U + U) : pr T = U := by
  have ht := congrArg trace he
  rw [trace_add, trace_add, trace_transpose, hu.trace] at ht
  have hz : T.trace = 0 := by linear_combination ht / 2
  rw [pr_eq, he, hz, zero_div, zero_smul, sub_zero,
    ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem pr_of_stf {T : CM 3} (h : IsSTF T) : pr T = T :=
  pr_of_sym h (by rw [h.transpose])

theorem D_stf {u : S3 → CM 3} (h : Cm S3 ∞ u) (hu : ∀ x, IsSTF (u x))
    (i : Fin 3) (x : S3) : IsSTF (Qderiv i u x) := by
  have he := frD_clm S3.frame (h x).one pr i
  change Qderiv i (fun x => pr (u x)) x = pr (Qderiv i u x) at he
  rw [show (fun x => pr (u x)) = u from funext fun y => pr_of_stf (hu y)] at he
  exact he.symm ▸ pr_stf _

def gradMat (v : S3 → CV 3) (x : S3) : CM 3 :=
  of (fun i => Qderiv i v x)

def gradient (v : S3 → CV 3) (x : S3) : CM 3 :=
  pr (gradMat v x)

theorem gradMat_cm {v : S3 → CV 3} (h : Cm S3 ∞ v) : Cm S3 ∞ (gradMat v) := by
  change Cm S3 ∞ (fun x i => Qderiv i v x)
  exact cm_pi.mpr (fun i => h.Qderiv i)

theorem gradient_cm {v : S3 → CV 3} (h : Cm S3 ∞ v) : Cm S3 ∞ (gradient v) :=
  (gradMat_cm h).postcomp pr.contDiff

theorem gradient_D {v : S3 → CV 3} (h : Cm S3 ∞ v) (k : Fin 3) (x : S3) :
    Qderiv k (gradient v) x = pr (of (fun i => Qderiv k (Qderiv i v) x)) := by
  have h' : Cm S3 ∞ (fun x i => Qderiv i v x) := gradMat_cm h
  have e : Qderiv k (gradMat v) x = of (fun i => Qderiv k (Qderiv i v) x) := by
    ext i j : 2
    exact congrFun (frD_apply S3.frame (h' x).one i k).symm j
  rw [← e]
  exact frD_clm _ (gradMat_cm h x).one pr k

theorem Tame.gradient {v : Hy (S3 → CV 3)} (h : Tame b v) :
    Tame b (Light.gradient v) := by
  have h' : Tame b (gradMat v) := by
    change Tame b (fun x i => Qderiv i v x)
    exact fun q => W.pi fun i => h.D i q
  exact h'.clm pr

/-- First gauge: removing value at centre. -/
def vOne (T : CM 3) : S3 → CV 3 :=
  ramp (fun i _ => T i)

theorem vOne_cm (T : CM 3) : Cm S3 ∞ (vOne T) :=
  ramp_cm fun _ => cm_const

theorem vOne_hit {T : CM 3} (h : IsSTF T) :
    gradient (vOne T) 1 = T := by
  have he : gradMat (vOne T) 1 = T := by
    ext i j : 2
    exact congrFun (ramp_D_center (v := fun i _ => T i) (fun _ => cm_const) i) j
  rw [gradient, he, pr_of_stf h]

/-- Christoffel-symbol combination for prescribing an ordered Hessian. -/
def half (d : Fin 3 → CM 3) (i j : Fin 3) : CV 3 :=
  fun k => (d i j k + d j i k - d k i j) / 2

def halfL (i j : Fin 3) : (Fin 3 → CM 3) →L[ℝ] CV 3 := by
  let L : (Fin 3 → CM 3) →ₗ[ℂ] CV 3 :=
    { toFun := fun d => half d i j
      map_add' := by
        intro d d'
        ext k : 1
        simp only [Pi.add_apply, half, Matrix.add_apply]
        ring
      map_smul' := by
        intro c d
        ext k : 1
        simp only [Pi.smul_apply, half, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  exact (L.restrictScalars ℝ).toContinuousLinearMap

/-- Second gauge: removing derivative. -/
def vTwo (d : Fin 3 → CM 3) : S3 → CV 3 :=
  ramp (fun i => ramp (fun j _ => half d i j))

theorem vTwo_cm (d) : Cm S3 ∞ (vTwo d) :=
  ramp_cm fun _ => ramp_cm fun _ => cm_const

theorem vTwo_center (d) : gradient (vTwo d) 1 = 0 := by
  have he : gradMat (vTwo d) 1 = 0 := by
    ext i j : 2
    change Qderiv i (vTwo d) 1 j = 0
    unfold vTwo
    rw [ramp_D_center _ i, ramp_center, Pi.zero_apply]
    exact fun _ => ramp_cm fun _ => cm_const
  rw [gradient, he, map_zero]

theorem vTwo_hit {d : Fin 3 → CM 3} (h : ∀ i, IsSTF (d i)) (i : Fin 3) :
    Qderiv i (gradient (vTwo d)) 1 = d i := by
  have step (j) : Qderiv i (Qderiv j (vTwo d)) 1 = half d j i + half d i j := by
    unfold vTwo
    rw [ramp_DD _ (fun _ => ramp_center), ramp_D_center, ramp_D_center]
    · exact fun _ => cm_const
    · exact fun _ => cm_const
    · exact fun _ => ramp_cm fun _ => cm_const
  rw [gradient_D (vTwo_cm d)]
  apply pr_of_sym (h i)
  ext j k : 2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, step,
    Pi.add_apply, half]
  rw [(h i).symm j k, (h k).symm i j, (h j).symm i k]
  ring

def erase₀ (u : S3 → CM 3) : S3 → CM 3 :=
  u - gradient (vOne (u 1))

/-- Subtract conformal gradients to gain a double zero. -/
def erase (u : S3 → CM 3) : S3 → CM 3 :=
  erase₀ u - gradient (vTwo (fun i => Qderiv i (erase₀ u) 1))

section
variable {u : S3 → CM 3}

theorem erase₀_cm (h : Cm S3 ∞ u) : Cm S3 ∞ (erase₀ u) :=
  h.sub (gradient_cm (vOne_cm _))

theorem erase_cm (h : Cm S3 ∞ u) : Cm S3 ∞ (erase u) :=
  (erase₀_cm h).sub (gradient_cm (vTwo_cm _))

theorem erase₀_stf (hs : ∀ x, IsSTF (u x)) (x : S3) : IsSTF (erase₀ u x) :=
  (hs x).sub (pr_stf _)

theorem erase_stf (hs : ∀ x, IsSTF (u x)) (x : S3) : IsSTF (erase u x) :=
  (erase₀_stf hs x).sub (pr_stf _)

theorem erase_double (h : Cm S3 ∞ u) (hs : ∀ x, IsSTF (u x)) :
    DoubleZero (erase u) := by
  let d := fun i => Qderiv i (erase₀ u) 1
  have hd (i) : IsSTF (d i) :=
    D_stf (erase₀_cm h) (erase₀_stf hs) i 1
  constructor
  · change u 1 - gradient (vOne (u 1)) 1 - gradient (vTwo d) 1 = 0
    rw [vOne_hit (hs 1), vTwo_center, sub_self, sub_self]
  · intro i
    calc
      _ = d i - Qderiv i (gradient (vTwo d)) 1 :=
        frD_sub _ (erase₀_cm h 1).one (gradient_cm (vTwo_cm d) 1).one i
      _ = 0 := by rw [vTwo_hit hd i, sub_self]

end

theorem Tame.erase {u : Hy (S3 → CM 3)} (h : Tame b u) :
    Tame b (Light.erase u) := by
  have h₀ : Tame b (erase₀ u) := by
    have hv : Tame b (vOne (u 1)) := by
      refine Tame.ramp (w := fun i _ => u 1 i) fun i _ => W.const ?_
      refine smaller (h 1).norm (.of_forall ⟨norm_nonneg _, ?_⟩)
      exact norm_le_pi_norm (show Fin 3 → CV 3 from u 1) i
    exact h.sub hv.gradient
  let d : Hy (Fin 3 → CM 3) := fun i => Qderiv i (erase₀ u) 1
  have hd : Tame b (fun _ => d) :=
    fun _ => W.pi fun i => W.const (h₀.D i 1).norm
  have hv : Tame b (vTwo d) :=
    Tame.ramp (w := fun i => Light.ramp (fun j _ => half d i j)) fun i =>
      Tame.ramp (w := fun j _ => half d i j) fun j => hd.clm (halfL i j)
  exact h₀.sub hv.gradient

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light
