module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Metric Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

universe u
variable {α : Type u} {C : Ctx α}

variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]
variable {x z : ∀ a, E a} {r : α → ℝ}

/-! ### Quadratic convergence -/

/-- Relative error envelope. Drops doubly exponentially while allowing slack. -/
private def err (i : ℕ) : ℝ := 3 / 4 * ((2 : ℝ) ^ (2 ^ i))⁻¹

private theorem err_anti : Antitone err :=
  fun _ _ h => mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos zero_lt_two _)
    (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right (by decide) h))) (by norm_num)

private theorem err_zero : err 0 = 3 / 8 := by norm_num [err]

private theorem err_le (i : ℕ) : err i ≤ 3 / 8 :=
  (err_anti (Nat.zero_le i)).trans_eq err_zero

private theorem err_sq (i : ℕ) : err i ^ 2 = 3 / 4 * err (i+1) := by
  unfold err
  rw [pow_succ (2:ℕ), pow_mul, mul_pow, inv_pow, sq (3 / 4 : ℝ), mul_assoc]

/-- Iteration count chosen so final tolerance is guarded but small enough. -/
private theorem exists_count (hr : Guarded C r) (hm : Moderate C r) (k : ℕ) :
    ∃ n, Runs .nc C n ∧ Polylog C.l C.n n ∧ Guarded C (fun a => err (n a)) ∧
      ∀ᶠ a in C.l, r a * err (n a) ≤ C.eps k a := by
  obtain ⟨j, hj⟩ := hm.guard k
  let b a := (C.n a + 2) ^ j
  have hb : C.Poly b := IsPoly.base _
  refine ⟨fun a => (b a).size, by unfold b; nc, hb.size_polylog, ?_, ?_⟩
  · have hb' := hb.pow_size 2
    exact (Guarded.const (by norm_num)).mul ((Moderate.two_pow hb').guarded_inv
      (Eventually.of_forall fun _ => pow_pos zero_lt_two _))
  · filter_upwards [hj, hr.pos] with a hj' hr'
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr'.le) hj'
    rw [err]
    exact (mul_le_of_le_one_left (inv_pos.mpr (pow_pos zero_lt_two _)).le
      (by norm_num)).trans (inv_anti₀ (C.mag_pos ..)
        (pow_le_pow_right₀ one_le_two (Nat.lt_size_self (b a)).le))

/-- Quadratically contracting update on a ball. No smoothness needed here. -/
theorem RunsV.of_quadratic {g : ∀ a, E a → E a}
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hz : RunsV .nc C z)
    (hg : RunsVOn .nc C g (fun a => closedBall (x a) (r a / 2)))
    (h : ∀ᶠ a in C.l,
      dist (z a) (x a) ≤ r a / 2 ∧
      ∀ y ∈ closedBall (x a) (r a / 2),
        dist (g a y) (x a) ≤ dist y (x a) ^ 2 / r a) :
    RunsV .nc C x := by
  apply RunsV.of_approx
  intro k
  obtain ⟨n, hn, hp, he, hend⟩ := exists_count hr hm k
  let s a i := closedBall (x a) (r a * err i)
  have sub {a i} (ha : 0 < r a) : s a i ⊆ closedBall (x a) (r a / 2) :=
    closedBall_subset_closedBall (by est [ha, err_le i])
  have guard := (hr.mul he).mul (Guarded.const (show (0:ℝ) < 1 / 4 by norm_num))
  have start := hg.apply hz (h.mono fun _ h => h.1)
  refine Exists.imp ?_ (RunsV.iter_robust s hE hn hp ?_ guard start ?_ ?_)
  · rintro w ⟨hw, hw'⟩
    refine ⟨hw, ?_⟩
    filter_upwards [hw', hend] with a hw' hend
    rw [dist_comm]
    exact (mem_closedBall.mp hw').trans hend
  · obtain ⟨i, hi⟩ := (hz.moderate hE).add hm
    refine ⟨i, ?_⟩
    filter_upwards [h, hi, hr.pos] with a h hi ha j _ y hy
    est [h.1, hi, mem_closedBall.mp (sub ha hy)]
  · filter_upwards [h, hr.pos] with a h ha
    apply closedBall_subset_closedBall'
    rw [err_zero]
    est [ha, h.1, h.2 _ h.1, err_le (n a)]
  · intro β D p hp i _ hi y hy hy'
    have hr' := hp.tendsto.eventually hr.pos
    have hmem := (hr'.and hy').mono fun _ h => sub h.1 h.2
    refine ⟨_, hg hp hy hmem, ?_⟩
    filter_upwards [hp.tendsto.eventually h, hr', hi, hy', hmem] with b h hb hi hy' hmem
    apply closedBall_subset_closedBall'
    est [hb, h.2 _ hmem, mem_closedBall.mp hy', err_sq (i b),
      err_anti (show i b+1 ≤ _ from hi)]

/-! ### Newton -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem invertible_of_bound [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {A : X →L[ℝ] Y} (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖x‖ ≤ K * ‖A x‖) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ K := by
  have hinj : Function.Injective A := by
    intro x y he
    have := h (x-y)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hi : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩
      ).toContinuousLinearEquiv, rfl⟩
  refine ⟨hi, A.inverse.opNorm_le_bound hK fun y => ?_⟩
  simpa only [hi.self_apply_inverse] using h (A.inverse y)

private theorem newton [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → Y} {x y : X} {K M r : ℝ}
    (hy : y ∈ ball x r) (h0 : f x = 0)
    (hi : (fderiv ℝ f x).IsInvertible)
    (hK : ‖(fderiv ℝ f x).inverse‖ ≤ K)
    (hr : K * M * r ≤ 1 / 2)
    (h : ∀ z ∈ ball x r, ContDiffAt ℝ 2 f z ∧ ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    let A := fderiv ℝ f y
    (A.IsInvertible ∧ ‖A.inverse‖ ≤ 2*K) ∧
      dist (y - A.inverse (f y)) x ≤ dist y x ^ 2 / r := by
  intro A
  have hy' : dist y x < r := hy
  have hr' : 0 < r := dist_nonneg.trans_lt hy'
  have hK' := (norm_nonneg _).trans hK
  have hM := (norm_nonneg _).trans (h y hy).2
  let s := ball x r ∩ closedBall y (dist y x)
  have ys : y ∈ s := ⟨hy, mem_closedBall_self dist_nonneg⟩
  have xs : x ∈ s := ⟨mem_ball_self hr', mem_closedBall.mpr (dist_comm ..).le⟩
  have hs : Convex ℝ s := (convex_ball ..).inter (convex_closedBall ..)
  have hd (z) (hz : z ∈ s) : ‖fderiv ℝ f z - A‖ ≤ M * dist y x := by
    refine le_trans (hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ ys hz)
      (mul_le_mul_of_nonneg_left ?_ hM)
    · exact fun w hw => ((h w hw.1).1.fderiv_right_succ (n := 1)).differentiableAt one_ne_zero
    · intro w hw
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (h w hw.1).2
    · exact (dist_eq_norm ..).symm.trans_le hz.2
  have bound (v) : ‖v‖ ≤ 2*K * ‖A v‖ := by
    have h₁ := (fderiv ℝ f x).inverse.le_of_opNorm_le hK (fderiv ℝ f x v)
    rw [hi.inverse_apply_self] at h₁
    have h₂ := (fderiv ℝ f x - A).le_of_opNorm_le (hd x xs) v
    rw [sub_apply] at h₂
    have h₃ : K * ‖fderiv ℝ f x v - A v‖ ≤ ‖v‖ / 2 := by
      apply (mul_le_mul_of_nonneg_left h₂ hK').trans
      est [hr, hy', hK', hM]
    est -enrich [h₁, h₃, norm_sub_norm_le (fderiv ℝ f x v) (A v), hK']
  have hdim := hi.choose.toLinearEquiv.finrank_eq
  have hA := invertible_of_bound hdim (mul_nonneg zero_le_two hK') bound
  refine ⟨hA, ?_⟩
  rw [dist_eq_norm]
  apply (bound _).trans
  have he := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (h z hz.1).1.differentiableAt (by decide)) hd xs ys
  rw [h0, sub_zero] at he
  rw [sub_right_comm, map_sub, hA.1.self_apply_inverse, norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two hK')).trans
  rw [← dist_eq_norm]
  est [hr, hr']

/-- NC by Newton iteration. The system need only be NC on a ball, with a bound on
second derivatives; and we need an NC initial guess in a suitable convergence radius.
Constants and radii need *not* be NC. -/
theorem RunsV.of_root {f : ∀ a, E a → F a} {K M : α → ℝ}
    (hE : GoodDim .nc C E) (hF : GoodDim .nc C F)
    (hr : Guarded C r) (hm : Moderate C r)
    (hz : RunsV .nc C z)
    (hf : RunsVOn .nc C f (fun a => ball (x a) (r a)))
    (hK : Moderate C K) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l,
      f a (x a) = 0 ∧
      dist (z a) (x a) ≤ r a / 2 ∧
      (fderiv ℝ (f a) (x a)).IsInvertible ∧
      ‖(fderiv ℝ (f a) (x a)).inverse‖ ≤ K a ∧
      K a * M a * r a ≤ 1 / 2 ∧
      ∀ y ∈ ball (x a) (r a),
        ContDiffAt ℝ 2 (f a) y ∧ ‖iteratedFDeriv ℝ 2 (f a) y‖ ≤ M a) :
    RunsV .nc C x := by
  let J a y := (_root_.fderiv ℝ (f a) y).inverse
  let g a y := y - J a y (f a y)
  have hn : ∀ᶠ a in C.l, ∀ y ∈ closedBall (x a) (r a / 2),
      ((_root_.fderiv ℝ (f a) y).IsInvertible ∧ ‖J a y‖ ≤ 2*K a) ∧
      dist (g a y) (x a) ≤ dist y (x a) ^ 2 / r a := by
    filter_upwards [h, hr.pos] with a h hr' y hy
    have := Coord.finiteDimensional (E a)
    have := Coord.finiteDimensional (F a)
    obtain ⟨h0, _, hi, hK, hr, hd⟩ := h
    exact newton (closedBall_subset_ball (half_lt_self hr') hy) h0 hi hK hr hd
  refine RunsV.of_quadratic (g := g) hE hr hm hz ?_
    ((h.and hn).mono fun _ h => ⟨h.1.2.1, fun y hy => (h.2 y hy).2⟩)
  intro β D p hp y hy hym
  have e := hE.lift hp
  have f' := hF.lift hp
  have hfy := hf hp hy ((hym.and (hp.tendsto.eventually hr.pos)).mono fun _ h =>
    closedBall_subset_ball (half_lt_self h.2) h.1)
  suffices hJ : RunsV .nc D (fun b => J (p b) (y b)) from
    hy.sub (hJ.clm_apply hfy f' e) e
  have hi := ((hp.tendsto.eventually hn).and hym).mono fun _ h => (h.1 _ h.2).1
  have hm' := ((hK.add hK).lift hp).mono (hi.mono fun _ h => h.2.trans_eq (two_mul _))
  refine RunsV.inverse ?_ e f' (hi.mono fun _ h => h.1) hm'
  refine hy.fderiv (hf.lift hp) e f'
    ((hr.lift hp).mul (.const (show (0:ℝ) < 1 / 2 by norm_num))) (hM.lift hp) ?_
  filter_upwards [hp.tendsto.eventually h, hym] with b h hym u hu
  have hu' : u ∈ ball (x (p b)) (r (p b)) := by
    rw [mem_ball]
    apply (dist_triangle u (y b) _).trans_lt
    exact (add_lt_add_of_lt_of_le (mem_ball.mp hu) (mem_closedBall.mp hym)).trans_eq (by ring)
  exact ⟨hu', h.2.2.2.2.2 u hu'⟩

/-! ### Fixed point -/

private theorem second_id (y : X) : iteratedFDeriv ℝ 2 id y = 0 := by
  apply norm_eq_zero.mp
  have h : fderiv ℝ id = fun _ : X => ContinuousLinearMap.id ℝ X := funext fun _ => fderiv_id
  rw [← norm_iteratedFDeriv_fderiv (n := 1), h,
    iteratedFDeriv_succ_const 0, Pi.zero_apply, norm_zero]

private theorem invertible_contract [FiniteDimensional ℝ X] {f : X → X} {x : X} {q : ℝ}
    (hq : q < 1) (hd : ContDiffAt ℝ 2 f x) (h : ‖fderiv ℝ f x‖ ≤ q) :
    let A := fderiv ℝ (id - f) x
    A.IsInvertible ∧ ‖A.inverse‖ ≤ (1 - q)⁻¹ := by
  apply invertible_of_bound rfl (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
  intro v
  rw [fderiv_sub differentiableAt_id (hd.differentiableAt (by decide)), fderiv_id,
    sub_apply, ContinuousLinearMap.id_apply]
  est [hq, (fderiv ℝ f x).le_of_opNorm_le h v, norm_sub_norm_le v (fderiv ℝ f x v)]

variable {f : ∀ a, E a → E a}

/-- Uniformly contracting fixed point on the scale `r`. Only a bounded number of Picard
steps are needed to start Newton. -/
theorem RunsV.fixed_contract {q : ℝ}
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hz : RunsV .nc C z)
    (hf : RunsVOn .nc C f (fun a => ball (x a) (r a)))
    (hq : q < 1) (K : ℝ)
    (h : ∀ᶠ a in C.l,
      x a = f a (x a) ∧
      z a ∈ ball (x a) (r a) ∧
      ∀ y ∈ ball (x a) (r a),
        ContDiffAt ℝ 2 (f a) y ∧
        ‖fderiv ℝ (f a) y‖ ≤ q ∧
        ‖iteratedFDeriv ℝ 2 (f a) y‖ * r a ≤ K) :
    RunsV .nc C x := by
  -- A bounded number of Picard steps gets within the Newton radius.
  have picard (n : ℕ) : ∃ w : ∀ a, E a, RunsV .nc C w ∧
      ∀ᶠ a in C.l, w a ∈ ball (x a) (r a) ∧ dist (w a) (x a) ≤ q ^ n * r a := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ⟨z, hz, h.mono fun _ h =>
        ⟨h.2.1, (mem_ball.mp h.2.1).le.trans_eq (one_mul _).symm⟩⟩
    | succ n ih =>
      obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨_, hf.apply hw (hw'.mono fun _ h => h.1), ?_⟩
      filter_upwards [h, hr.pos, hw'] with a h hr hw'
      obtain ⟨hx, _, hd⟩ := h
      have hq' := (norm_nonneg _).trans (hd _ hw'.1).2.1
      have hl := (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hd y hy).1.differentiableAt (by decide)) (fun y hy => (hd y hy).2.1)
        (mem_ball_self hr) hw'.1
      rw [← hx, ← dist_eq_norm, ← dist_eq_norm] at hl
      rw [mem_ball, pow_succ', mul_assoc]
      exact ⟨hl.trans_lt ((mul_le_of_le_one_left dist_nonneg hq.le).trans_lt hw'.1),
        hl.trans (mul_le_mul_of_nonneg_left hw'.2 hq')⟩
  -- Second derivative bound K / r. Shrink radius by a constant c.
  let B := (1 - q)⁻¹
  obtain ⟨c, hc, hc', hcK⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ B * K * c ≤ 1 / 2 := by
    let t := B * K
    exact ⟨1 / (1 + 2 * |t|), by positivity, by est, show t * _ ≤ _ by est⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hc) hq
  obtain ⟨w, hw, hw'⟩ := picard n
  have sub := hr.pos.mono fun a ha => ball_subset_ball (x := x a)
    (mul_le_of_le_one_left ha.le hc')
  refine RunsV.of_root (f := fun a => id - f a) hE hE
    ((Guarded.const hc).mul hr)
    ((Moderate.const _).mul hm (hr.pos.mono fun _ h => h.le))
    hw ?_ (.const B)
    ((Moderate.const K).mul hr.moderate_inv (hr.pos.mono fun _ h => (inv_pos.mpr h).le)) ?_
  · intro β D p hp y hy hym
    exact hy.sub ((hf.mono sub) hp hy hym) (hE.lift hp)
  · filter_upwards [h, hr.pos, hw', sub] with a h hr hw' sub
    have := Coord.finiteDimensional (E a)
    obtain ⟨hx, _, hd⟩ := h
    have hi := hd _ (mem_ball_self hr)
    have hinv := invertible_contract hq hi.1 hi.2.1
    refine ⟨sub_eq_zero.mpr hx, by est [hw'.2, hn, hr], hinv.1, hinv.2,
      by est [hcK, hr], fun y hy => ?_⟩
    have d := hd y (sub hy)
    refine ⟨contDiffAt_id.sub d.1, ?_⟩
    rw [iteratedFDeriv_sub_apply contDiffAt_id d.1, second_id, zero_sub, norm_neg]
    exact (le_div_iff₀ hr).mpr d.2.2 |>.trans_eq (div_eq_mul_inv ..)

theorem RunsV.fixed_analytic_zero
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hf : RunsVOn .nc C f (fun a => ball 0 (r a)))
    (h : ∀ᶠ a in C.l,
      ABound (r a) (f a) 0 (r a / 4) ∧
      ‖x a‖ < r a ∧
      x a = f a (x a)) :
    RunsV .nc C x := by
  have hx : ∀ᶠ a in C.l, dist (x a) 0 ≤ r a / 4 := by
    filter_upwards [h] with a h
    rw [dist_zero_right, h.2.2]
    exact h.1.bound _ (mem_ball_zero_iff.mpr h.2.1)
  have hc : (0 : ℝ) < 3 / 8 := by norm_num
  refine RunsV.fixed_contract hE (hr.mul (.const hc))
    (hm.mul (.const _) (Eventually.of_forall fun _ => hc.le))
    RunsV.zero (hf.mono ?_) (show (2 : ℝ) / 3 < 1 by norm_num) 3 ?_
  · filter_upwards [hr.pos, hx] with a hr hx
    apply ball_subset_ball'
    est [hr, hx]
  · filter_upwards [h, hr.pos, hx] with a h hr hx
    refine ⟨h.2.2, mem_ball.mpr (by rw [dist_comm]; est [hr, hx]), fun y hy => ?_⟩
    have hb := h.1.move (show dist y 0 + r a * (3 / 8) ≤ r a by
      est [mem_ball.mp hy, hx, dist_triangle y (x a) 0])
    have hs := mul_pos hr hc
    refine ⟨hb.contDiffAt hs, (hb.norm_fderiv_le hs).trans (by est [hr]),
      (mul_le_mul_of_nonneg_right (hb.norm_iteratedFDeriv_le hs 2) hs.le).trans ?_⟩
    rw [Nat.cast_ofNat]
    est [hr]

/-- A fixed point in a ball, if the map is small on the complexified ball. -/
theorem RunsV.fixed_analytic
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hz : RunsV .nc C z)
    (hf : RunsVOn .nc C f (fun a => ball (z a) (r a)))
    (h : ∀ᶠ a in C.l,
      ABound (r a) (fun y => f a y - z a) (z a) (r a / 4) ∧
      x a ∈ ball (z a) (r a) ∧
      x a = f a (x a)) :
    RunsV .nc C x := by
  suffices h' : RunsV .nc C (fun a => x a - z a) from
    (h'.add hz hE).congr (Eventually.of_forall fun _ => sub_add_cancel ..)
  refine RunsV.fixed_analytic_zero (f := fun a y => f a (z a + y) - z a) hE hr hm ?_ ?_
  · intro β D p hp y hy hym
    have e := hE.lift hp
    have hz' := hz.lift hp
    refine (hf hp (hz'.add hy e) ?_).sub hz' e
    filter_upwards [hym] with b hb
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hb
  · filter_upwards [h] with a h
    refine ⟨ABound.translate (f := fun y => f a y - z a) ?_,
      (dist_eq_norm ..).symm.trans_lt h.2.1, ?_⟩
    · simpa only [add_zero] using h.1
    · rw [add_sub_cancel, ← h.2.2]

end OAI.MathematicalPhysics.NewtonianGravity.NC
