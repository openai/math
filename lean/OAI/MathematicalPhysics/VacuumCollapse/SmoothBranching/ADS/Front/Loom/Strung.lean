module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Motor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules

/-!
# Bessel estimates and assembly of the bilateral frame

To estimate errors in freezing shifts and Lipschitz multipliers,
we interpolate in a real variable (a Landau argument). Given synthesis by a Bessel
family of packets with all moments, we want the wave-packet
error columns (say, multiplier minus scalar expected at the label)
to give Bessel synthesis too, gaining the packet width. This does not
follow by column norms alone. Instead exponentiate, arranging a
real-parameter family by conjugating synthesis between two unitary
groups. Differentiate to recover the desired family. Column norms
will suffice to estimate arbitrarily high derivatives.

* `landau`: abstract interpolation on a curve of matrices
  (no standard dimension bound). The curve has cost 1 (up to
  faint losses), its n-th derivatives cost B^n with coarse losses,
  the latter uniform in n up to faint losses. Thus by interpolation
  its derivative has cost B with only faint losses.
* `Rack.scalar`: the Lipschitz case of the estimate. Also `Rack.left`
  and `Rack.right` for left and right shifts.
* `Panels.profile`: apply these in the frame formulation.
* Finally `provideRakeData`, `providePositive`, `provideBasic` and
  `provideDynamics`: construct the full analyzer by reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Grow

section
open scoped Ultra.Auction

open RM Micro Ultra WGeo MeasureTheory
open scoped ComplexConjugate Real

/-! ## Landau interpolation -/

section
variable [Request] [Design] [Scene]

variable {A : Hy ℝ} {f : ℕ → Hy (ℝ → ℝ)}
variable (hd : ∀ n, Ev (∀ t, HasDerivAt (f n) (f (n+1) t) t))
  (h0 : ∀ t : Hy ℝ, f 0 t ≲[faint] 1)

include hd

omit [Request] [Design] [Scene] in
theorem rise (n) {s t : Hy ℝ} (h : Ev (s < t)) :
    ∃ r : Hy ℝ, Ev (s < r ∧ r < t) ∧
      Ev (f (n+1) r = (f n t - f n s) / (t - s)) := by
  obtain ⟨r, hr⟩ := ev_exists'.mp ((h.and (hd n)).mono (fun ⟨h, hd⟩ =>
    exists_hasDerivAt_eq_slope _ _ h
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => hd x)))
  exact ⟨r, hr.mono And.left, hr.mono And.right⟩

include h0

theorem dense_low (ha : Ev (0 < A)) (n) :
    ∃ K : ℝ, ∀ t : Hy ℝ, ∃ r : Hy ℝ, Ev (t < r ∧ r ≤ t + K/A) ∧
      f n r ≲[faint] A ^ n := by
  induction n with
  | zero =>
    exact ⟨1, fun t => ⟨t + 1/A, ha.mono (fun h => ⟨lt_add_of_pos_right _ (by positivity),
      le_rfl⟩), by simpa using h0 (t + 1/A)⟩⟩
  | succ n ih =>
    obtain ⟨K, g⟩ := ih
    refine ⟨K + 1 + K, fun t => ?_⟩
    obtain ⟨x, hx, l⟩ := g t
    obtain ⟨y, hy, m⟩ := g (t + (K+1)/A)
    have e : Ev (1/A < y-x) := by
      filter_upwards [hx, hy] with _ hx hy
      rw [add_div] at hy
      linarith only [hx.2, hy.1]
    obtain ⟨r, hr, s⟩ := rise hd n (s := x) (t := y)
      (by filter_upwards [ha, e] with _ h e; exact sub_pos.mp ((one_div_pos.mpr h).trans e))
    refine ⟨r, ?_, ?_⟩
    · filter_upwards [hx, hy, hr] with _ hx hy hr
      exact ⟨hx.1.trans hr.1, by rw [add_div, ← add_assoc]; exact hr.2.le.trans hy.2⟩
    · simp only [pow_succ]
      aprice [ha, e, l, m, s]

theorem interpolate (ha : Ev (0 < A)) (n)
    (hn : ∀ t : Hy ℝ, f (n+1) t ≲[faint] A ^ (n+1)) (t : Hy ℝ) :
    f 1 t ≲[faint] A := by
  induction n with
  | zero => simpa using hn t
  | succ n ih =>
    refine ih (fun s => ?_)
    obtain ⟨K, low⟩ := dense_low hd h0 ha (n+1)
    obtain ⟨x, hx, l⟩ := low s
    obtain ⟨r, _, e⟩ := rise hd (n+1) (hx.mono And.left)
    have h : Ev (f (n+1) s = f (n+1) x - f (n+1+1) r * (x-s)) := by
      filter_upwards [hx, e] with _ hx e
      rw [e, div_mul_cancel₀ _ (sub_pos.mpr hx.1).ne', sub_sub_cancel]
    have g : Ev (0 ≤ x-s ∧ x-s ≤ K/A) :=
      hx.mono (fun h => ⟨(sub_pos.mpr h.1).le, by linarith only [h.2]⟩)
    have j := hn r
    simp only [pow_succ] at l j ⊢
    aprice [g, ha, l, j, h]

theorem landau_real {C B : Hy ℝ} (hc : C ≲[coarse] 1)
    (hi : ∀ n (t : Hy ℝ), f n t ≲[faint] C * B ^ n) (t : Hy ℝ) :
    f 1 t ≲[faint] B := by
  by_contra bad
  let D : Hy ℝ := √|f 1 t / B|
  have d : 1 ≺[faint] D := by unfold D; aprice [hi 1 t, bad]
  obtain ⟨n, hn⟩ := overtake d hc
  have a : Ev (0 < |D * B|) := by unfold D; aprice [hi 1 t, bad]
  have g := interpolate hd h0 a n (fun s => (hi _ s).trans (by
    simp only [pow_succ]
    aprice [hn, d])) t
  unfold D at g
  aprice [hi 1 t, g, bad]

end

section
variable [Request] [Design] [Scene] {C B : Hy ℝ}

theorem landau_complex (hc : C ≲[coarse] 1) {f : ℕ → Hy (ℝ → ℂ)}
    (hd : ∀ n, Ev (∀ t, HasDerivAt (f n) (f (n+1) t) t))
    (h0 : ∀ t : Hy ℝ, ‖f 0 t‖ ≲[faint] 1)
    (hi : ∀ n (t : Hy ℝ), ‖f n t‖ ≲[faint] C * B ^ n) (t : Hy ℝ) :
    ‖f 1 t‖ ≲[faint] B := by
  have e (L : ℂ →L[ℝ] ℝ) : L (f 1 t) ≲[faint] B := by
    refine landau_real (f := fun n => fun z => L (f n z)) ?_ ?_ hc ?_ t
    · exact fun n => (hd n).mono (fun h s => L.hasFDerivAt.comp_hasDerivAt s (h s))
    · intro s
      have u : Ev (|L (f 0 s)| ≤ ‖L‖ * ‖f 0 s‖) := .of_forall (L.le_opNorm _)
      aprice [u, h0 s]
    · intro n s
      have u : Ev (|L (f n s)| ≤ ‖L‖ * ‖f n s‖) := .of_forall (L.le_opNorm _)
      aprice [u, hi n s]
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Complex.norm_le_abs_re_add_abs_im _))) ?_
  have r : (f 1 t).re ≲[faint] B := e Complex.reCLM
  have i : (f 1 t).im ≲[faint] B := e Complex.imCLM
  aprice [r, i]

section
omit [Request] [Design] [Scene]
variable {I J : Type}

/-- Entrywise matrix derivative. -/
def Slants (F G : ℝ → MatOp I J) : Prop :=
  ∀ t j i, HasDerivAt (fun s => (F s).get j i) ((G t).get j i) t

variable {F G : ℝ → MatOp I J} {x : Arr I} {y : Arr J}

theorem Slants.ap (h : Slants F G) (hx : FinSupp x) (t j) :
    HasDerivAt (fun s => F s x j) (G t x j) t := by
  rw [← hx.sum_unit]
  simp only [map_sum, map_smul, MatOp.ap_unit, Finset.sum_apply, Pi.smul_apply]
  exact HasDerivAt.fun_sum (fun i _ => (h t j i).const_mul _)

theorem Slants.test (h : Slants F G) (hx : FinSupp x) (hy : FinSupp y) (t) :
    HasDerivAt (fun s => pair y (F s x)) (pair y (G t x)) t := by
  rw [← hy.sum_unit]
  simp only [pair_sum_left, pair_smul_left, pair_unit_left]
  exact HasDerivAt.fun_sum (fun j _ => (h.ap hx t j).const_mul _)
end

variable {I J : Hy Type}

/-- Interpolation theorem applied to a family of matrices. -/
theorem landau (hc : C ≲[coarse] 1)
    (F : ℕ → [UIdx] → ℝ → MatOp I J)
    (hd : ∀ n, Ev (Slants (F n) (F (n+1))))
    (h0 : ∀ t : Hy ℝ, OMB faint 1 1 (F 0 t) 1)
    (hi : ∀ n (t : Hy ℝ), OMB faint 1 1 (F n t) (C * B ^ n)) (t : Hy ℝ) :
    OMB faint 1 1 (F 1 t) B := by
  refine .of_pair (fun x y hx hy bx by' => ?_)
  simp only [inv_one] at by'
  refine landau_complex (f := fun n => fun z => pair y (F n z x)) hc ?_ ?_ ?_ t
  · intro n
    filter_upwards [hd n, hx, hy] with _ h hx hy
    exact h.test hx hy
  · intro s
    simpa only [one_mul, mul_one] using cost_pair (.of_ball by') ((h0 s).ap (.of_ball bx))
  · intro n s
    simpa only [one_mul, mul_one] using cost_pair (.of_ball by') ((hi n s).ap (.of_ball bx))

omit [Request] [Design] [Scene] in
theorem endpoints {F G : [UIdx] → ℝ → MatOp I J} {b : Budget}
    (hd : Ev (Slants F G)) (h : ∀ t : Hy ℝ, OMB b 1 1 (G t) B) :
    OMB b 1 1 (F 1 - F 0) B := by
  refine .of_test (fun x hx bx => ?_)
  simp only [MatOp.sub_ap]
  refine cost_mvt (fun s => F s x) (fun s => G s x) ((hd.and hx).mono fun h => h.1.ap h.2) ?_
  intro s _
  simpa only [mul_one] using (h s).ap (.of_ball bx)

omit [Request] [Design] [Scene] in
theorem col_cost [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I]
    {b : Budget} {F : [UIdx] → MatOp I J}
    (h : ∀ i : [UIdx] → I, OBall b 1 (F.col i) C) :
    OMB b 1 1 F (Fintype.card I * C) := by
  refine .of_test (fun x _ bx => ?_)
  refine (show OBall b 1 (∑ i, x i • F.col i) (Fintype.card I * C) from
    .hsum_const (fun i _ => ?_)).congr ?_
  · have e : ‖x i‖ ≲[b] 1 := .of_le (.of_forall (norm_nonneg _))
      (bx.mono (fun h => by simpa using h.coord i))
    simpa only [one_mul] using (h i).smul e
  · refine .of_forall ?_
    intro _
    rw [compress_eq]
    congr 1
    exact funext (fun _ => projOp_mem _ (by simp))

end

/-! ## Interpolating on synthesized columns -/

open WGeo.Ray

/-- A matrix by columns. -/
def sew {I : Type} (f : I → Line) : MatOp I Note := ⟨fun j i => f i j⟩

theorem sew_col {I : Type} (f : I → Line) (i) : (sew f).col i = f i := rfl

theorem mul_diag_col {I J : Type} (T : MatOp I J) (d) (i) :
    (T ⊚ MatOp.diag d).col i = d i • T.col i := by
  funext j
  rw [MatOp.col, MatOp.mul_diag_get, mul_comm]
  rfl

theorem sew_eq {I : Type} (U : Op) (T : MatOp I Note) (d) :
    sew (fun i => d i • U (T.col i)) = (U ⊚ T) ⊚ MatOp.diag d :=
  MatOp.ext_col fun _ => by rw [mul_diag_col, MatOp.mul_col, sew_col]

section

variable [Request] [Design] [Scene]
variable {p R : Hy ℝ} {I : Hy Type} [∀ [UIdx], Fintype I]

/-- Bessel synthesis of packets. -/
structure Rack (p R : Hy ℝ) (P : [UIdx] → I → Point) (T : [UIdx] → MatOp I Note) : Prop where
  scale : RakeScale p R
  count : ↑(Fintype.card I) ≲[coarse] 1
  bessel : OMB faint 1 1 T 1
  packet (i : [UIdx] → I) : Packet p R (P i) (T.col i)
  freq (i : [UIdx] → I) : ‖leftMomentum (P i)‖ ≲[.base] p
  band (i : [UIdx] → I) : Ev (Tone (belt p 22) (T.col i))

variable {P : [UIdx] → I → Point} {T : [UIdx] → MatOp I Note}

theorem Rack.phase (h : Rack p R P T) (c : [UIdx] → I → ℝ)
    {U : Hy Op} (hU : OMB faint 1 1 U 1) (t : Hy ℝ) :
    OMB faint 1 1 (sew (fun i => catchUp (c i) t • U (T.col i))) 1 := by
  simp only [sew_eq]
  have d : OMB faint 1 1 (MatOp.diag (fun i => catchUp (c i) t)) 1 :=
    .of_mbd (.of_forall (MBd.diag zero_le_one (fun i => by simp [catch_norm])))
  simpa only [mul_one] using (hU.mul h.bessel).mul d

end

/-! ## Shifts -/

section

def tack (U : ℝ → Op) (N : Op) (c : ℝ) (u : Line) (n : ℕ) (t : ℝ) : Line :=
  catchUp c t • U t (((N - (Complex.I * c) • 1).run)^[n] u)

variable [Request] [Design] [Scene]
  {I : Hy Type} [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I]
  {p R : Hy ℝ} {P : [UIdx] → I → Point} {T : [UIdx] → MatOp I Note}

abbrev turns (p R : Hy ℝ) (v : Hy Point) : Hy (Peg → Op) :=
  rakeTeeth p R v.1 (leftMomentum v)

theorem Rack.shift (h : Rack p R P T) {U : Hy (ℝ → Op)} {N : Hy Op}
    (c : [UIdx] → I → ℝ) (B : Hy ℝ)
    (h0 : Ev (U 0 = 1))
    (hd : Ev (∀ u i t, HasDerivAt (fun s => U s u i) (U t (N u) i) t))
    (hu : ∀ t : Hy ℝ, OMB faint 1 1 (U t) 1)
    (step : ∀ (i : [UIdx] → I) (A : Hy ℝ) (u : Hy Line),
      Wrapped faint (turns p R (P i)) A u →
      Wrapped faint (turns p R (P i)) (B * A) ((N - (Complex.I * c i) • 1) u)) :
    OMB faint 1 1
      (U 1 ⊚ T - T ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * c i))) B := by
  let F : ℕ → [UIdx] → ℝ → MatOp I Note :=
    fun n => fun t => sew (fun i => tack U N (c i) (T.col i) n t)
  have g (n) : Ev (Slants (F n) (F (n+1))) := by
    refine hd.mono fun hd t j i => ?_
    simp only [F, sew, tack, Function.iterate_succ_apply']
    exact lifted_deriv hd _ _ _ _
  have hz (t : Hy ℝ) : OMB faint 1 1 (F 0 t) 1 := h.phase c (hu t) t
  refine (endpoints (g 0) (landau h.count F g hz ?_)).congr ?_
  · intro n t
    refine col_cost (fun i => ?_)
    have e (m : ℕ) : Wrapped faint (turns p R (P i)) (B ^ m)
        (((N - (Complex.I * c i) • 1).run)^[m] (T.col i)) := by
      induction m with
      | zero => simp only [pow_zero]; exact h.packet i
      | succ m ih =>
        simp only [pow_succ', Function.iterate_succ_apply']
        exact step i _ _ ih
    have s : ‖catchUp (c i) t‖ ≲[faint] 1 := by simp only [catch_norm]; exact .refl _
    exact (((hu t).ap (e n).cost).smul s).trans (by ugrow [])
  · refine h0.mono (fun h0 => congrArg₂ (· - ·)
      (MatOp.ext_col fun i => ?_) (MatOp.ext_col fun i => ?_))
    · rw [MatOp.mul_col]
      simp [F, sew_col, tack, catchUp]
    · rw [mul_diag_col]
      simp [F, sew_col, tack, catchUp, h0]

omit [∀ [UIdx], Nonempty I] in
theorem Rack.tight_width (h : Rack p R P T) : Ev (0 < rakeWidth p R) := by
  aprice [taut h.scale]

omit [∀ [UIdx], Nonempty I] in
theorem Rack.right_peg [BaseAPI] [TranslateAPI]
    (h : Rack p R P T) (i : [UIdx] → I) {A : Hy ℝ} {u : Hy Line}
    (hu : Wrapped faint (turns p R (P i)) A u) (j) :
    Wrapped faint (turns p R (P i)) A (toothR (rakeWidth p R) (P i).2 j u) := by
  have e := hu.right h.tight_width (by aprice [taut h.scale])
    (by aprice [taut h.scale, h.freq i]) j
  simpa only [right_left] using e

theorem Rack.left [BaseAPI] [TranslateAPI]
    (h : Rack p R P T) (v : Hy (V 3)) :
    OMB faint 1 1 (leftShift (S3.exp v) ⊚ T -
      T ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * (v ⬝ᵥ (P i).2))))
      (‖v‖ / rakeWidth p R) := by
  have g := h.shift (U := fun t => leftShift (S3.exp (t • v)))
    (N := leftVel v) (fun i => v ⬝ᵥ (P i).2) (‖v‖ / rakeWidth p R)
    (.of_forall (by intro _; simp [S3.exp_zero, leftShift_one]))
    (.of_forall (fun u => deriv_leftShift_ap u v))
    (fun t => .of_mbd (.of_forall (mbd_leftShift_one _))) ?_
  · simpa only [one_smul] using g
  · intro i A u hu
    refine (Wrapped.sum Finset.univ (fun j _ =>
      (h.right_peg i hu j).smul (cost_rev (rakeWidth p R) v j))).congr ?_
    refine h.tight_width.mono (fun e => ?_)
    rw [left_rev _ _ e.ne', MatOp.sum_ap]
    simp only [MatOp.smul_ap]

theorem Rack.right [TranslateAPI]
    (h : Rack p R P T) (v : Hy (V 3)) :
    OMB faint 1 1 (rightShift (S3.exp v) ⊚ T -
      T ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * (v ⬝ᵥ leftMomentum (P i)))))
      (‖v‖ / rakeWidth p R) := by
  have g := h.shift (U := fun t => rightShift (S3.exp (t • v)))
    (N := rightVel v) (fun i => v ⬝ᵥ leftMomentum (P i)) (‖v‖ / rakeWidth p R)
    (.of_forall (by intro _; simp [S3.exp_zero, rightShift_one]))
    (.of_forall (fun u => deriv_rightShift_ap u v))
    (fun t => .of_mbd (.of_forall (mbd_rightShift_one _))) ?_
  · simpa only [one_smul] using g
  · intro i A u hu
    refine (Wrapped.sum Finset.univ (fun j _ =>
      (hu.one (.inr j)).smul (cost_rev (rakeWidth p R) v j))).congr ?_
    refine h.tight_width.mono (fun e => ?_)
    rw [right_rev (P i).1 _ _ e.ne', MatOp.sum_ap]
    simp only [MatOp.smul_ap]

end

/-! ## Lipschitz multipliers -/

namespace Lip

section
variable {f : S3 → ℝ}

/-- The zeroth and higher derivatives of our family of multipliers.
The reference time is 1. -/
def spray (f : S3 → ℝ) (y : S3) (n : ℕ) (t : ℝ) : Tissue := fun x =>
  catchUp (f y - f x) t * (-(Complex.I * ↑(f y - f x))) ^ n

theorem deriv_spray (f : S3 → ℝ) (y n t x) :
    HasDerivAt (fun s => spray f y n s x) (spray f y (n+1) t x) t := by
  simp only [spray, pow_succ', ← mul_assoc]
  exact (catch_deriv _ _).mul_const _

theorem spray_size (f y n t x) : ‖spray f y n t x‖ = ‖f y - f x‖ ^ n := by
  rw [spray, norm_mul, catch_norm, one_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, one_mul]

theorem cont (h : Continuous f) (y n) : Continuous (Function.uncurry (spray f y n)) := by
  unfold spray Function.uncurry catchUp
  fun_prop

theorem cont' (h : Continuous f) (y n t) : Continuous (spray f y n t) :=
  (cont h y n).comp (continuous_const.prodMk continuous_id)

variable [BaseAPI]

theorem slants (h : Continuous f) (y n) :
    Slants (fun t => tint (spray f y n t)) (fun t => tint (spray f y (n+1) t)) := by
  intro t j i
  have a := Complex.continuous_conj.comp (spoly_psi j.1).cm.continuous
  have b := (spoly_psi i.1).cm.continuous
  simp only [tint, sscalarOp_get (area_int (cont' h y _ _))]
  refine HasDerivAt.mul_const (area_deriv _ (fun t x =>
    conj (S3.psi j.1 x) * (spray f y (n+1) t x * S3.psi i.1 x)) ?_ ?_ ?_ t) _
  · exact fun z => a.mul ((cont' h _ _ _).mul b)
  · exact (a.comp continuous_snd).mul ((cont h ..).mul (b.comp continuous_snd))
  · exact fun z x => ((deriv_spray ..).mul_const _).const_mul _

def carrier (f : S3 → ℝ) (t : ℝ) : Op :=
  tint (fun x => catchUp (-f x) t)

theorem carrier_mbd (h : Continuous f) (t) : MBd 1 1 (carrier f t) 1 :=
  mbd_sscalarOp (by
    apply Continuous.aestronglyMeasurable
    unfold catchUp; fun_prop) (.of_forall (fun _ => (catch_norm ..).le))

omit [BaseAPI] in
theorem zero (f y t u) :
    tint (spray f y 0 t) u = catchUp (f y) t • carrier f t u := by
  rw [carrier, ← MatOp.smul_ap, ← map_smul]
  congr 3
  funext x
  rw [spray, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul, catchUp, catchUp, catchUp,
      ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← mul_add, ← sub_eq_add_neg]

theorem first (f y u) :
    -Complex.I • tint (spray f y 1 1) u =
      tint (fun x => f x) u - (f y : ℂ) • u := by
  have e : -Complex.I • spray f y 1 1 =
      (fun x => (f x : ℂ)) - fun _ => (f y : ℂ) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, spray, catchUp, sub_self, zero_mul,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, pow_one,
        neg_mul_neg, ← mul_assoc, Complex.I_mul_I, Complex.ofReal_sub]
    ring
  rw [← MatOp.smul_ap, ← map_smul, e, map_sub, MatOp.sub_ap, tint,
      sscalarOp_const, MatOp.smul_ap, MatOp.one_ap]

end

variable [BaseAPI] {b : Budget}
  {w L : Hy ℝ} {f : Hy (S3 → ℝ)} {u : Hy Line} {y : Hy S3} {ξ : Hy (V 3)}

theorem cost (hw : Ev (0 < w))
    (hc : Ev (Continuous f)) (hl : Ev (∀ x, ‖f y - f x‖ ≤ L * dist x y))
    (t : Hy ℝ) (hu : Wrapped b (tooth w y ξ) 1 u) (n : ℕ) :
    OBall b 1 (tint (spray f y n t) u) ((L * w)^n) := by
  have hs (n) : Ev (Continuous (spray f y n t)) := hc.mono (fun h => cont' h ..)
  induction n generalizing u with
  | zero =>
    refine (cost_tint (A := 1) hu.fin hu.cost (hs 0) ?_).trans (by ugrow [])
    intro x
    simp only [spray_size, pow_zero]
    exact .refl _
  | succ n ih =>
    let g : Hy (Fin 4 → Line) :=
      fun k => tint (spray f y n t) (tooth w y ξ (.inl k) u)
    simp only [pow_succ']
    refine cost_l2 (fits_tint hu.fin (hs _)) g (fun k => ih (hu.one (.inl k))) ?_
    intro x r hr
    obtain ⟨k, hk⟩ := coord_face hu.fin w y ξ x
    have e : Ev (‖face x (tint (spray f y (n+1) t) u)‖ ≤
        L * w * ‖face x (g k)‖) := by
      filter_upwards [hu.fin, (hu.one (.inl k)).fin, hw, hl, hk, hs (n+1), hs n]
        with _ hu hq hw hl hk ha hb
      rw [face_scalar hu ha, face_scalar hq hb, norm_mul, spray_size, norm_mul, spray_size,
          hk, Real.norm_of_nonneg hw.le, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_right (hl x) (by positivity)).trans_eq ?_
      field_simp
    aprice [e, hr k]

end Lip

section

open Lip

variable [Request] [Design] [Scene] [BaseAPI]
  {I : Hy Type} [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I]
  {p R L : Hy ℝ} {P : [UIdx] → I → Point} {T : [UIdx] → MatOp I Note}

theorem Rack.real (h : Rack p R P T) {f : Hy (S3 → ℝ)}
    (hL : Ev (0 ≤ L)) (hf : Ev (∀ x y, ‖f x - f y‖ ≤ L * dist x y)) :
    OMB faint 1 1 (tint (fun x => f x) ⊚ T -
      T ⊚ MatOp.diag (fun i => f (P i).1)) (L * rakeWidth p R) := by
  have hc : Ev (Continuous f) := by
    filter_upwards [hL, hf] with _ hL hf
    exact (lipschitzWith_iff_dist_le_mul (K := ⟨L, hL⟩)).mpr hf |>.continuous
  let F : ℕ → [UIdx] → ℝ → MatOp I Note :=
    fun n => fun t => sew (fun i => tint (spray f (P i).1 n t) (T.col i))
  have e : OMB faint 1 1 (F 1 1) (L * rakeWidth p R) := by
    refine landau h.count F ?_ ?_ ?_ 1
    · have hv : Ev (∀ i, FinSupp (T.col i)) := ev_forall'.mpr (fun i => (h.packet i).fin)
      exact fun n => (hc.and hv).mono (fun g t j i => (slants g.1 _ n).ap (g.2 i) t j)
    · intro t
      simp only [F, Lip.zero]
      exact h.phase _ (.of_mbd (hc.mono (fun h => carrier_mbd h _))) _
    · intro n t
      exact col_cost (fun i => Lip.cost h.tight_width hc
        (hf.mono (fun h x => by rw [dist_comm]; exact h ..)) t (h.packet i) n)
  refine ((e.smul (a := -Complex.I) (.const _)).trans (by ugrow [])).congr
    (.of_forall (MatOp.ext_col fun i => ?_))
  rw [MatOp.smul_col, MatOp.sub_col, MatOp.mul_col, mul_diag_col]
  exact Lip.first ..

theorem Rack.scalar (h : Rack p R P T) {f : Hy Tissue}
    (hL : Ev (0 ≤ L)) (hf : Ev (∀ x y, ‖f x - f y‖ ≤ L * dist x y)) :
    OMB faint 1 1 (tint f ⊚ T - T ⊚ MatOp.diag (fun i => f (P i).1)) (L * rakeWidth p R) := by
  have r := h.real (f := fun x => (f x).re) hL (hf.mono (fun h x y =>
    (Complex.abs_re_le_norm _).trans (h x y)))
  have i := h.real (f := fun x => (f x).im) hL (hf.mono (fun h x y =>
    (Complex.abs_im_le_norm _).trans (h x y)))
  refine (r.add ((i.smul (a := Complex.I) (.const _)).trans (by ugrow []))).congr (.of_forall ?_)
  intro _
  rw [smul_sub, sub_add_sub_comm, ← MatOp.smul_mul, ← MatOp.mul_smul, ← map_smul,
    ← map_smul, ← MatOp.add_mul, ← MatOp.mul_add, ← map_add, ← map_add]
  have e (z : ℂ) : ↑z.re + Complex.I • (z.im : ℂ) = z := by
    rw [smul_eq_mul, mul_comm, Complex.re_add_im]
  exact congrArg₂ (· - ·)
    (congrArg (fun g => tint g ⊚ T) (funext (fun _ => e _)))
    (congrArg (fun g => T ⊚ MatOp.diag g) (funext (fun _ => e _)))

end

/-! ## Physical envelopes -/

theorem test_cons_ap {u : Line} (hu : FinSupp u) (w ζ i l) :
    packetTest w ζ (i :: l) u = Complex.I • toothR w ζ i (packetTest w ζ l u) := by
  have e : Complex.I • toothR w ζ i =
      (w : ℂ) • (sframeOp i - (Complex.I * ζ i) • (1 : Op)) := by
    rw [toothR, smul_comm, smul_sub, smul_smul, smul_smul, mul_neg, Complex.I_mul_I,
        neg_neg, one_smul]
  rw [packetTest_cons, MatOp.smul_ap, MatOp.mul_ap_finSupp hu,
      ← MatOp.smul_ap, ← e, MatOp.smul_ap]

theorem Tone.test [BaseAPI] {u : Line} {S : Set ℝ} (hu : Tone S u) (hf : FinSupp u)
    (w ζ l) : Tone S (packetTest w ζ l u) := by
  induction l with
  | nil => rwa [packetTest_nil, MatOp.one_ap]
  | cons i l ih =>
    rw [packetTest_cons, MatOp.smul_ap, MatOp.mul_ap_finSupp hf,
        MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap]
    exact ((ih.shell (fun _ _ => sframeOp_support _)).sub (ih.smul _)).smul _

section
variable [Request] [Design] [Scene] [BaseAPI] [TranslateAPI] {p R : Hy ℝ}

theorem weighted_peak (hs : RakeScale p R) {y : Hy S3} {ξ : Hy (V 3)} {u : Hy Line}
    (hu : Spool p R y ξ u) (t : Tuned p u) (x : Hy S3) (k : ℕ) :
    (1 + dist x y / rakeWidth p R)^k * ‖face x u‖ ≲[faint] (massWidth p R)⁻¹ := by
  induction k generalizing u with
  | zero => simpa using peak hu t hs x
  | succ k ih =>
    obtain ⟨i, hi⟩ := coord_face hu.fin (rakeWidth p R) y ξ x
    have a := ih hu t
    have b := ih (hu.one (.inl i)) (t.tooth_ap ..)
    simp only [pow_succ]
    aprice [hi, a, b]

variable {I : Hy Type} [∀ [UIdx], Fintype I]
  {P : [UIdx] → I → Point} {T : [UIdx] → MatOp I Note}

theorem Rack.test_peak (h : Rack p R P T) (i : [UIdx] → I)
    (l : List (Fin 3)) (x : Hy S3) (k : ℕ) :
    (1 + dist x (P i).1 / rakeWidth p R)^k *
      ‖face x (packetTest (rakeWidth p R) (P i).2 l (T.col i))‖ ≲[faint] (massWidth p R)⁻¹ := by
  have hf := (h.packet i).fin
  refine weighted_peak h.scale (ξ := leftMomentum (P i)) ?_
    (belt_tuned (taut h.scale).1 22 (((h.band i).and hf).mono fun g => g.1.test g.2 ..)) x k
  induction l with
  | nil =>
    simp only [packetTest_nil, MatOp.one_ap]
    exact h.packet i
  | cons j l ih =>
    have e := (h.right_peg i ih j).smul (c := Complex.I) (.const _)
    simp only [one_mul] at e
    exact e.congr (hf.mono fun g => (test_cons_ap g ..).symm)

end

/-! ## Component lifting -/

section
variable {I J : Type}

def solo (i : I) : Line →ₗ[ℂ] SField I where
  toFun u := fun q => u (q.1, ()) * Micro.unit i q.2
  map_add' _ _ := funext (fun _ => add_mul ..)
  map_smul' _ _ := funext (fun _ => mul_assoc ..)

theorem solo_apply (i : I) (u q) :
    solo i u q = u (q.1, ()) * Micro.unit i q.2 := rfl

theorem solo_unit (i : I) (q : Note) :
    solo i (Micro.unit q) = Micro.unit (q.1, i) := by
  classical
  funext ⟨p, j⟩
  rcases q with ⟨q, _⟩
  by_cases e : j = i <;> simp [solo_apply, unit_apply, e]

theorem solo_fin (i : I) {u} (h : FinSupp u) : FinSupp (solo i u) := by
  refine h.induction (fun u => FinSupp (solo i u)) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact .zero
  · intro _; rw [solo_unit]; exact .unit _
  · intro c x ih; rw [map_smul]; exact ih.smul _
  · intro x y ih ig; rw [map_add]; exact ih.add ig

theorem ap_solo (A : SOp I J) (i : J) (j : I) {u} (h : FinSupp u) (q) :
    A (solo j u) (q.1, i) = A.cell i j u q := by
  refine h.induction (fun u => A (solo j u) (q.1, i) = A.cell i j u q) ?_ ?_ ?_ ?_
  · simp
  · intro _; rw [solo_unit, MatOp.ap_unit, MatOp.ap_unit]; rfl
  · intro c x ih; simp only [map_smul, Pi.smul_apply, ih]
  · intro x y ih ig; simp only [map_add, Pi.add_apply, ih, ig]

theorem face_solo [BaseAPI] [Fintype I] (i : I) {u} (h : FinSupp u) (x) :
    stoFn (solo i u) x = face x u • Micro.unit i := by
  refine h.induction (fun u => stoFn (solo i u) x = face x u • Micro.unit i) ?_ ?_ ?_ ?_
  · simp
  · intro q
    unfold face
    rw [solo_unit, stoFn_unit]
    change _ = stoFn _ x () • _
    rw [stoFn_unit, sWave, sWave, Pi.smul_apply, unit_apply, ite_eq_left (Subsingleton.elim ..),
      smul_eq_mul, mul_one]
  · intro c u e
    rw [map_smul, map_smul, Pi.smul_apply, e, smul_smul, map_smul, smul_eq_mul]
  · intro u v a b
    rw [map_add, map_add, Pi.add_apply, a, b, map_add, add_smul]

/-- Scalar action, represented by the line operator. -/
def Solo (A : SOp I I) (L : Op) : Prop :=
  ∀ i j, A.cell i j = (Micro.unit j i) • L

theorem solo_of (A : SOp I I) (L : Op) (f : S3.Freq → S3.Freq → ℂ)
    (ha : ∀ q p, A.get q p = f q.1 p.1 * Micro.unit p.2 q.2)
    (hl : ∀ q p, L.get q p = f q.1 p.1 * Micro.unit p.2 q.2) :
    Solo A L := by
  refine fun i j => MatOp.ext fun q p => ?_
  rw [MatOp.smul_get, hl, unit_apply p.2, ite_eq_left (Subsingleton.elim q.2 p.2), mul_one,
      smul_eq_mul, mul_comm]
  exact ha (q.1, i) (p.1, j)

theorem Solo.ap {A : SOp I I} {L} (h : Solo A L) (i) {u} (hu : FinSupp u) :
    A (solo i u) = solo i (L u) := by
  funext ⟨p, j⟩
  have e := ap_solo A j i hu (p, ())
  rw [h, MatOp.smul_ap, Pi.smul_apply, smul_eq_mul, mul_comm] at e
  exact e

theorem solo_frame (k) : Solo (sframeOp (I := I) k) (sframeOp k) :=
  solo_of _ _ (fun q p => spaceWaves.cf₀ (Qderiv k (S3.psi p)) q)
    (sframeOp_get k) (sframeOp_get k)

theorem solo_left (x) : Solo (leftShift (I := I) x) (leftShift x) :=
  solo_of _ _ (fun q p => spaceWaves.cf₀ (fun y => S3.psi p (x*y)) q)
    (leftShift_get x) (leftShift_get x)

theorem solo_right (x) : Solo (rightShift (I := I) x) (rightShift x) :=
  solo_of _ _ (fun q p => spaceWaves.cf₀ (fun y => S3.psi p (y*x)) q)
    (rightShift_get x) (rightShift_get x)

theorem solo_tint [BaseAPI] {f} (h : Continuous f) :
    Solo (sscalarOp (I := I) f) (tint f) :=
  solo_of _ _ (fun q p => ∫ x, conj (S3.psi q x) * (f x * S3.psi p x) ∂area3)
    (sscalarOp_get (area_int h)) (sscalarOp_get (area_int h))

theorem test_fin [BaseAPI] {u : Line} (hu : FinSupp u) (w ζ l) :
    FinSupp (packetTest w ζ l u) := by
  obtain ⟨_, t⟩ := exists_tone hu
  exact (t.test hu ..).fin bddAbove_Iic

theorem solo_test [BaseAPI] (i : I) {u : Line} (hu : FinSupp u) (w ζ l) :
    packetTest w ζ l (solo i u) = solo i (packetTest w ζ l u) := by
  induction l with
  | nil => simp [packetTest_nil]
  | cons j l ih =>
    simp only [packetTest_cons, MatOp.smul_ap, MatOp.mul_ap_finSupp (solo_fin i hu),
      MatOp.mul_ap_finSupp hu, ih, MatOp.sub_ap, MatOp.one_ap, map_smul, map_sub]
    rw [(solo_frame _).ap _ (test_fin hu ..)]

end

section

variable {I J L : Type}

/-- The scalar-to-scalar slot of a spin synthesis matrix.
We add a trivial component index to the spatial side. -/
def slot (M : MatOp (L × I) (S3.Freq × J)) (i : J) (j : I) : MatOp L Note :=
  ⟨fun q a => M.get (q.1, i) (a, j)⟩

theorem slot_get (M : MatOp (L × I) (S3.Freq × J)) (i j q a) :
    (slot M i j).get q a = M.get (q.1, i) (a, j) := rfl

/-- Convert line matrix to a frequency-only output. -/
def bare (M : MatOp L Note) : MatOp L S3.Freq := MatOp.pr () ⊚ M

theorem bare_get (M : MatOp L Note) (p a) : (bare M).get p a = M.get (p, ()) a := by
  rw [bare, MatOp.mul_get, MatOp.pr_ap]
  rfl

theorem entry_slot (M : MatOp (L × I) (S3.Freq × J)) (i j) :
    M.entry i j = bare (slot M i j) :=
  MatOp.ext fun _ _ => by rw [bare_get]; rfl

variable {T U : MatOp (L × I) (S3.Freq × J)}

theorem slot_sub (T U : MatOp (L × I) (S3.Freq × J)) (i j) :
    slot (T - U) i j = slot T i j - slot U i j := MatOp.ext fun _ _ => rfl

theorem slot_mul_diag (T : MatOp (L × I) (S3.Freq × J)) (d i j) :
    slot (T ⊚ MatOp.diag d) i j = slot T i j ⊚ MatOp.diag (fun a => d (a, j)) :=
  MatOp.ext fun _ _ => by rw [slot_get, MatOp.mul_diag_get, MatOp.mul_diag_get]; rfl

theorem slot_mul (A : SOp I J) (M : MatOp (L × I) (S3.Freq × I))
    (i : J) (j : I) (T : MatOp L Note)
    (ht : ∀ a, M.col (a, j) = solo j (T.col a)) (hf : T.ColFin) :
    slot (A ⊚ M) i j = A.cell i j ⊚ T :=
  MatOp.ext fun _ a => by
    rw [slot_get, MatOp.mul_get, MatOp.mul_get, ht]
    exact ap_solo A i j (hf a) _

theorem slot_solo (M : MatOp (L × I) (S3.Freq × I))
    (i j : I) (T : MatOp L Note) (ht : ∀ a, M.col (a, j) = solo j (T.col a)) :
    slot M i j = (Micro.unit j i) • T :=
  MatOp.ext fun q a => by
    change M.col (a, j) (q.1, i) = _
    rw [ht, solo_apply, MatOp.smul_get, smul_eq_mul, mul_comm]
    rfl

end

theorem slot_omb {I J : Type} [Fintype I] [Fintype J]
    {L : Hy Type} {M : [UIdx] → MatOp (L × I) (S3.Freq × J)} {b : Budget} {C : Hy ℝ}
    (h : ∀ i j, OMB b 1 1 (slot M i j) C) :
    OMB b 1 1 M C := by
  refine RMB.of_entry (w := 1) (z := 1) (fun i j => ?_)
  have hp : OMB b 1 1 (MatOp.pr (K := S3.Freq) ()) 1 := .of_mbd (.of_forall (MBd.pr 1 ()))
  simp only [entry_slot, bare]
  simpa only [one_mul] using hp.mul (h i j)

/-! ## The abstract profile estimate -/

/-- The scalar packet matrix. -/
def pane (r : Rake) (t : ℝ) (s : Sense) : MatOp (Fin r.n) Note :=
  ⟨fun q j => conj ((r.read t s).get j q.1)⟩

theorem pane_get (r : Rake) (t s q j) : (pane r t s).get q j = conj ((r.read t s).get j q.1) :=
  rfl

theorem pane_solo (r : Rake) (t) {I : Type} (sg : I → Sense) (i a) :
    (r.readFiber t sg)†.col (a, i) = solo i ((pane r t (sg i)).col a) := by
  classical
  funext ⟨p, j⟩
  rw [MatOp.col, MatOp.dag_get, Rake.readFiber_get, solo_apply, unit_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero, mul_zero]

theorem unit_norm {I : Type} [Fintype I] (i : I) : ‖Micro.unit i‖ = 1 := by
  classical
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
      by_cases e : j=i <;> simp [e])
  · simpa [unit_apply] using norm_le_pi_norm (Micro.unit i) i

section

variable [Request] [Design] [Scene]

def Panels (p R : Hy ℝ) (r : Hy Rake) (t : Hy ℝ) : Prop :=
  ∀ s : Hy Sense, Rack p R (fun j => (r.pos t s j, r.freq t s j)) (pane r t s)

variable {p R t : Hy ℝ} {r : Hy Rake} [∀ [UIdx], Nonempty (Fin r.n)]

theorem Panels.fin (h : Panels p R r t) (s : Hy Sense) :
    Ev ((pane r t s).ColFin) :=
  ev_forall'.mpr (fun i => ((h s).packet i).fin)

variable {I : Type} [Fintype I]

theorem Panels.span (h : Panels p R r t) (sg : Hy (I → Sense))
    {A : Hy (SOp I I)} {L : Hy Op} {d : [UIdx] → Fin r.n × I → ℂ} {C : Hy ℝ}
    (ha : Ev (Solo A L))
    (line : ∀ j, OMB faint 1 1 (L ⊚ pane r t (sg j) -
      pane r t (sg j) ⊚ MatOp.diag (fun a => d (a, j))) C) :
    OMB faint 1 1 (A ⊚ (r.readFiber t sg)† - (r.readFiber t sg)† ⊚ MatOp.diag d) C := by
  refine slot_omb (fun i j => ?_)
  have e := (line j).smul (a := Micro.unit j i) (.const _)
  simp only [one_mul] at e
  refine e.congr ?_
  filter_upwards [ha, h.fin (sg j)] with _ ha hf
  rw [slot_sub, slot_mul A _ i j _ (pane_solo r t sg j) hf, ha,
      slot_mul_diag, slot_solo _ _ _ _ (pane_solo r t sg j), MatOp.smul_mul, MatOp.smul_mul, smul_sub]

variable [BaseAPI] [TranslateAPI]

theorem Panels.profile (h : Panels p R r t) (sg : Hy (I → Sense)) :
    RakeProfile r (rakeWidth p R) t sg where
  left v := h.span sg (.of_forall (solo_left _)) (fun j => (h (sg j)).left v)
  right v := h.span sg (.of_forall (solo_right _)) (fun j => (h (sg j)).right v)
  scalar := by
    intro f L hL hf
    refine h.span sg (L := tint f) ?_ (fun j => (h (sg j)).scalar hL hf)
    filter_upwards [hL, hf] with _ hL hf
    exact solo_tint (((lipschitzWith_iff_dist_le_mul (K := ⟨_, hL⟩)).mpr
      (fun x y => by rw [dist_eq_norm]; exact hf x y)).continuous)
  packet l k := by
    have : Nonempty Sense := ⟨.pos⟩
    obtain ⟨C, c, cp, g⟩ := faint.uniform (fun (_ : Sense × Fin r.n × S3) => True)
      (fun z => (1 + dist z.2.2 (r.pos t z.1 z.2.1) / rakeWidth p R)^k *
        ‖face z.2.2 (packetTest (rakeWidth p R) (r.freq t z.1 z.2.1) l
          ((pane r t z.1).col z.2.1))‖)
      (fun _ => (massWidth p R)⁻¹)
      (fun z _ => (h z.1).test_peak z.2.1 l z.2.2 k)
    refine ⟨C, c, cp, ?_⟩
    filter_upwards [g, (h (.pos)).tight_width,
      show Ev (∀ s, (pane r t s).ColFin) from ev_forall'.mpr h.fin] with _ g hw hv
    intro j i x
    have hf := hv (sg i) j
    rw [pane_solo, solo_test i hf, face_solo i (test_fin hf ..), norm_smul, unit_norm,
        mul_one, pow_succ _ 2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le,
        div_eq_mul_inv C, ← abs_of_pos (show 0 < (_ * _)⁻¹ from inv_pos.mpr
          (mul_pos hw (Real.sqrt_pos.mpr hw)))]
    exact le_of_abs_le (g (sg i, j, x) trivial)

end
end

/-!
## The bilateral frame

The wind construction was scalar for positive sign. Reflect by
complex conjugation to obtain the two-sheeted analyzer.
-/

section

open Ultra Micro RM Action WGeo WGeo.Ray
open scoped ComplexConjugate Real Matrix

section SwapSheets
variable {I : Type}

def pale : Signed I :=
  ⟨id, fun _ => rfl, fun _ => 1, fun _ => rfl, fun _ => map_one _, fun _ => one_mul _⟩

abbrev wash : MatOp I Note →ₗ⋆[ℂ] MatOp I Note := pale.bars sbarSigned

variable (M : MatOp I Note)

theorem wash_get (i j) :
    (wash M).get i j = sbarSign i.1 * conj (M.get (sbarIdx i.1, i.2) j) := by
  simp only [wash, Signed.bars_get, pale, mul_one]
  rfl

theorem wash_col (j) : (wash M).col j = sbarOp (M.col j) :=
  funext fun i => by rw [sbarOp_apply]; exact wash_get M i j

theorem wash_wash : wash (wash M) = M := Signed.bars_bars ..

variable [BaseAPI]

theorem wash_mul (T : Op) (h : M.ColFin) :
    wash (T ⊚ M) = sbarMat T ⊚ wash M :=
  pale.bars_mul sbarSigned sbarSigned (.of_colFin h)

theorem wash_cross [Finite I] (N : MatOp I Note) :
    wash M ⊚ (wash N)† = sbarMat (M ⊚ N†) := by
  have hn : (N†).ColFin := fun _ => Set.toFinite _
  rw [sbarMat, Signed.bars_mul _ pale _ (.of_colFin hn),
    wash, Signed.dag_bars]

theorem wash_mbd {C : ℝ} (h : MBd 1 1 M C) : MBd 1 1 (wash M) C :=
  pale.mbd_bars _ h (fun _ => rfl) (fun _ => rfl)
end SwapSheets

theorem wash_omb [BaseAPI] {I : Hy Type} {M : [UIdx] → MatOp I Note}
    {C : Hy ℝ} {b : Budget} (h : OMB b 1 1 M C) : OMB b 1 1 (wash M) C := by
  obtain ⟨r,hr,g⟩ := h
  exact ⟨r, hr.mono (fun h => wash_mbd _ h), g⟩

abbrev twin : WaveIx → WaveIx := Swap.rev

theorem twin_inj : Function.Injective twin :=
  Function.Involutive.injective Swap.involutive

theorem twin_side (j : WaveIx) : (twin j).1 = -j.1 := rfl

theorem wash_block [KitPt] [Period] (h : Harness.Exact opH sliceH) (t i j) :
    sbarMat (block t (twin i) (twin j)) = block t i j := by
  ext q r
  refine Eq.trans ?_ (congrArg (fun T => T.get (q.1,i) (r.1,j)) (h.sbar t))
  simp only [scbarMat_get, sbarMat, Signed.bars_get]
  rfl

/-! ## The residual slot by slot -/

def paneSlope (r : Rake) (t : ℝ) (s : Sense) : MatOp (Fin r.n) Note :=
  ⟨fun q j => Complex.I * s.val * conj (deriv (fun v => (r.read v s).get j q.1) t)⟩

theorem paneSlope_get (r : Rake) (t s q j) :
    (paneSlope r t s).get q j =
      Complex.I * s.val * conj (deriv (fun v => (r.read v s).get j q.1) t) := rfl

theorem residual_slot [KitPt] [Period] (h : Harness.Exact opH sliceH)
    (r : Rake) (t i j) (hf : (pane r t j.1).ColFin) :
    slot (r.residual t)† i j =
      block t i j ⊚ pane r t j.1 - if i = j then paneSlope r t j.1 else 0 := by
  rw [Rake.residual, MatOp.dag_add, MatOp.dag_mul _ (sliceH t), h.sdag,
    block, ← slot_mul _ (r.matrix t)† _ _ _ (pane_solo r t Prod.fst j) hf]
  ext q a
  simp only [slot_get, MatOp.sub_get, MatOp.add_get, MatOp.dag_get, MatOp.diag_mul_get,
    Rake.matrixDeriv_get, Rake.matrix, Rake.readFiber_get]
  split
  · rename_i he
    subst j
    simp [Rake.iSign, Rake.side, paneSlope_get, sub_eq_add_neg, add_comm]
  · rename_i he
    simp [MatOp.zero_get, Ne.symm he]

section
variable {r : Rake} {p R s : ℝ}

theorem pane_neg (hr : r.Structured p R s) (t d) :
    pane r t (-d) = wash (pane r t d) := by
  ext
  simp [wash_get, pane_get, hr.conj_read]

theorem slope_neg (hr : r.Structured p R s) (t d) :
    paneSlope r t (-d) = wash (paneSlope r t d) := by
  ext q j
  have h := ((hr.contDiff d j (sbarIdx q.1)).differentiable (by simp) t).hasDerivAt
  rw [wash_get, paneSlope_get, paneSlope_get]
  simp_rw [hr.conj_read]
  rw [((deriv_conj h).const_mul _).deriv]
  simp
  ring

theorem pane_tone (hr : r.Tight p) (t d j) :
    Tone (belt p 22) ((pane r t d).col j) :=
  fun q h => hr.support _ _ _ _ (fun e => h (by
    rw [MatOp.col_apply, pane_get, e, map_zero]))

theorem pane_fin [BaseAPI] (hr : r.Tight p) (t d) : (pane r t d).ColFin :=
  fun j => (pane_tone hr t d j).fin bddAbove_Icc

theorem residual_twin [KitPt] [Period] [BaseAPI] (hr : r.Structured p R s)
    (h : Harness.Exact opH sliceH) (t i j) :
    wash (slot (r.residual t)† (twin i) (twin j)) = slot (r.residual t)† i j := by
  simp_rw [residual_slot h r t _ _ (pane_fin hr.toTight _ _)]
  rw [map_sub, wash_mul _ _ (pane_fin hr.toTight _ _), wash_block h, twin_side, pane_neg hr,
    wash_wash]
  simp only [twin_inj.eq_iff]
  split
  · rw [slope_neg hr, wash_wash]
  · rw [map_zero]
end

theorem residual_bound [Request] [Design] [Scene] [Kit] [BaseAPI]
    {p R s : Hy ℝ} {r : Hy Rake} (hr : Ev (r.Structured p R s))
    (h : Ev (Harness.Exact opH sliceH)) (t : Hy ℝ)
    (hw : ∀ (i : WaveIx) {j : WaveIx}, j.1 = .pos →
      OMB .base 1 1 (slot (r.residual t)† i j) 1) :
    OMB .base 1 1 (r.residual t) 1 := by
  suffices z : OMB .base 1 1 (r.residual t)† 1 from
    by simpa only [MatOp.dag_dag] using z.dag_one
  apply slot_omb
  intro i j
  cases hj : j.1
  · exact hw i hj
  · exact (wash_omb (hw (twin i) (j := twin j) (by rw [twin_side, hj]; rfl))).congr
      ((hr.and h).mono (fun a => residual_twin a.1 a.2 t i j))

namespace Coil

variable [KitPt] (c : Coil) (g : Ray.Metric) (p s : ℝ)

def side (t : ℝ) : Sense → MatOp (Fin c.n) Note
  | .pos => c.sheet p s t
  | .neg => wash (c.sheet p s t)

/-- Bilateral frame generated by an initial coil. -/
def frame : Rake where
  n := c.n
  read t d := ⟨fun j k => conj ((c.side p s t d).get (k,()) j)⟩
  pos t _ j := (c.track g p s t j).1
  freq t d j := match d with
    | .pos => (c.track g p s t j).2
    | .neg => -(c.track g p s t j).2

theorem frame_get (t d j k) :
    ((c.frame g p s).read t d).get j k = conj ((c.side p s t d).get (k,()) j) := rfl

theorem side_neg (t d) : c.side p s t (-d) = wash (c.side p s t d) := by
  cases d
  · rfl
  · exact (wash_wash _).symm

theorem pane_frame (t d) : pane (c.frame g p s) t d = c.side p s t d := by
  ext ⟨_,⟨⟩⟩
  rw [pane_get, frame_get, starRingEnd_self_apply]

variable {p} (h : Engine (chassis p) (motor p))

theorem side_tone (hp : 0 < p) (t d j) :
    Tone (belt p 21) ((c.side p s t d).col j) := by
  cases d
  · exact sheet_tone c s t hp _
  · rw [side, wash_col]
    exact (sheet_tone c s t hp _).bar

include h

theorem side_cd (d q j) : ContDiff ℝ 1 (fun t => (c.side p s t d).get q j) := by
  cases d
  · exact sheet_cd c s h _ _
  · simp only [side, wash_get]
    exact contDiff_const.mul (Complex.conjCLE.contDiff.comp (sheet_cd c s h _ _))

set_option backward.isDefEq.respectTransparency.types false in
theorem slope_frame (t) : paneSlope (c.frame g p s) t .pos = c.sheetSlope p s t := by
  ext ⟨q,⟨⟩⟩
  simp only [paneSlope_get, frame_get, side, (deriv_conj (sheet_der c s t h _ _)).deriv]
  simp [← mul_assoc, Sense.val]

variable [BaseAPI] (hc : c.Spans p)
include hc

theorem side_mbd (t d) : MBd 1 1 (c.side p s t d) 1 := by
  cases d
  · exact sheet_mbd c s t h hc
  · exact wash_mbd _ (sheet_mbd c s t h hc)

theorem side_tight (hp : 0 < p) (t d) :
    c.side p s t d ⊚ (c.side p s t d)† = MatOp.diag (fun i => rakeDiag p i.1) := by
  cases d
  · exact tight c s t h hc hp
  · rw [side, wash_cross, tight c s t h hc hp, sbarMat, Signed.bars_diag]
    simp [sbarSigned, rakeDiag, slam_bar]

set_option backward.isDefEq.respectTransparency.types false in
theorem frame_tight (hp : 0 < p) : (c.frame g p s).Tight p where
  contDiff d j k := Complex.conjCLE.contDiff.comp (side_cd c s h d (k,()) j)
  gram t d := by
    ext k l
    have e := congrArg (fun M => M.get (k,()) (l,())) (c.side_tight s h hc hp t d)
    have w (m) : ((c.frame g p s).read t d).col m = (c.side p s t d)†.col (m,()) :=
      funext (fun j => by rw [MatOp.col_apply, MatOp.col_apply, frame_get, MatOp.dag_get])
    simp only [MatOp.mul_get, MatOp.diag_get, MatOp.ap_eq, MatOp.dag_dag, w] at e ⊢
    exact e.trans (by simp [Micro.unit_apply])
  support t d j k hne := by
    exact belt_mono hp (by decide : 21 ≤ 22)
      (side_tone c s hp t d j (q := (k,())) (fun e => hne (by
        rw [MatOp.col_apply] at e; rw [frame_get, e, map_zero])))

variable [FlowTheory] {g}

set_option backward.isDefEq.respectTransparency.types false in
theorem structured (hp : 0 < p) (hg : Weather g) {R} (hR : R ≤ 1) :
    (c.frame g p s).Structured p R s where
  toTight := c.frame_tight g s h hc hp
  conj_read t d j k := by
    rw [frame_get, frame_get, side_neg, wash_get, map_mul, conj_sbarSign]
  pos_neg _ _ _ := rfl
  freq_neg t d j := by
    cases d
    · rfl
    · exact (neg_neg _).symm
  freq_band t ht d j := by
    have e := belt_mono hp (by decide : 42 ≤ 44)
      (norm_in (c.track_freq hg hp (show |t-s| ≤ 1 by linarith) j))
    cases d <;> simpa only [frame, norm_neg] using e
  pos_cont _ j := (shoot_cont hg.good s (c.prow_ne hp j)).fst
  freq_cont d j := by
    have e := (shoot_cont hg.good s (c.prow_ne hp j)).snd
    cases d
    · exact e
    · exact e.neg

omit h hc [BaseAPI] in
theorem frame_ray (hg : Good g) (hp : 0 < p) (u t d j) :
    flow g d u t ((c.frame g p s).pos u d j, (c.frame g p s).freq u d j) =
      ((c.frame g p s).pos t d j, (c.frame g p s).freq t d j) := by
  have e := hg.flow_comp .pos s u t (c.prow_ne hp j)
  cases d
  · exact e
  · exact (hg.flow_neg .pos u t (hg.flow_ne .pos s u (c.prow_ne hp j))).trans
      (by rw [e]; rfl)
end Coil

variable [Request] [Design] [Scene] {p R s t : Hy ℝ}

theorem Packet.wash [BaseAPI] [TranslateAPI] {v : Hy Point} {u : Hy Line}
    (h : Packet p R v u) : Packet p R (v.1,-v.2) (sbarOp u) := by
  unfold Packet
  simp only [leftMomentum, Matrix.mulVec_neg]
  exact Wrapped.bar h

/-! ## Canonical family -/

variable [CoilAPI]

def init : Hy (ℝ → ℝ → Coil) := CoilAPI.exists_family.choose

theorem charge (hs : RakeScale p R) : Charged p R (init p R) :=
  CoilAPI.exists_family.choose_spec p R hs

variable [Kit] [Yard]

@[instance_reducible] def provideRakeData : RakeData :=
  ⟨⟨fun p R s => (init p R).frame Yard.dome p s⟩⟩

attribute [local instance] provideRakeData

theorem canonical [UIdx] (p R s : ℝ) :
    rake p R s = (init p R).frame Yard.dome p s := rfl

theorem providePositive : RakePositive :=
  ⟨fun p R _ => (init p R).pos⟩

variable [Tailwind] [FlowTheory] [BaseAPI] [TranslateAPI]

theorem provideBasic : RakeBasic where
  structured {p R} hs s := by
    filter_upwards [Tailwind.calm, engine hs.p_pos, (charge hs).spans, hs.p_pos, hs.R_le]
      with _ hw he hc hp hR
    exact Coil.structured _ s he hc hp hw hR
  count hs _ := (charge hs).count

attribute [local instance] providePositive provideBasic

omit [FlowTheory] in
theorem pane_cost (hs : RakeScale p R) (s t : Hy ℝ) (d : Hy Sense) :
    Ev (MBd 1 1 (pane (rake p R s) t d) 1) := by
  filter_upwards [engine hs.p_pos, (charge hs).spans] with _ he hc
  rw [canonical, Coil.pane_frame]
  exact Coil.side_mbd _ s he hc t d

theorem residual_cost (hs : RakeScale p R) (s t : Hy ℝ) :
    OMB faint 1 1 ((rake p R s).residual t) 1 := by
  have hr := RakeBasic.structured hs s
  suffices OMB .base 1 1 ((rake p R s).residual t) 1 by
    obtain ⟨r,h,g⟩ := this
    exact ⟨r,h,by ugrow [g]⟩
  apply residual_bound hr Tailwind.exactness
  intro i j hj
  simp only [canonical] at hr ⊢
  refine (sheet_err (taut hs).1 (charge hs).spans s t i hj).congr ?_
  filter_upwards [Tailwind.exactness, hr, engine hs.p_pos] with _ h hr he
  rw [residual_slot h _ _ _ _ (pane_fin hr.toTight _ _), hj, Coil.pane_frame,
      Coil.slope_frame _ _ _ he]
  rfl

variable [KernelAPI] [SnapAPI] [SpatAPI]

theorem panels (hs : RakeScale p R) (ht : Ev (|t-s| ≤ 0.003 * R)) :
    Panels p R (rake p R s) t := by
  intro d
  have hr := RakeBasic.structured hs s
  refine ⟨hs, ?_, ⟨1, pane_cost hs s t d, by ugrow []⟩, ?_, ?_, fun j =>
    hr.mono fun h => pane_tone h.toTight t d j⟩
  · simpa only [Fintype.card_fin] using RakeBasic.count hs s
  · simp only [canonical, Coil.pane_frame]
    intro j
    have h := sheet_packet (charge hs) hs ((ht.and hs.R_pos).mono fun e =>
      e.1.trans (by linarith only [e.2])) j
    have hd : Ev (d = .pos ∨ d = .neg) := .of_forall (by intro; cases d <;> simp)
    rcases ev_or.mp hd with e|e
    · exact Packet.eq h (e.mono (fun a => by rw [a]; rfl)) (e.mono (fun a => by rw [a]; rfl))
    · exact Packet.eq (Packet.wash h) (e.mono (fun a => by rw [a]; rfl))
        (e.mono (fun a => by rw [a]; exact (wash_col _ _).symm))
  · intro j
    refine belt_bound hs.p_pos 46 ?_
    filter_upwards [hr, ht] with _ hr ht
    apply norm_in
    rw [left_rad]
    exact radial_in (hr.freq_band t ht d j)

theorem provideDynamics : RakeDynamics where
  rays {p R} hs s := (Tailwind.calm.and hs.p_pos).mono fun h =>
    Coil.frame_ray (init p R) s h.1.good h.2
  residual := residual_cost
  profile {p R s t} hs ht := by
    have : ∀ [UIdx], Nonempty (Fin (rake p R s).n) := by
      intro; exact ⟨⟨0, RakePositive.pos ..⟩⟩
    intro I _ sg
    exact (panels hs ht).profile sg

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Front.Loom.provideRakeData
  SmoothBranching.ADS.Front.Loom.providePositive
  SmoothBranching.ADS.Front.Loom.provideBasic
  SmoothBranching.ADS.Front.Loom.provideDynamics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
