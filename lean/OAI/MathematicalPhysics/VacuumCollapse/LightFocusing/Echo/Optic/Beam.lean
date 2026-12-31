module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Optic
import all OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ellipse estimate

In `Variation` we derived

  l' = β l,    G (f' + β f) = l,

with f = 0 initially, G periodic positive definite and β diagonal positive.
In particular (f·l)' = s·G s where s = f' + β f. For C large enough

  (|l|² + |f|²)' ≤ C (f·l)'.

Indeed this is a comparison of periodic quadratic forms in (f,s),
where if the RHS vanishes at a nonzero (f,s) the LHS is strictly negative.

As l grows exponentially (unless zero), after any positive delay we get
c |l|² + |f|² ≤ C f·l, a closed cone missing both axes (except the origin).
In particular f vanishes iff l does. And now the squared length and
the comparison ellipse, divided by a common exponential, are periodic
quadratic forms in (f,l) strictly positive on this cone (except at zero).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.Ray
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open StableAttractors StableAttractors.Extensions
open scoped StableAttractors.Price

variable (o : Optic)

/-! ## Comparing periodic forms -/

abbrev Two := X 2 × X 2

structure Charge (L : ℝ) (q : ℝ → Two → ℝ) : Prop where
  cont : Continuous (Function.uncurry q)
  periodic : Function.Periodic q L
  scale : ∀ t (c : ℝ) x, q t (c • x) = c ^ 2 * q t x

namespace Charge

variable {L : ℝ} {q h k : ℝ → Two → ℝ}

theorem zero (Q : Charge L q) (t : ℝ) : q t 0 = 0 := by
  simpa using Q.scale t 0 0

theorem compare (Q : Charge L q) (H : Charge L h) (K : Charge L k) (pos : 0 < L)
    (hn : ∀ t x, 0 ≤ h t x)
    (strict : ∀ t x, k t x ≤ 0 → x ≠ 0 → h t x = 0 → q t x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x, k t x ≤ 0 → q t x ≤ C * h t x := by
  let S := ((Icc 0 (0 + L)) ×ˢ Metric.sphere 0 1) ∩ {x | k x.1 x.2 ≤ 0}
  have hs : IsCompact S := (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right
    (isClosed_le K.cont continuous_const)
  let U (r : ℝ) := {x : ℝ × Two | q x.1 x.2 < r * h x.1 x.2}
  have mono : Monotone U := fun _ _ l x m =>
    lt_of_lt_of_le m (mul_le_mul_of_nonneg_right l (hn _ _))
  have cover : S ⊆ ⋃ r, U r := by
    rintro ⟨t, x⟩ ⟨⟨-, m⟩, hk⟩
    rw [mem_iUnion]
    rcases (hn t x).lt_or_eq with p | e
    · obtain ⟨r, hr⟩ := exists_gt (q t x / h t x)
      exact ⟨r, (div_lt_iff₀ p).mp hr⟩
    refine ⟨0, ?_⟩
    change q t x < 0 * _
    rw [zero_mul]
    exact strict t x hk (by rintro rfl; simp at m) e.symm
  obtain ⟨r, hr⟩ := hs.elim_directed_cover U
    (fun _ => isOpen_lt Q.cont (continuous_const.mul H.cont)) cover mono.directed_le
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t x hk => ?_⟩
  obtain rfl | ne := eq_or_ne x 0
  · simp [Q.zero, H.zero]
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico pos t 0).exists
  have hs' : (t + m • L, ‖x‖⁻¹ • x) ∈ S := by
    refine ⟨⟨Ico_subset_Icc_self hm, ?_⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) ne
    change k _ _ ≤ 0
    rw [K.periodic.zsmul m t, K.scale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hk
  have lt : q (t + m • L) (‖x‖⁻¹ • x) < max r 1 * h _ _ :=
    mono (le_max_left r 1) (hr hs')
  rw [Q.periodic.zsmul m t, H.periodic.zsmul m t, Q.scale, H.scale,
      mul_left_comm (max r 1)] at lt
  exact (lt_of_mul_lt_mul_left lt (sq_nonneg _)).le

end Charge

/-! ## Derivative inequality -/

def growth (t : ℝ) (x : Two) : ℝ :=
  let y := o.gram t x.2
  2 * (x.1 ⬝ᵥ (x.2 - o.β * x.1) + y ⬝ᵥ (o.β * y))

def work (t : ℝ) (x : Two) : ℝ := x.2 ⬝ᵥ o.gram t x.2

theorem gram_nonneg (t : ℝ) (x : X 2) : 0 ≤ x ⬝ᵥ o.gram t x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  exact (o.gram_pos t ne).le

theorem dot_pos (x : X 2) (ne : x ≠ 0) : 0 < x ⬝ᵥ (o.β * x) := by
  have h (i) := o.β_pos i
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  change x i ≠ 0 at hi
  exact Finset.sum_pos' (fun j _ => by simp only [Pi.mul_apply]; price [h j])
    ⟨i, Finset.mem_univ i, by simp only [Pi.mul_apply]; price [h i]⟩

theorem growth_bound : ∃ C : ℝ, ∀ t x, o.growth t x ≤ C * o.work t x := by
  have cont : Continuous (fun p : ℝ × Two => o.gram p.1 p.2.2) :=
    o.continuous_gram.comp (f := fun p : ℝ × Two => (p.1, p.2.2))
      (continuous_fst.prodMk continuous_snd.snd)
  have Q : Charge o.L o.growth := by
    constructor
    · exact continuous_const.mul
        ((continuous_snd.fst.dotProduct
          (continuous_snd.snd.sub (continuous_const.mul continuous_snd.fst))).add
          (cont.dotProduct (continuous_const.mul cont)))
    · intro t; funext x; rw [growth, growth, o.periodic_gram t]
    · intro t c x
      simp only [growth, Prod.smul_fst, Prod.smul_snd, o.gram_smul,
        mul_smul_comm, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_add, ← mul_add, ← mul_assoc c, ← pow_two, mul_left_comm]
  have H : Charge o.L o.work := by
    constructor
    · exact continuous_snd.snd.dotProduct cont
    · intro t; funext x; rw [work, work, o.periodic_gram t]
    · intro t c x
      rw [work, work, Prod.smul_snd, o.gram_smul, smul_dotProduct, dotProduct_smul,
        smul_smul, ← pow_two, smul_eq_mul]
  have K : Charge o.L (fun _ _ => 0) := ⟨continuous_const, fun _ => rfl, by simp⟩
  have strict t x (ne : x ≠ 0) (h : o.work t x = 0) : o.growth t x < 0 := by
    have e : x.2 = 0 := by_contra fun n => (o.gram_pos t n).ne' h
    have p := o.dot_pos x.1 (fun z => ne (Prod.ext z e))
    simp only [growth, e, o.gram_zero, zero_sub, zero_dotProduct, dotProduct_neg, add_zero]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos p)
  obtain ⟨C, -, bound⟩ := Q.compare H K o.dom.pos
    (fun t x => o.gram_nonneg t x.2) (fun t x _ => strict t x)
  exact ⟨C, fun t x => bound t x le_rfl⟩

def energy (C : ℝ) (u y : X 2) := u ⬝ᵥ u + y ⬝ᵥ y - C * (u ⬝ᵥ y)

theorem β_dot (u y : X 2) : (o.β * u) ⬝ᵥ y = u ⬝ᵥ (o.β * y) := by
  simp [dotProduct, mul_left_comm, mul_assoc]

theorem energy_decreases :
    ∃ C, ∀ a p, Antitone (fun t => energy C (o.f a p t) (o.l a p t)) := by
  obtain ⟨C, h⟩ := o.growth_bound
  refine ⟨C, fun a p => ?_⟩
  let x t := (o.f a p t, deriv (o.f a p) t + o.β * o.f a p t)
  refine antitone_of_hasDerivAt_nonpos ?_ (f' := fun t => o.growth t (x t) - C * o.work t (x t))
    (fun t => sub_nonpos.mpr (h t _))
  intro t
  dsimp only [growth, work, x]
  rw [o.quadrature, add_sub_cancel_right, mul_add, two_mul, two_mul,
    add_dotProduct, o.β_dot]
  have df := (o.diff_f a p t).hasDerivAt
  have dl := o.deriv_l a p t
  have fu := df.dotProd df
  rw [dotProduct_comm] at fu
  have lu := dl.dotProd dl
  rw [dotProduct_comm] at lu
  exact (fu.add lu).sub ((df.dotProd dl).const_mul _)

/-! ## Cone pinching -/

def pinch (r C : ℝ) (_ : ℝ) (x : Two) :=
  energy C x.1 x.2 - r * (x.2 ⬝ᵥ x.2)

theorem cone {a b : ℝ} (lt : a < b) :
    ∃ r C, r < 1 ∧ ∀ t, b ≤ t → ∀ p, pinch r C t (o.f a p t, o.l a p t) ≤ 0 := by
  obtain ⟨C, h⟩ := o.energy_decreases
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image o.β Finset.univ_nonempty
  refine ⟨exp (2 * o.β j * (a - b)), C, exp_lt_one_iff.mpr ?_, fun t le p => ?_⟩
  · price [o.β_pos j]
  refine sub_nonpos.mpr ((h a p (lt.le.trans le)).trans ?_)
  dsimp only
  rw [o.init]
  simp only [energy, zero_dotProduct, zero_add, mul_zero, sub_zero]
  simp only [dotProduct, l, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : exp (2 * (o.β i * a)) ≤ exp (2 * o.β j * (a - b)) * exp (2 * (o.β i * t)) := by
    rw [← exp_add, exp_le_exp]
    price [o.β_pos i, hj i (Finset.mem_univ i)]
  have sq_exp (x : ℝ) : exp x ^ 2 = exp (2 * x) := by rw [sq, two_mul, exp_add]
  rw [← sq, ← sq, mul_pow, mul_pow, sq_exp, sq_exp, ← mul_assoc (exp _)]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem pinched {r C t : ℝ} (hr : r < 1) {u y : X 2} (h : pinch r C t (u, y) ≤ 0) :
    u = 0 ↔ y = 0 := by
  have n (x : X 2) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  dsimp only [pinch, energy] at h
  constructor
  · rintro rfl
    simp only [zero_dotProduct, mul_zero, zero_add, sub_zero, sub_nonpos] at h
    apply dotProduct_self_eq_zero.mp
    apply le_antisymm _ (n y)
    by_contra! ne
    exact hr.not_ge ((mul_le_mul_iff_of_pos_right ne).mp ((one_mul _).trans_le h))
  · rintro rfl
    simp only [dotProduct_zero, add_zero, mul_zero, sub_zero] at h
    exact dotProduct_self_eq_zero.mp (h.antisymm (n u))

theorem kernel (a t : ℝ) (p : X 3) (ht : a < t) :
    displacement o.P o.ray a t p = 0 ↔ ∃ c : ℝ, p = c • (o.ray a).2 := by
  obtain ⟨_, _, hr, h⟩ := o.cone ht
  have cons (x : X 3) : X.cons 0 x = 0 ↔ x = 0 := by
    constructor
    · intro he
      rw [← X.tail_cons 0 x, he]
      rfl
    · rintro rfl; simp
  rw [displacement_eq, cons, smul_eq_zero_iff_right (exp_ne_zero _), mix_zero,
    pinched hr (h t le_rfl p), ← R_zero]
  simp [l, funext_iff, exp_ne_zero]

theorem charge_pinch (L r C : ℝ) : Charge L (pinch r C) where
  cont := by unfold Function.uncurry pinch energy; fun_prop
  periodic _ := rfl
  scale t c x := by
    simp only [pinch, energy, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring

/-! ## Size and ellipse -/

def actual (t : ℝ) (x : Two) := o.pulse t * (x.1 ⬝ᵥ o.gram t x.1)

theorem size (a t : ℝ) (p : X 3) :
    sizeSq o.P o.ray a t p =
      exp (-(2 - o.κ) * t) * o.actual t (o.f a p t, o.l a p t) := by
  have e : place o.ray t = o.x t := rfl
  rw [sizeSq, e, P_x, displacement_eq, Mat.smul_bil, Mat.bil_slice,
    Mat.bil_smul_left, Mat.bil_smul_right, actual, gram_dot,
    mul_inv_cancel_left₀ (o.pulse_pos t).ne']
  simp only [smul_eq_mul]
  price +logs

theorem charge_actual : Charge o.L o.actual where
  cont := (o.continuous_pulse.comp continuous_fst).mul (continuous_snd.fst.dotProduct
    (o.continuous_gram.comp (f := fun p : ℝ × Two => (p.1, p.2.1))
      (continuous_fst.prodMk continuous_snd.fst)))
  periodic t := by funext x; rw [actual, actual, o.periodic_pulse t, o.periodic_gram t]
  scale _ _ _ := by
    rw [actual, actual, Prod.smul_fst, gram_smul, smul_dotProduct,
      dotProduct_smul, smul_smul, ← sq, smul_eq_mul, mul_left_comm]

def q (i : Fin 2) := (1 - o.κ + o.b i) / (2 - o.κ)

def base (d : ℝ → ℝ) (t : ℝ) := exp ((2 - o.κ) * t) * d t

def ideal (d : ℝ → ℝ) (t : ℝ) (x : Two) := ellipse o.q (o.base d t) x.2

variable {d : ℝ → ℝ} (hd : o.Scale d)
include hd

theorem base_pos (t : ℝ) : 0 < o.base d t :=
  mul_pos (exp_pos _) (hd.pos _)

theorem ideal_pos (t : ℝ) {x : Two} (ne : x.2 ≠ 0) : 0 < o.ideal d t x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  unfold ideal ellipse
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
    sq_pos_of_ne_zero (mul_ne_zero (rpow_pos_of_pos (o.base_pos hd t) _).ne' hi)⟩

theorem model (a t : ℝ) (p : X 3) :
    ellipse o.q (d t) (o.R a p) =
      exp (-(2 - o.κ) * t) * o.ideal d t (o.f a p t, o.l a p t) := by
  simp only [ideal, ellipse, l, base, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.mul_rpow (exp_pos _).le (hd.pos t).le, ← Real.exp_mul]
  have eq : (2 - o.κ) * t * o.q i + o.β i * t = (2 - o.κ) * t / 2 := by
    unfold q β
    have pos : 0 < 2 - o.κ := by price [show o.κ < 1 from o.slow]
    rw [mul_right_comm, mul_div_cancel₀ _ pos.ne']
    price
  rw [mul_mul_mul_comm, ← exp_add, eq, mul_pow (exp _), sq (exp _), ← exp_add,
    add_halves, neg_mul, exp_neg, inv_mul_cancel_left₀ (exp_ne_zero _)]

theorem charge_ideal : Charge o.L (o.ideal d) where
  cont := by
    have b : Continuous (o.base d) := by unfold base; have := hd.continuous; fun_prop
    unfold Function.uncurry ideal ellipse
    exact continuous_finsetSum _ (fun i _ =>
      (((b.comp continuous_fst).rpow_const (fun _ => Or.inl (o.base_pos hd _).ne')).mul
        ((continuous_apply i).comp continuous_snd.snd)).pow 2)
  periodic t := by
    have e : o.base d (t + o.L) = o.base d t := by
      rw [base, base, hd.shift]
      price +logs
    funext x
    rw [ideal, ideal, e]
  scale t c x := by
    simp only [ideal, ellipse, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_left_comm, mul_pow]

/-- The displacement estimate. -/
public theorem beam : Beam o.P o.ray d := by
  refine ⟨fun a t => ?_, o.kernel, o.q, ?_, ?_, ?_⟩
  · exact (o.sol_P.mono (subset_univ (uIcc a t))).flows.differentiableAt
  · unfold q κ b
    exact div_pos (by price [o.slow, o.mark.ordered.pos]) (by price [o.slow])
  · unfold q κ b
    exact (div_lt_div_iff_of_pos_right (by price [o.slow])).mpr
      (by price [o.mark.ordered.lt])
  intro a
  obtain ⟨t₀, lt⟩ := exists_gt a
  obtain ⟨r, B, hr, hk⟩ := o.cone lt
  have K := charge_pinch o.L r B
  have axes t x (h : pinch r B t x ≤ 0) (ne : x ≠ 0) : x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    have e : x.1 = 0 ↔ x.2 = 0 := pinched hr h
    exact ⟨fun z => ne (Prod.ext z (e.mp z)), fun z => ne (Prod.ext (e.mpr z) z)⟩
  have ap t x (h : pinch r B t x ≤ 0) (ne : x ≠ 0) : 0 < o.actual t x :=
    mul_pos (o.pulse_pos t) (o.gram_pos t (axes t x h ne).1)
  obtain ⟨c, hc, lo⟩ := (o.charge_ideal hd).compare o.charge_actual K o.dom.pos
    (fun t _ => mul_nonneg (o.pulse_pos t).le (o.gram_nonneg t _))
    (fun t x h ne e => ((ap t x h ne).ne' e).elim)
  obtain ⟨C, hC, hi⟩ := o.charge_actual.compare (o.charge_ideal hd) K o.dom.pos
    (by intro _ _; unfold ideal ellipse; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun t x h ne e => ((o.ideal_pos hd t (axes t x h ne).2).ne' e).elim)
  refine ⟨o.R a, o.R_zero a, c⁻¹, C, inv_pos.mpr hc, hC, ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht p
  rw [o.size, o.model hd, inv_mul_le_iff₀ hc, mul_left_comm c, mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left (lo t _ (hk t ht p)) (exp_pos _).le,
    mul_le_mul_of_nonneg_left (hi t _ (hk t ht p)) (exp_pos _).le⟩

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic
