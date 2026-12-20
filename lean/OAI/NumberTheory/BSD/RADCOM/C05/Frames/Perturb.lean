module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Compass

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius Gauss.SignMetric MatMeasure

/-- Perturbation parameters and law, indexed by the dial's natural parameter.
Dimension m=n^16. The law's PSD support isn't needed in the finite estimate;
rather it ensures that the flatness loss term is small on average in the application. -/
structure Dial where
  n : ℕ
  pos : 0 < n
  δ : ℝ
  nn : 0 ≤ δ
  law : Noise n δ

namespace Dial

variable (d : Dial)

abbrev m := d.n ^ 16
abbrev μ := d.law.μ
def s := 1 / (d.n : ℝ)^14
def τ := d.m / (d.n : ℝ)

theorem np : 0 < (d.n : ℝ) := Nat.cast_pos.mpr d.pos

theorem mp : 0 < d.m := pow_pos d.pos _

theorem sp : 0 < d.s := one_div_pos.mpr (pow_pos d.np _)

theorem τp : 0 < d.τ := div_pos (Nat.cast_pos.mpr d.mp) d.np

theorem ms : d.m * d.s = (d.n : ℝ)^2 := by
  rw [m, Nat.cast_pow, s]
  have := d.np
  field_simp

/-- The translated-noise telescoping estimate. -/
theorem drop_avg {k : ℕ}
    {t : ℝ} (ht : 0 < t) (hkt : k * t = d.s)
    (q : Sign d.m) {f g : Mat d.m → ℝ} {M : ℝ}
    (fc : Continuous f) (fb : ∀ X, |f X| ≤ M)
    (gp : Pleasant g) (gn : ∀ X, 0 ≤ g X)
    (eq : ∀ X, t * f X = g X - g (X + t • dir q)) :
    avg d.μ f ≤ d.m * avg d.μ g / d.n^2 + d.δ * M := by
  let F (j : ℕ) := avg d.μ (fun X => g (X + (j * t) • dir q))
  have step (j : ℕ) (hj : j < k) :
      t * (avg d.μ f - d.δ * M) ≤ F j - F (j+1) := by
    have b : ‖(j * t) • dir q‖ ≤ d.s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), dir_norm d.mp, mul_one, ← hkt]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) ht.le
    have h := d.law.shift ((dir_symm q).smul _) b fc fb
    calc
      _ ≤ t * avg d.μ (fun X => f (X + (j * t) • dir q)) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h).1]) ht.le
      _ = _ := by
        unfold F
        rw [← avg_const_mul, ← avg_sub]
        refine avg_congr fun X => ?_
        rw [eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, add_assoc]
  have sum := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj => step j (Finset.mem_range.mp hj))
  have h0 : F 0 = avg d.μ g := by simp [F]
  have h1 : 0 ≤ F k := ann _ fun _ => gn _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hkt,
    Finset.sum_range_sub', h0] at sum
  rw [← sub_le_iff_le_add, le_div_iff₀' (pow_pos d.np _), ← d.ms, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum.trans (sub_le_self _ h1)) (by positivity)

/-- Gross error budget beyond the shift term, linear in squared slope,
flatness loss and squared design mass. -/
def budget (sig2 L J : ℝ) :=
  d.τ * (d.n^2 * sig2 + L) + d.τ⁻¹ * (J + d.n^2 * sig2)

theorem budget_nn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ d.budget x y z := by
  have := d.τp; unfold budget; positivity

theorem budget_mono {x y z x' y' z' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    d.budget x y z ≤ d.budget x' y' z' :=
  add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hy) d.τp.le)
    (mul_le_mul_of_nonneg_left
      (add_le_add hz (mul_le_mul_of_nonneg_left hx (sq_nonneg _))) (inv_pos.mpr d.τp).le)

private theorem young (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    (a + b) * (c + a) ≤ t * (a^2 + b^2) + t⁻¹ * (c^2 + a^2) := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add t (_ * _), ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne']
  linarith [sq_nonneg (t*(a+b) - (c+a)), sq_nonneg (t*(a-b)), sq_nonneg (c-a)]

theorem budget_le (x y z : ℝ) (hy : 0 ≤ y) :
    (d.n * x + Real.sqrt y) * (z + d.n * x) ≤ d.budget (x^2) y (z^2) := by
  simpa only [mul_pow, Real.sq_sqrt hy, budget] using young (d.n * x) (Real.sqrt y) z d.τp

end Dial

variable {κ : Bool → ℝ} {A : Arena κ}

namespace Dial

variable (d : Dial)

def lossAvg (h : A.Grade) (C : Mat d.m →ₗ[ℝ] A.U) :=
  avg d.μ (fun X => A.loss h C (X-1))

def mass (C : Mat d.m →ₗ[ℝ] A.U) :=
  avg d.μ (fun X => ‖C X‖ ^ 2)

theorem lossAvg_nn [A.Valid] (h : A.Grade) (C : Mat d.m →ₗ[ℝ] A.U) :
    0 ≤ d.lossAvg h C := ann _ fun _ => A.loss_nn ..

theorem mass_nn (C : Mat d.m →ₗ[ℝ] A.U) :
    0 ≤ d.mass C := ann2 _ (by fun_prop)

variable (p : Plan A d.m) (C : Mat d.m →ₗ[ℝ] A.U)

def bound (sig2 : ℝ) : ℝ :=
  d.budget sig2 (d.lossAvg p.h C) (d.mass C) / d.n^2 + d.δ * (2 * p.hatS)

theorem bound_nn [A.Valid] {x} (hx : 0 ≤ x) : 0 ≤ d.bound p C x :=
  add_nonneg
    (div_nonneg (d.budget_nn hx (d.lossAvg_nn ..) (d.mass_nn ..)) (sq_nonneg _))
    (mul_nonneg d.nn (mul_nonneg (by norm_num) p.hatS_nn))

theorem bound_mono {x y} (h : x ≤ y) : d.bound p C x ≤ d.bound p C y :=
  add_le_add
    (div_le_div_of_nonneg_right (d.budget_mono h le_rfl le_rfl) (sq_nonneg _)) le_rfl

/-! ## Perturbation data -/

def base := (d.n : ℝ) • p.K
def f (X) := A.p p.h (C X)
def Y (X) := A.Y p.h (d.base p) (d.f p C X)
def H (X Z) := d.Y p C X ⬝ d.f p C Z - ⟪C X, C Z⟫
def drift (X) := dist (d.Y p C X) (d.f p C X)

variable [A.Valid]

theorem good : A.good (d.base p) := good_smul d.np.le p.good_K

@[fun_prop] theorem cont_f : Continuous (d.f p C) :=
  (A.cont_p _).comp C.continuous_of_finiteDimensional
@[fun_prop] theorem ple_f : Pleasant (d.f p C) := by unfold f; fun_prop
theorem norm_f (X) : ‖d.f p C X‖ = ‖C X‖ := norm_p ..

theorem dist_f {t : ℝ} (ht : 0 ≤ t) (X Z) :
    dist (d.f p C (X + t • Z)) (d.f p C X) ≤ t * ‖d.f p C Z‖ := by
  rw [norm_f]
  unfold f
  rw [map_add, map_smul]
  apply (dist_p ..).trans_eq
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]

@[fun_prop] theorem cont_Y : Continuous (d.Y p C) :=
  (A.lip_Y _ (d.good p)).continuous.comp (d.cont_f p C)
@[fun_prop] theorem ple_Y : Pleasant (d.Y p C) :=
  (Pleasant.of_lipschitz (A.lip_Y _ (d.good p))).comp (d.ple_f p C)

@[fun_prop] theorem ple_H :
    Pleasant (fun x : Mat d.m × Mat d.m => d.H p C x.1 x.2) := by
  unfold H; fun_prop

@[fun_prop] theorem ple_drift : Pleasant (d.drift p C) := by unfold drift; fun_prop

omit [A.Valid] in
theorem drift_nn (X) : 0 ≤ d.drift p C X := dist_nonneg

theorem norm_Y (X) : ‖d.Y p C X‖ ≤ ‖C X‖ + d.n * p.slope := by
  apply (A.norm_Y _ (d.good p) _).trans_eq
  rw [norm_f, base, A.norm_G_smul _ p.good_K d.np.le]; rfl

theorem H_nn (X Z) : 0 ≤ d.H p C X Z := by
  rw [H, sub_nonneg, Y]
  apply le_trans _ (A.support_Y _ (d.good p) _ _)
  rw [base, map_smul, smul_eq_mul]
  exact (A.dot_p p.h ..).trans (le_add_of_nonneg_left (mul_nonneg d.np.le (p.d_K _)))

theorem diag_le (X) :
    d.H p C X X + d.drift p C X ^ 2 ≤ d.n * p.slope * ‖d.Y p C X‖ := by
  have eq : A.d p.h (d.Y p C X) (d.base p) + d.Y p C X ⬝ d.f p C X =
      ‖d.Y p C X‖ ^ 2 := by
    rw [Room.symm]; exact A.Y_eq _ (d.good p) _
  calc
    _ = A.d p.h (d.Y p C X) (d.base p) := by
      rw [H, real_inner_self_eq_norm_sq, drift, sqdist, norm_f]; linarith only [eq]
    _ ≤ _ := by
      apply (A.d_slope _ (d.good p) _).trans_eq
      rw [base, A.norm_G_smul _ p.good_K d.np.le]; rfl

theorem directions (X B) :
    d.m * avg (signLaw d.m) (fun q => d.H p C X (dir q)) ≤
      d.H p C X (B + 1) + Real.sqrt (A.loss p.h C B) * ‖d.Y p C X‖ := by
  apply (le_add_of_nonneg_left (d.H_nn p C X B)).trans
  have lin : d.m * ⟪C X, C (avg (signLaw d.m) dir)⟫ = ⟪C X,C 1⟫ := by
    rw [avg_dir, map_smul, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr d.mp.ne'), one_mul]
  unfold H
  simp_rw [Room.symm (d.Y p C X)]
  rw [avg_sub, avg_const_inner, avg_linear, mul_sub, lin]
  have h : ⟪C X, C (B+1)⟫ = ⟪C X,C B⟫ + ⟪C X,C 1⟫ := by rw [map_add, inner_add_right]
  rw [h]
  unfold f
  linarith only [A.add_dirs p.h C B d.mp (d.Y p C X)]

theorem budget_point (X) :
    d.m * avg (signLaw d.m) (fun q => d.H p C X (dir q)) + d.drift p C X ^ 2 ≤
      d.budget (p.slope^2) (A.loss p.h C (X-1)) (‖C X‖ ^ 2) := by
  calc
    _ ≤ (d.n * p.slope + Real.sqrt (A.loss p.h C (X-1))) * ‖d.Y p C X‖ := by
      have h := d.directions p C X (X-1)
      rw [sub_add_cancel] at h
      linarith only [h, d.diag_le p C X]
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.norm_Y p C X)
        (add_nonneg (mul_nonneg d.np.le p.slope_nn) (Real.sqrt_nonneg _))
    _ ≤ _ := d.budget_le _ _ _ (A.loss_nn ..)

theorem budget_avg :
    d.m * avg (signLaw d.m) (fun q => avg d.μ (fun X => d.H p C X (dir q))) +
        avg d.μ (fun X => d.drift p C X ^ 2) ≤
      d.budget (p.slope^2) (d.lossAvg p.h C) (d.mass C) := by
  rw [avg_comm (by fun_prop), ← avg_const_mul, ← avg_add]
  refine (amono d.μ (d.budget_point p C)
    (by fun_prop) (by unfold budget; fun_prop)).trans_eq ?_
  simp only [budget, lossAvg, mass, avg_pull]

/-! ## Perturb in a sign direction -/

/-- Lost response for step t. -/
def drop (t : ℝ) (q : Sign d.m) (X : Mat d.m) :=
  A.drop p.h (d.base p) (d.f p C X) (d.f p C (X + t • dir q))
    (d.f p C (dir q)) t

omit [A.Valid] in
theorem drop_formula (t q X) :
    d.drop p C t q X =
      ‖d.f p C (dir q)‖ ^ 2 -
        (d.Y p C (X + t • dir q) ⬝ d.f p C (dir q) -
         d.Y p C X ⬝ d.f p C (dir q)) / t := rfl

theorem cont_drop (t q) : Continuous (d.drop p C t q) := by
  show Continuous (fun X => d.drop p C t q X)
  simp only [drop_formula]
  fun_prop

@[fun_prop] theorem ple_drop (t) :
    Pleasant (fun z : Sign d.m × Mat d.m => d.drop p C t z.1 z.2) := by
  simp only [drop_formula]; fun_prop

theorem drop_nn {t} (ht : 0 < t) (q X) : 0 ≤ d.drop p C t q X :=
  (A.drop_bounds _ (d.good p) ht _ _ _ (d.dist_f p C ht.le X (dir q))).1

theorem drop_le {k : ℕ} {t} (ht : 0 < t) (hkt : k * t = d.s) (q) :
    avg d.μ (d.drop p C t q) ≤
      d.m * avg d.μ (fun X => d.H p C X (dir q)) / d.n ^ 2 +
        d.δ * (2 * ‖C (dir q)‖ ^ 2) := by
  refine d.drop_avg ht hkt q (d.cont_drop p C t q) ?_ (by fun_prop) (fun X => d.H_nn ..) ?_
  · intro X
    rw [abs_of_nonneg (d.drop_nn p C ht ..), ← d.norm_f p C]
    exact (A.drop_bounds _ (d.good p) ht _ _ _ (d.dist_f p C ht.le X (dir q))).2
  · intro X
    rw [drop_formula, norm_f, mul_sub, mul_div_cancel₀ _ ht.ne']
    rw [H, H]
    have h : ⟪C (X+t • dir q), C (dir q)⟫ =
        ⟪C X,C (dir q)⟫ + t * ‖C (dir q)‖ ^ 2 := by
      rw [map_add, map_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h]; ring

theorem pick (hc : p.Compatible C) {k : ℕ} {t} (ht : 0 < t) (hkt : k * t = d.s) :
    ∃ X, avg (signLaw d.m) (fun q => d.drop p C t q X) + d.drift p C X ^ 2 / d.n ^ 2 ≤
      d.bound p C (p.slope ^ 2) := by
  have h := umono (d.drop_le p C ht hkt)
  simp only [hc _, avg_pull] at h
  rw [← Shape.hatS] at h
  let F X := avg (signLaw d.m) (fun q => d.drop p C t q X) + d.drift p C X ^ 2 / d.n ^ 2
  obtain ⟨X,hX⟩ := exists_le_avg (μ := d.μ) (f := F) (by unfold F; fun_prop)
  refine ⟨X,hX.trans ?_⟩
  unfold F
  rw [avg_add, avg_div, avg_comm (by fun_prop)]
  apply (add_le_add h le_rfl).trans
  rw [add_right_comm, ← add_div, bound]
  exact add_le_add (div_le_div_of_nonneg_right (d.budget_avg p C) (sq_nonneg _)) le_rfl

/-! ## Refining derivatives -/

theorem sign_avg_ale (u : Line) {f g : ℕ → Sign d.m → ℝ}
    (h : ∀ q, u.g (fun n => f n q) ≤ᵢ u.g (fun n => g n q)) :
    u.g (fun n => avg (signLaw d.m) (f n)) ≤ᵢ u.g (fun n => avg (signLaw d.m) (g n)) := by
  have hs : (∑ q, u.g (fun n => f n q)) ≤ᵢ (∑ q, u.g (fun n => g n q)) :=
    Line.sum_ale fun _ _ => h _
  simp only [signLaw, uniform_avg_eq, smul_eq_mul]
  gtrop +ring u [hs, (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := Sign d.m)),
    (u.c (Fintype.card (Sign d.m)))⁻¹ *
      ((∑ q, u.g (fun n => f n q)) - (∑ q, u.g (fun n => g n q)))]

/-- Finite-stage refinement bound. Here u can be any free line;
we repeat this arena as a constant sequence to invoke simultaneous
refinement, with the step t tending to zero. -/
theorem perturb (u : Line) (hc : p.Compatible C) {ε : ℝ} (he : 0 < ε) :
    ∃ h' : A.Grade, Nonempty (A.Move p.h h') ∧
      (p.grade h').hatOff / 2 + (p.grade h').slope ^ 2 ≤
        d.bound p C (p.slope ^ 2) + ε := by
  let t (n : ℕ) := Line.tiny n * d.s
  have ht n : 0 < t n := mul_pos (Line.tiny_pos _) d.sp
  have hkt n : (↑(n+1 : ℕ) : ℝ) * t n = d.s := by
    rw [show t n = _ * d.s from rfl, Line.tiny, Nat.cast_add, Nat.cast_one]
    field_simp
  have ht' : u.g t ≺ 1 := by unfold t; gtrop u []
  choose X hpick using fun n => d.pick p C hc (ht n) (hkt n)
  obtain ⟨h',mv,hsl,hoff⟩ := simul_charge u (A := fun _ => A)
    (fun _ => p.h) _ (fun _ => d.good p)
    (fun n => d.f p C (X n))
    (fun q n => d.f p C (X n + t n • dir q))
    (fun q _ => d.f p C (dir q)) t ht ht'
    (fun q => u.c_bound _) (fun q n => d.dist_f p C (ht n).le ..)

  let distX n := d.drift p C (X n)
  let drops (n : ℕ) q := d.drop p C (t n) q (X n)
  let bar n := avg (signLaw d.m) (drops n)
  let σ n := (p.grade (h' n)).slope
  let offSq n q := (p.grade (h' n)).R.off ((p.grade (h' n)).pc (signDiag q)) ^ 2
  have hb n : 0 ≤ bar n := unn fun _ => d.drop_nn p C (ht n) ..
  change ∀ n, bar n + distX n ^ 2 / _ ≤ _ at hpick

  have ho q : u.g (fun n => offSq n q) ≤ᵢ u.g (fun n => 2 * drops n q) := by
    have tr n : (mv n).tr (d.f p C (dir q)) = (p.grade (h' n)).pc (signDiag q) := by
      rw [f, (mv n).tr_p, hc q]; rfl
    simp only [g_pull]
    have hq := hoff q
    simp only [tr] at hq
    exact hq
  have ho' := d.sign_avg_ale u ho
  simp only [avg_const_mul] at ho'
  change u.g (fun n => (p.grade (h' n)).hatOff) ≤ᵢ u.g (fun n => 2 * bar n) at ho'

  have hs n : ‖A.G (h' n) (d.base p)‖ = d.n * σ n :=
    A.norm_G_smul _ p.good_K d.np.le
  simp only [hs] at hsl
  change u.g (fun n => d.n * σ n) ≤ᵢ u.g distX at hsl
  have hs' n : 0 ≤ σ n := (p.grade _).slope_nn

  have fin :
      u.g (fun n => (p.grade (h' n)).hatOff / 2 + σ n ^ 2) ≤ᵢ
        u.g (fun _ => d.bound p C (p.slope ^ 2)) := by
    have hsq : (u.c d.n * u.g σ)^2 ≤ᵢ (u.g distX)^2 := by
      gtrop +ring u [hpick,hb,d.np,hsl,hs',
        fun n => (d.n * σ n - distX n) * (d.n * σ n + distX n)]
    have inv : (u.c d.n ^ 2)⁻¹ ≼ 1 := by gtrop u [d.np]
    have hle := hsq.mul_left_nonneg (inv_nonneg_of_nonneg (sq_nonneg _)) inv
    have nz : u.c d.n ≠ 0 := (u.c_pos.mpr d.np).ne'
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ nz), one_mul, mul_comm,
      ← div_eq_mul_inv] at hle
    gtrop u [hpick,ho',hle]
  obtain ⟨n,hn⟩ := (u.ale_iff.mp fin ε he).exists
  exact ⟨_,⟨mv n⟩,hn.le⟩

end Dial
end OAI.NumberTheory.BSD.RADCOM.Frames
