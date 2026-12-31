module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP.Laurent
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP
open Real Filter Topology

/-! ## Closed form for work derivatives -/

def W : Test → ℝ → ℝ
  | .θθ => fun x => -12 * k x * sin x / s x ^ 3
  | .θl => fun x => (18 * k x - 12 * k x ^ 2) / s x ^ 3
  | .ll => fun x => (-8 + 4 * k x) * sin x / s x ^ 3 - 12 * k x * sin x ^ 2 / s x ^ 4
  | .θj => fun x => -12 * k x * sin x / s x ^ 4
  | .τ => fun x => 12 * k x * sin x / s x ^ 4
  | .lj => fun x => (18 * k x - 12 * k x ^ 2) / s x ^ 4

namespace Reflection

open scoped FastNormed FastBox

/-! ## Reflection invariants -/

/-!
To calculate Hessians, factor the work through seven invariants of reflection.
Second derivatives along odd directions reduce to first derivatives on invariant
space.
-/

abbrev Features := (ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))

/-- Even quantities (including all products of pairs of odd variables up to
order two). -/
def invariants (p : Param) : Features :=
  let θ := p.1.1
  let l := p.1.2
  let j := p.2.2
  ((1 - cos θ, sin θ * l, l * l), (sin θ * j, l * j), p.2.1, j * j)

lemma base : invariants 0 = 0 := by
  dsimp [invariants]
  vector [cos_zero]

lemma smooth (p) : ContDiffAt ℝ 2 invariants p := by unfold invariants; cd

lemma delay : fderiv ℝ invariants 0 eτ = (0, 0, 1, 0) := by
  unfold invariants eτ
  fd
  vector

/-- Derivative of `invariants` in θ and l. -/
def de (b d : ℝ) (p : Param) : Features :=
  ((sin p.1.1 * b, cos p.1.1 * b * p.1.2 + sin p.1.1 * d, 2 * p.1.2 * d),
    (cos p.1.1 * b * p.2.2, d * p.2.2), 0, 0)

lemma hessian {G : Features → ℝ} (hG : ContDiffAt ℝ 2 G (invariants 0))
    (a b c d j : ℝ) :
    fderiv ℝ (fderiv ℝ (G ∘ invariants)) 0 ((a, c), (0, j)) ((b, d), 0) =
      fderiv ℝ G (invariants 0) ((a * b, a * d + b * c, 2 * c * d), (b * j, d * j), 0, 0) := by
  let u : Param := ((a, c), (0, j))
  let v : Param := ((b, d), 0)
  -- First derivative, holding on a neighborhood of zero.
  have he : (fun p => fderiv ℝ (G ∘ invariants) p v) =ᶠ[𝓝 0]
      (fun p => fderiv ℝ G (invariants p) (de b d p)) := by
    filter_upwards [(smooth _).continuousAt.eventually (hG.eventually (by decide))]
      with p hp
    fd lhs [hp, smooth]
    refine congrArg _ ?_
    unfold v invariants de
    fd
    vector
  have hl := AutoDiff.diffEq ℝ he u
  have hc : DifferentiableAt ℝ (de b d) 0 := by unfold de; cd
  fd [hG, hc, smooth] at hl
  -- Terms involving second derivatives of G drop out.
  have hz : de b d 0 = 0 := by dsimp [de]; vector [sin_zero]
  rw [hz, ContinuousLinearMap.map_zero, zero_add] at hl
  refine hl.trans (congrArg _ ?_)
  unfold de u
  fd
  vector! [cos_zero]

/-! ## Quadrupole as a function on invariant space -/

/-- Formula for the work in terms of invariants. For `X=(x,-j)`, rotating
back into the moving frame gives scaled coordinates `u=X'_1` and `w=-l * X'_2`. -/
def G (v : ℝ) (p : Features) : ℝ :=
  let e := √(1 - p.1.2.2)
  let x := v - e * sin v - p.2.2.1
  let r := √(x * x + p.2.2.2)
  let c := 1 - p.1.1
  let u := x * c - p.2.1.1
  let w := x * p.1.2.1 + p.2.1.2 * c
  let y := e - cos v
  6 * (u * y + w * sin v) * (u * sin v + w * cos v) / r ^ 5
    - 2 * (y + p.1.2.2 * cos v) * sin v / r ^ 3

lemma work_factor (v) : work v = G v ∘ invariants := by
  funext p
  dsimp [work, G, invariants, dot, rot]
  rw [sq, neg_mul_neg]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg (· / _) (congrArg₂ (· * ·) (congrArg (6 * ·) ?_) ?_) <;> vector
  · refine congrArg (· / _) ?_
    vector [sin_sq_add_cos_sq p.1.1]

lemma G_first {v} (hv : 0 < v) :
    ContDiffAt ℝ 2 (G v) (invariants 0) ∧ ∀ a b c d e f,
    fderiv ℝ (G v) (invariants 0) ((a, b, c), (d, e), f, 0) =
      a * W .θθ v + b * W .θl v + c / 2 * W .ll v +
      d * W .θj v + e * W .lj v + f * W .τ v := by
  have x : v - √(1 - 0) * sin v - 0 = s v := by rw [sub_zero, sub_zero, sqrt_one, one_mul]; rfl
  have h := s_pos hv
  rw [base]
  unfold G
  constructor
  case' left => cd
  case' right =>
    intro a b c d e f
    fd
    · simp only [Prod.fst_zero, Prod.snd_zero]
      rw [x, add_zero, sqrt_mul_self h.le, sub_zero, sqrt_one]
      simp only [W, k]
      vector [sin_sq_add_cos_sq v, h]
  all_goals simp only [Prod.fst_zero, Prod.snd_zero, x, add_zero, sqrt_mul_self h.le]
  -- Nonzero denominators at the base state.
  all_goals
    first
    | rw [sub_zero]; exact one_ne_zero
    | exact (mul_pos h h).ne'
    | exact pow_ne_zero _ h.ne'

end Reflection

open Reflection in
open scoped FastNormed FastBox in
/-- Work derivatives in closed form. -/
lemma diff_work (t : Test) {x : ℝ} (hx : 0 < x) : t.diff (work x) = W t x := by
  obtain ⟨hg, hg'⟩ := G_first hx
  rw [work_factor]
  cases t
  case' τ =>
    change fderiv ℝ (G x ∘ invariants) 0 eτ = W .τ x
    fd [hg, smooth]
    rw [delay]
  case' θθ => refine (hessian hg 1 1 0 0 0).trans ?_
  case' θl => refine (hessian hg 1 0 0 1 0).trans ?_
  case' ll => refine (hessian hg 0 0 1 1 0).trans ?_
  case' θj => refine (hessian hg 0 1 0 0 1).trans ?_
  case' lj => refine (hessian hg 0 0 0 1 1).trans ?_
  all_goals refine (hg' ..).trans ?_
  all_goals vector

/-! ## Applying the Laurent tools -/

open Set Poly

open MeasureTheory in
/-- To reach the critical term, absorb smooth powers of x². -/
lemma Part.singular {c} {t : Test} (h : Part t.deg (cut (W t)) c) :
    Singular t.deg (Mel.leading t) c := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, Lead.iff.mpr (h.congr' ?_)⟩
  filter_upwards [near_pos] with x hx
  have he : t.cutoff x = cut (W t) x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hy => diff_work _ (hx.trans hy)
  rw [Pi.sub_apply, Mel.leading, sqrt_sq hx.le, he, critScale, div_mul_eq_div_div]
  rw [sub_div (_ * _), mul_div_cancel_left₀ _ (pow_ne_zero _ hx.ne')]
  rfl

lemma W_decay (t) : Decays (W t) := by
  have h := ((bdd_const 18).mul bdd_k).sub ((bdd_const 12).mul (bdd_k.pow 2))
  have h' := ((bdd_const (-12)).mul bdd_k).mul bdd_sin
  cases t with
  | θθ => exact h'.decay (by decide)
  | θl => exact h.decay (by decide)
  | ll =>
    exact ((((bdd_const _).add ((bdd_const _).mul bdd_k)).mul bdd_sin).decay (by decide)).sub
      ((((bdd_const _).mul bdd_k).mul (bdd_sin.pow 2)).decay (by decide))
  | τ => exact (((bdd_const _).mul bdd_k).mul bdd_sin).decay (by decide)
  | θj => exact h'.decay (by decide)
  | lj => exact h.decay (by decide)

/-! ## Log coefficients -/

/-- Read residue by clearing S (power n) out of the denominator:
N is the numerator (after also clearing negative powers),
P its approximation polynomial at zero, q the proposed primitive,
-c the log coefficient in the primitive. `flat` tests that differentiating
that primitive gives the integrand through its simple-pole term. -/
lemma log_check (t) (d n : ℕ) (hd : 2 * d + 1 < 10)
    {N p : ℝ → ℝ} (hN : Approx (2 * d + 1) N p)
    (hW : ∀ x > 0, S x ^ n * (x ^ (2 * d + 1) * W t x) = N x)
    (P : Poly) (hp : ∀ y, p y = P.eval y)
    (q : Poly) (c : ℚ)
    (h : flat (d + 1) (P - st 8 ^ n * (tilt (-↑(2 * d : ℕ)) q - C c * X ^ d))) :
    Part (2 * d) (cut (W t)) (c : ℝ) := by
  let R := tilt (-↑(2 * d : ℕ)) q - C c * X ^ d
  have hR : Approx (2 * d + 1) (fun x => R.eval (x ^ 2)) R.eval :=
    Approx.of_eq R.smooth.contDiffAt (fun _ => rfl)
  have hS := (approx_S hd).pow n
  have hnum := (hN.sub (hS.mul hR)).flat_tendsto (P - st 8 ^ n * R)
    (fun y => by simp only [hp, eval_sub, eval_mul, eval_pow]) (d + 1) h (by omega)
  apply Part.residue (Nat.not_odd_iff_even.mpr (even_two_mul _)) (W_decay t) q
  refine (tendstoEnd (hnum.div hS.tends (pow_ne_zero n st_ne)) (zero_div _)).congr' ?_
  filter_upwards [near_pos] with x hx
  dsimp only [Pi.div_apply]
  rw [← hW x hx, ← mul_sub, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero n (S_pos hx).ne')]
  dsimp only [R]
  rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, sub_sub_eq_add_sub,
    add_sub_right_comm]

lemma θl_log : Part 6 (cut (W .θl)) (-243 / 350) := by
  have hK := approx_K (d := 7) (by decide)
  refine (log_check .θl 3 3 (by decide)
    (((Approx.const _ 18).mul hK).sub (((Approx.const _ 12).mul (Approx.sq _)).mul (hK.pow 2)))
    ?_ (C 18 * kt 8 - C 12 * X * kt 8 ^ 2) ?_
    (cons (-324) (cons (648 / 5) (C (-4941 / 700)))) (-243 / 350) (by decide +kernel)).cast
    (by push_cast; rfl)
  · intro x hx
    simp only [W, K, S, show 2 * 3 + 1 = 7 by rfl]
    vector [hx, s_pos hx]
  · intro y
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, Rat.cast_ofNat]

lemma τ_log : Part 8 (cut (W .τ)) (-10449 / 539000) := by
  have hK := approx_K (d := 9) (by decide)
  have hS := approx_S (d := 9) (by decide)
  refine (log_check .τ 4 4 (by decide)
    (((Approx.const _ 12).mul hK).mul ((Approx.const _ 1).sub ((Approx.sq _).mul hS)))
    ?_ (C 12 * kt 8 * (C 1 - X * st 8)) ?_
    (cons (-972) (cons (324 / 5) (cons (324 / 35) (C (243 / 700))))) (-10449 / 539000)
    (by decide +kernel)).cast (by push_cast; rfl)
  · intro x hx
    simp only [W, K, S, show 2 * 4 + 1 = 9 by rfl]
    vector [hx, s_pos hx, show sin x = x - s x from (sub_sub_cancel ..).symm]
  · intro y
    simp only [eval_sub, eval_mul, eval_C, eval_X, Rat.cast_ofNat, Rat.cast_one]

lemma θj_log : Part 8 (cut (W .θj)) (10449 / 539000) := by
  refine ((τ_log.mul (-1)).congr ?_).cast (by vector)
  have he : W .θj = fun x => -(W .τ x) := by funext x; simp [W, neg_div]
  rw [he]
  intro x _
  unfold cut
  rw [MeasureTheory.integral_neg, neg_one_mul]

/-! ## Reduction of the non-log parts

Use the basis k²/s⁴ and k³/s⁴ modulo derivatives. Boundary terms
don't affect the finite parts.
-/

def U (x : ℝ) := k x ^ 2 / s x ^ 4
def V (x : ℝ) := k x ^ 3 / s x ^ 4

lemma U_decay : Decays U := (bdd_k.pow _).decay (by decide)
lemma V_decay : Decays V := (bdd_k.pow _).decay (by decide)

variable {u v : ℝ} {x : ℝ}

lemma bd_deriv {f : ℝ → ℝ} {f'} (hf : HasDerivAt f f' x) (hx : 0 < x) :
    HasDerivAt (fun x => f x / s x ^ 3)
      (f' / s x ^ 3 - 3 * f x * k x / s x ^ 4) x := by
  refine (hf.div ((hasDeriv_s x).pow 3) (pow_ne_zero _ (s_pos hx).ne')).congr_deriv ?_
  rw [Pi.pow_apply]
  vector [s_pos hx]

lemma bd_top {f} (hf : Bdd f) : Tendsto (fun x => f x / s x ^ 3) atTop (𝓝 0) :=
  (hf.decay (by decide)).tendsto

lemma bd_part {d : ℕ} {N p} (hd : Odd d) (hd' : d < 10) (h : Approx d N p) {f : ℝ → ℝ}
    (he : ∀ x > 0, N x / S x ^ 3 / x ^ d = f x / s x ^ 3) :
    Part d (fun x => f x / s x ^ 3) 0 :=
  (Part.boundary hd (h.div ((approx_S hd').pow 3) (pow_ne_zero _ st_ne))).congr he

lemma reduce {d c g} (hp : Part d g c) {t}
    (ht : Tendsto g atTop (𝓝 0))
    (hd : ∀ x > 0, HasDerivAt g (-(W t x)) x) :
    Part d (cut (W t)) c :=
  hp.congr fun _ hx => ((W_decay t).cut_eq ht hd hx).symm

lemma reduce_θθ (hv : Part 5 (cut V) v) : Part 5 (cut (W .θθ)) (-18 * v) := by
  have hp : Part 5 (fun x => 6 * k x ^ 2 / s x ^ 3) 0 :=
    bd_part (by decide) (by decide)
      ((Approx.const _ 6).mul ((approx_K (by decide)).pow 2)) (by
        intro x hx
        unfold K S
        vector [hx, s_pos hx])
  apply reduce (((hv.mul (-18)).add hp).cast (add_zero _))
  · exact tendstoEnd (((cut_tendsto V).const_mul _).add (bd_top ((bdd_const _).mul (bdd_k.pow 2))))
      (by vector)
  · intro y hy
    refine (((V_decay.hasDeriv hy).const_mul (-18)).add
      (bd_deriv (((hasDeriv_k y).pow 2).const_mul 6) hy)).congr_deriv ?_
    simp only [W, V, Pi.pow_apply]
    vector

lemma trig (x : ℝ) : sin x ^ 2 = 2 * k x - k x ^ 2 := by
  unfold k
  vector [sin_sq_add_cos_sq x]

lemma reduce_ll (hu : Part 7 (cut U) u) (hv : Part 5 (cut V) v) :
    Part 7 (cut (W .ll)) (-48 * u + 18 * v) := by
  have hK := approx_K (d := 7) (by decide)
  have hp : Part 7 (fun x => (8 * k x - 2 * k x ^ 2) / s x ^ 3) 0 :=
    bd_part (by decide) (by decide)
      (((Approx.const _ 8).mul hK).sub (((Approx.const _ 2).mul (Approx.sq _)).mul (hK.pow 2))) (by
        intro x hx
        unfold K S
        vector [hx, s_pos hx])
  apply reduce ((((hu.mul (-48)).add (hv.raise.mul 18)).add hp).cast (add_zero _))
  · exact tendstoEnd ((((cut_tendsto U).const_mul _).add ((cut_tendsto V).const_mul _)).add
      (bd_top (((bdd_const _).mul bdd_k).sub ((bdd_const _).mul (bdd_k.pow 2))))) (by vector)
  · intro x hx
    have hk := hasDeriv_k x
    refine ((((U_decay.hasDeriv hx).const_mul (-48)).add
      ((V_decay.hasDeriv hx).const_mul 18)).add
      (bd_deriv ((hk.const_mul 8).sub ((hk.pow 2).const_mul 2)) hx)).congr_deriv ?_
    simp only [U, V, W, Pi.sub_apply, Pi.pow_apply]
    vector [trig x]

lemma reduce_lj (hu : Part 7 (cut U) u) : Part 9 (cut (W .lj)) (-12 * u) := by
  have hp : Part 9 (fun x => 6 / s x ^ 3) 0 :=
    bd_part (by decide) (by decide) (Approx.const _ 6) (by
      intro x hx
      unfold S
      vector [hx, s_pos hx])
  apply reduce (((hu.raise.mul (-12)).add hp).cast (add_zero _))
  · exact tendstoEnd (((cut_tendsto U).const_mul _).add (bd_top (bdd_const _))) (by vector)
  · intro x hx
    refine (((U_decay.hasDeriv hx).const_mul (-12)).add
      (bd_deriv (hasDerivAt_const x 6) hx)).congr_deriv ?_
    simp only [U, W]
    vector

/-! ## Enclosures up to x=5

For x∈(0,5], we bound K/S² = x⁴ k/s² directly between two polynomials in x².
For the upper take the Taylor polynomial through x⁶; for the lower
add an x⁸ correction (coefficient chosen empirically). Use
Bernstein positivity (`bern`) to prove the bounds, then square.
-/

def polyKS (p : Poly) :=
  cons 18 <| cons (3 / 10) <| cons (-11 / 1400) <| cons (-17 / 42000) p

def lo := polyKS (C (-1 / 136000))
def hi := polyKS Poly.nil

lemma cert : bern 25 lo ∧ bern 25 hi ∧ bern 25 (st 8) ∧
    bern 25 (kt 8 - lo * st 7 ^ 2) ∧ bern 25 (hi * st 8 ^ 2 - kt 7) := by decide +kernel

lemma ks_bounds (hx : x ∈ Ioc 0 5) :
    lo.eval (x ^ 2) ^ 2 ≤ (K x / S x ^ 2) ^ 2 ∧ (K x / S x ^ 2) ^ 2 ≤ hi.eval (x ^ 2) ^ 2 := by
  have nn {p : Poly} (hp : bern 25 p) : 0 ≤ p.eval (x ^ 2) :=
    Poly.nonneg hp (pow_pos hx.1 _) (by rw [Rat.cast_ofNat]; est [hx.1, hx.2])
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cert
  have hs := S_pos hx.1
  constructor
  · have h := nn h₄
    rw [eval_sub, eval_mul, eval_pow, sub_nonneg] at h
    apply pow_le_pow_left₀ (nn h₁)
    rw [le_div_iff₀ (pow_pos hs _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (S_hi hx.1) _) (nn h₁)).trans
      (h.trans (K_lo hx.1))
  · have h := nn h₅
    rw [eval_sub, eval_mul, eval_pow, sub_nonneg] at h
    apply pow_le_pow_left₀ (div_nonneg (K_nonneg _) (pow_nonneg hs.le _))
    rw [div_le_iff₀ (pow_pos hs _)]
    exact ((K_hi hx.1).trans h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nn h₃) (S_lo hx.1) _) (nn h₂))

def endpoint (d : ℕ) (p : Poly) : ℚ :=
  (untilt (-d) p).check (5 ^ 2) / 5 ^ d

lemma cast_endpoint (d p) : (endpoint d p : ℝ) = primitive d p 5 := by
  unfold endpoint primitive
  rw [Rat.cast_div, check_eq, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat]

lemma five_pos : (0 : ℝ) < 5 := by est

lemma enclosure {f} {d : ℕ} (hf : Decays f) (hd : Odd d) (hd' : d < 8)
    (p q : Poly)
    (hb : ∀ x ∈ Ioc 0 5, p.eval (x ^ 2) ≤ x ^ (d + 1) * f x ∧ x ^ (d + 1) * f x ≤ q.eval (x ^ 2))
    (a b : ℚ)
    (h : flat 4 (untilt (-d) q - untilt (-d) p) ∧ a ≤ endpoint d p ∧ endpoint d q ≤ b) :
    ∃ c, Part d (cut f) c ∧ (a : ℝ) ≤ c - cut f 5 ∧ c - cut f 5 ≤ (b : ℝ) := by
  obtain ⟨c, hc, hp, hq⟩ := enclose hf hd five_pos p q hb 4 hd' h.1
  rw [← cast_endpoint] at hp hq
  exact ⟨c, hc, (Rat.cast_le.mpr h.2.1).trans hp, hq.trans (Rat.cast_le.mpr h.2.2)⟩

lemma U_enc :
    ∃ u, Part 7 (cut U) u ∧ 119 / 100000 ≤ u - cut U 5 ∧ u - cut U 5 ≤ 26 / 10000 := by
  have h := enclosure (d := 7) U_decay (by decide) (by decide) (lo ^ 2) (hi ^ 2) (by
    intro x hx
    have he : x ^ 8 * U x = (K x / S x ^ 2) ^ 2 := by
      unfold U K S
      vector [hx.1]
    rw [show 7 + 1 = 8 by rfl, he, eval_pow, eval_pow]
    exact ks_bounds hx)
    (119 / 100000) (26 / 10000) (by decide +kernel)
  push_cast at h
  exact h

lemma V_enc :
    ∃ v, Part 5 (cut V) v ∧ 613 / 10000 ≤ v - cut V 5 ∧ v - cut V 5 ≤ 63 / 1000 := by
  have h := enclosure (d := 5) V_decay (by decide) (by decide)
    (kt 8 * lo ^ 2) (kt 7 * hi ^ 2) (by
      intro x hx
      have he : x ^ 6 * V x = K x * (K x / S x ^ 2) ^ 2 := by
        unfold V K S
        vector [hx.1]
      rw [show 5 + 1 = 6 by rfl, he, eval_mul, eval_pow, eval_mul, eval_pow]
      obtain ⟨h₁, h₂⟩ := ks_bounds hx
      exact ⟨mul_le_mul (K_lo hx.1) h₁ (sq_nonneg _) (K_nonneg _),
        mul_le_mul (K_hi hx.1) h₂ (sq_nonneg _) ((K_nonneg _).trans (K_hi hx.1))⟩)
    (613 / 10000) (63 / 1000) (by decide +kernel)
  push_cast at h
  exact h

/-! ## Tails -/

lemma u_nn (hx : 0 < x) : 0 ≤ U x :=
  div_nonneg (sq_nonneg _) (pow_nonneg (s_pos hx).le _)

lemma u_nonneg (hx : 0 < x) : 0 ≤ cut U x :=
  compare_from_top (cut_tendsto U)
    (fun _ hy => ⟨_, U_decay.hasDeriv hy, neg_nonpos.mpr (u_nn hy)⟩) hx

lemma u_anti : AntitoneOn (cut U) (Ioi 0) :=
  anti_of_deriv (convex_Ioi _) fun _ hx => ⟨_, U_decay.hasDeriv hx, neg_nonpos.mpr (u_nn hx)⟩

lemma tail_v : 0 ≤ cut V 5 ∧ cut V 5 ≤ 2 * cut U 5 := by
  constructor
  · exact compare_from_top (cut_tendsto V) (fun x hx => ⟨_, V_decay.hasDeriv hx,
      neg_nonpos.mpr (div_nonneg (pow_nonneg (k_nonneg x) _) (pow_nonneg (s_pos hx).le _))⟩)
      five_pos
  · apply sub_nonneg.mp
    refine compare_from_top (f := fun x => 2 * cut U x - cut V x)
      (tendstoEnd (((cut_tendsto U).const_mul 2).sub (cut_tendsto V)) (by vector))
      (fun x hx => ⟨_, ((U_decay.hasDeriv hx).const_mul 2).sub (V_decay.hasDeriv hx), ?_⟩)
      five_pos
    have he : V x = k x * U x := by unfold V U; vector
    est [he, u_nn hx, k_le x]

lemma tail_u_upper : cut U 5 ≤ 11 / 1000 := by
  have h : 0 ≤ (2 / 3) / s 5 ^ 3 - cut U 5 := by
    refine compare_from_top (f := fun x => (2 / 3) / s x ^ 3 - cut U x)
      (tendstoEnd ((bd_top (bdd_const _)).sub (cut_tendsto U)) (sub_self _))
      (fun x hx => ⟨_, (bd_deriv (hasDerivAt_const x _) hx).sub (U_decay.hasDeriv hx), ?_⟩)
      five_pos
    unfold U
    est [k_le x, k_nonneg x, s_pos hx]
  have hs : 4 ≤ s 5 := by unfold s; est [sin_le_one 5]
  est [hs, h]

/-! For a lower bound use the second period and pair at its midpoint,
as in the manuscript. -/

lemma am {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x + y = 2 * z) :
    2 / z ^ 4 ≤ 1 / x ^ 4 + 1 / y ^ 4 := by
  have h : 2 / z ≤ 1 / x + 1 / y := by est [hx, hy, he, sq_nonneg (x - y)]
  have lift {a b c : ℝ} (hc : 0 ≤ c) (h : 2 * c ≤ a + b) : 2 * c ^ 2 ≤ a ^ 2 + b ^ 2 := by
    est [hc, h, sq_nonneg (a - b)]
  rw [← mul_one (2 : ℝ), mul_div_assoc] at h
  have h' := lift (sq_nonneg _) (lift (by est [hx, hy, he]) h)
  simpa only [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one] using h'

-- Pair at 3π: numerators equal, denominator uses convexity.
lemma pair_u (hx : 0 < x) (hy : 0 < 6 * π - x) :
    2 / (3 * π) ^ 4 * k x ^ 2 ≤ U x + U (6 * π - x) := by
  have hs : sin (6 * π) = 0 := by simpa using sin_nat_mul_pi 6
  have hc : cos (6 * π) = 1 := by
    rw [show 6 * π = 3 * (2 * π) by vector]
    simpa using cos_nat_mul_two_pi 3
  have he : s x + s (6 * π - x) = 2 * (3 * π) := by
    rw [s, s, sin_sub, hs, hc]
    vector
  have hk : k (6 * π - x) = k x := by simp [k, cos_sub, hs, hc]
  unfold U
  rw [hk]
  est [am (s_pos hx) (s_pos hy) he]

def T (x : ℝ) := 3 / 2 * x - 2 * sin x + (1 / 2) * (sin x * cos x)

lemma T_deriv (x : ℝ) : HasDerivAt T (k x ^ 2) x := by
  refine ((((hasDerivAt_id x).const_mul _).sub ((hasDerivAt_sin x).const_mul _)).add
    (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).const_mul _)).congr_deriv ?_
  unfold k
  vector [sin_sq_add_cos_sq x]

lemma tail_u_lower : 118 / 100000 ≤ cut U 5 := by
  -- Compare U + reflected U to a multiple of k² with primitive T.
  let G x := cut U x - cut U (6 * π - x) + 2 / (3 * π) ^ 4 * T x
  have hm : AntitoneOn G (Ioo 0 (6 * π)) := by
    refine anti_of_deriv (convex_Ioo ..) fun x hx => ?_
    have hy := sub_pos.mpr hx.2
    have hd := (hasDerivAt_id x).const_sub (6 * π)
    refine ⟨_, ((U_decay.hasDeriv hx.1).sub ((U_decay.hasDeriv hy).comp x hd)).add
      ((T_deriv x).const_mul _), ?_⟩
    est [pair_u hx.1 hy]
  have hs : G (3 * π) ≤ G (2 * π) := by
    apply hm
    all_goals try constructor
    all_goals est [pi_pos]
  have hd : 2 / (3 * π) ^ 4 * (T (3 * π) - T (2 * π)) = 1 / (3 * π) ^ 3 := by
    have h : sin (3 * π) = 0 := by simpa using sin_nat_mul_pi 3
    rw [T, T, h, sin_two_pi]
    vector
  dsimp only [G] at hs
  rw [show 6 * π - 3 * π = 3 * π by vector] at hs
  calc
    _ ≤ 1 / (3 * π) ^ 3 := by est [pi_pos, pi_lt_d2]
    _ ≤ cut U (2 * π) := by
      est [hs, hd, u_nonneg (x := 6 * π - 2 * π) (by est [pi_pos])]
    _ ≤ _ := u_anti five_pos (show 0 < 2 * π by est [pi_pos]) (by est [pi_gt_three])

/-! ## Conclusion -/

def coeff (u v : ℝ) : Test → ℝ
  | .θθ => -18 * v
  | .θl => -243 / 350
  | .ll => -48 * u + 18 * v
  | .τ => -10449 / 539000
  | .θj => 10449 / 539000
  | .lj => -12 * u

lemma parts (hu : Part 7 (cut U) u) (hv : Part 5 (cut V) v) (t : Test) :
    Part t.deg (cut (W t)) (coeff u v t) := by
  cases t with
  | θθ => exact reduce_θθ hv
  | θl => exact θl_log
  | ll => exact reduce_ll hu hv
  | τ => exact τ_log
  | θj => exact θj_log
  | lj => exact reduce_lj hu

/-- The critical constants exist and satisfy the obstructions. -/
public theorem spec : Spec := by
  obtain ⟨u, hu, u₁, u₂⟩ := U_enc
  obtain ⟨v, hv, v₁, v₂⟩ := V_enc
  refine ⟨coeff u v, ?_, fun t => (parts hu hv t).singular⟩
  constructor <;> simp only [coeff]
  · est [v₁, tail_v.1]
  · est
  · est [u₂, v₁, tail_u_upper, tail_v.1]
  · intro x hx
    have he : x = 43 / 1626 := by est [hx]
    rw [he]
    est [u₁, v₂, tail_u_lower, tail_v.2]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP
