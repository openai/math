module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec

import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
namespace Verification

open Filter Set U Soft
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable (m b : ℝ)

def fromSoft (z : PC 2) : State :=
  let x := z.1 0
  let s := z.1 1 + z.2 1
  ((x / 2, (z.2 0 + s) / 4 - m * x / 8 + x * x), (-s / 8, -z.2 1 - x))

def toSoft (z : State) : PC 2 :=
  let x := 2 * z.1.1
  let q := -z.2.2 - x
  let s := -8 * z.2.1
  (pair x (s - q), pair (4 * (z.1.2 + m * x / 8 - x * x) - s) q)

lemma smooth : ContDiff ℝ ω (fromSoft m) := by
  unfold fromSoft
  cd

lemma smooth_to : ContDiff ℝ ω (toSoft m) := by
  unfold toSoft
  dsimp only
  refine (contDiff_pair ?_ ?_).prodMk (contDiff_pair ?_ ?_) <;> cd

private lemma pc_ext {x y : PC 2} (h : x.1 0 = y.1 0) (i : x.1 1 = y.1 1)
    (j : x.2 0 = y.2 0) (k : x.2 1 = y.2 1) : x = y :=
  Prod.ext (funext (Fin.forall_fin_two.mpr ⟨h, i⟩)) (funext (Fin.forall_fin_two.mpr ⟨j, k⟩))

def coords : PC 2 ≃ State where
  toFun := fromSoft m
  invFun := toSoft m
  left_inv z := by
    apply pc_ext <;> simp only [toSoft, fromSoft, pair0, pair1] <;> est
  right_inv z := by
    simp only [toSoft, fromSoft, pair0, pair1]
    ext <;> dsimp only <;> est

lemma shift (z : PC 2) :
    weak m b (strong (fromSoft m z)) = fromSoft m (T m b z) := by
  simp only [fromSoft, weak, strong, T_apply, pair0, pair1, F]
  ext <;> dsimp only <;> est

lemma reversal (z : PC 2) :
    turn (fromSoft m z) = strong (fromSoft m (rev m z)) := by
  simp only [fromSoft, turn, strong, rev_apply, pair0, pair1]
  ext <;> dsimp only <;> est

lemma chart : IsChart (std 2) area (coords m) (1 / 8) where
  ne := by est
  analytic := smooth m
  preserves z v w := by
    change area (fderiv ℝ (fromSoft m) z v) (fderiv ℝ (fromSoft m) z w) =
      1 / 8 * std 2 v w
    unfold fromSoft
    fd
    simp only [area, Symp.prodForm_apply, Symp.canon_apply, Real.inner_apply, std_two]
    est

/-! ## Cone propagation

For observations `(a,u,v,w)`, the new observation and the conjugated
coordinates at site 3 are quadratics. We polarize their quadratic parts
to do the cone calculations for values and velocities simultaneously.
-/

abbrev Row := Fin 4 → ℝ

/-- Value: `k=1, y=x`. Velocity: `k=2`, `y` the variation. -/
def fresh (k : ℝ) (x y : Row) : ℝ :=
  -y 0 - m * b * (y 1 + y 3) - m * y 2 +
    k * ((x 2 + x 3) * (y 2 + y 3) +
      ((x 2 + x 1) * (y 2 + y 1) - 8 * (x 2 * y 2)))

def advance (y : Row) (n : ℝ) : Row :=
  four (y 1) (y 2) (y 3) n

def finish (k : ℝ) (x y : Row) (n : ℝ) : State :=
  let p := (n - (y 1 + y 2 + m * b * y 2) + k * ((x 2 + x 3) * (y 2 + y 3))) / 4 - m * y 3 / 8
  ((y 3 / 2, p), ((y 2 - n) / 8, y 2 - y 3))

lemma fresh_step (x : Row) :
    fresh m b 1 x x = step m b (x 0) (x 1) (x 2) (x 3) := by
  unfold fresh step F
  est

lemma shift_obs (z : PC 2) :
    obs m b (T m b z) =
      advance (obs m b z) (fresh m b 1 (obs m b z) (obs m b z)) := by
  rw [fresh_step]; rfl

private lemma exact_finish (x : Row) (n : ℝ) :
    fromSoft m (pair (x 3) n, pair (-x 1 - F m b (x 3) (x 2)) (-x 2)) =
      finish m b 1 x x n := by
  simp only [fromSoft, pair0, pair1, F, finish]
  ext <;> dsimp only <;> est

lemma finish_obs (z : PC 2) :
    fromSoft m ((T m b)^[3] z) =
      finish m b 1 (obs m b z) (obs m b z) (fresh m b 1 (obs m b z) (obs m b z)) := by
  rw [fresh_step]
  exact exact_finish m b (obs m b z) _

variable {x : ℝ → Row} {n : ℝ → ℝ} {t : ℝ}

lemma deriv_fresh (h : DifferentiableAt ℝ x t) :
    HasDerivAt (fun s => fresh m b 1 (x s) (x s)) (fresh m b 2 (x t) (deriv x t)) t := by
  unfold fresh
  cd [h]
  unfold deriv
  est

lemma deriv_advance {n' : ℝ} (h : DifferentiableAt ℝ x t) (g : HasDerivAt n n' t) :
    HasDerivAt (fun s => advance (x s) (n s)) (advance (deriv x t) n') t := by
  have p := hasDerivAt_pi.mp h.hasDerivAt
  exact hasDerivAt_pi.mpr (all_four (p 1) (p 2) (p 3) g)

lemma deriv_finish (h : DifferentiableAt ℝ x t) (g : DifferentiableAt ℝ n t) :
    HasDerivAt (fun s => finish m b 1 (x s) (x s) (n s))
      (finish m b 2 (x t) (deriv x t) (deriv n t)) t := by
  unfold finish
  cd [h, g]
  ext <;> dsimp only [deriv]
  est

variable {m b}

def Dominant (x : Row) : Prop :=
  ∀ i : Fin 4, i ≠ 3 → 100 * |x i| < x 3

private lemma head {x y : Row} (hx : Dominant x) (hy : Dominant y) :
    |(x 2 + x 3) * (y 2 + y 3) - x 3 * y 3| ≤ 0.03 * (x 3 * y 3) := by
  est [hx 2 (by decide), hy 2 (by decide)]

private lemma tail {x y : Row} (hx : Dominant x) (hy : Dominant y) :
    |(x 2 + x 1) * (y 2 + y 1) - 8 * (x 2 * y 2)| ≤ 0.002 * (x 3 * y 3) := by
  est [hx 2 (by decide), hy 2 (by decide), hx 1 (by decide), hy 1 (by decide)]

private lemma mb (hp : Params m b) : |m * b| < 5 := by est [hp.abs_m, hp.abs_b]

private lemma linear (hp : Params m b) {y : Row} (hy : Dominant y) :
    |-y 0 - m * b * (y 1 + y 3) - m * y 2| ≤ 10 * y 3 := by
  have h := mb hp
  generalize m * b = c at *
  have i : |c * (y 1 + y 3)| ≤ 6 * y 3 := by est [h, hy 1 (by decide)]
  have j : |m * y 2| ≤ y 3 := by est [hp.abs_m, hy 2 (by decide)]
  est [i, j, hy 0 (by decide)]

lemma dominant_pos {y : Row} (hy : Dominant y) : 0 < y 3 := by est [hy 0 (by decide)]

lemma fresh_bound (hp : Params m b) {x y : Row} (hx : Dominant x) (hy : Dominant y)
    (hl : 10 ^ 5 < x 3) {k : ℝ} (hk : 1 ≤ k) (ht : k ≤ 2) :
    |fresh m b k x y - k * (x 3 * y 3)| < 0.1 * (x 3 * y 3) := by
  have core (a r e : ℝ) (ha : |a - x 3 * y 3| ≤ 0.03 * (x 3 * y 3))
      (hr : |r| ≤ 0.002 * (x 3 * y 3)) (he : |e| ≤ 10 * y 3) :
      |e + k * (a + r) - k * (x 3 * y 3)| < 0.1 * (x 3 * y 3) := by
    est [ha, hr, he, hk, ht, hl, dominant_pos hy]
  exact core _ _ _ (head hx hy) (tail hx hy) (linear hp hy)

private lemma p_tail (hp : Params m b) {y : Row} (hy : Dominant y) :
    |y 1 + y 2 + m * b * y 2| ≤ y 3 := by
  have h := mb hp
  generalize m * b = c at *
  est [hy 1 (by decide), hy 2 (by decide), h]

lemma dominant_advance {y : Row} (hy : Dominant y) {n : ℝ} (hn : 100 * y 3 < n) :
    Dominant (advance y n) := by
  have h := dominant_pos hy
  apply all_four
  · intro _; change 100 * |y 1| < n; est [hy 1 (by decide), hn]
  · intro _; change 100 * |y 2| < n; est [hy 2 (by decide), hn]
  · intro _; change 100 * |y 3| < n; est [h, hn]
  · exact fun h => (h rfl).elim

/-- The new slot dominates, and the corresponding dimer lies in the cone
at comparable height. -/
structure Exit (m b k : ℝ) (x y : Row) (n : ℝ) : Prop where
  error : |n - k * (x 3 * y 3)| < 0.1 * (x 3 * y 3)
  big : 10000 * y 3 < n
  shifted : Dominant (advance y n)
  cone : cone (finish m b k x y n)
  near : |height (finish m b k x y n) - n| < 0.1 * n

private lemma cone_core (n v w p : ℝ) (hv : 100 * |v| < w) (hn : 10000 * w < n)
    (hp : |p| < 2 * n) :
    let z : State := ((w / 2, p), ((v - n) / 8, v - w))
    cone z ∧ |height z - n| < 0.1 * n := by
  dsimp only [cone, height]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> est [hv, hn, hp]

lemma exit (hp : Params m b) {x y : Row} (hx : Dominant x) (hy : Dominant y)
    (hl : 10 ^ 5 < x 3) {k : ℝ} (hk : 1 ≤ k) (ht : k ≤ 2) :
    Exit m b k x y (fresh m b k x y) := by
  have hw := dominant_pos hy
  have e := fresh_bound hp hx hy hl hk ht
  generalize fresh m b k x y = n at *
  have hn : 0.9 * (x 3 * y 3) < n := by est [e, hk, hl, hw]
  have big : 10000 * y 3 < n := by est [hn, hw, hl]
  have core (a r : ℝ) (ha : |a - x 3 * y 3| ≤ 0.03 * (x 3 * y 3))
      (hr : |r| ≤ y 3) : |(n - r + k * a) / 4 - m * y 3 / 8| < 2 * n := by
    have i : |k * a| ≤ 3 * n := by est [ha, hn, hk, ht]
    have j : |m * y 3| ≤ n := by est [hp.abs_m, big, hw]
    est [i, j, big, hr]
  have c := cone_core _ _ _ _ (hy 2 (by decide)) big (core _ _ (head hx hy) (p_tail hp hy))
  exact ⟨e, big, dominant_advance hy (by est [big, hw]), c.1, c.2⟩

/-! ## Amplification on an arc -/

/-- Lower bound (linear growth suffices) on logarithmic derivative
for the last entry after `j` steps. -/
structure Fast (c : ℝ) (j : ℕ) (x y : Row) : Prop where
  val : Dominant x
  vel : Dominant y
  large : 10 ^ 5 + (j : ℝ) < x 3
  speed : c * (2 + j) * x 3 < y 3

variable {c : ℝ}

lemma Fast.step {j : ℕ} {x y : Row} (h : Fast c j x y) (hc : 0 < c)
    {n v : ℝ} (a : Exit m b 1 x x n) (r : Exit m b 2 x y v) :
    Fast c (j + 1) (advance x n) (advance y v) := by
  refine ⟨a.shifted, r.shifted, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    change _ < n
    est [a.big, h.large]
  · rw [Nat.cast_add, Nat.cast_one]
    change c * (2 + (j + 1 : ℝ)) * n < v
    have hn : n < 1.1 * (x 3 * x 3) := by est [a.error]
    have hv : 1.9 * (x 3 * y 3) < v := by est [r.error]
    est [hn, hv, hc, h.speed, h.large]

variable (m b) (γ : ℝ → PC 2)

def rows (j : ℕ) (t : ℝ) : Row :=
  obs m b ((T m b)^[j] (γ t))

def arcOut (j : ℕ) (t : ℝ) : State :=
  fromSoft m ((T m b)^[3 + j] (γ t))

private lemma iter (j : ℕ) : ContDiff ℝ ω ((T m b)^[j]) := by
  induction j with
  | zero => exact contDiff_id
  | succ j ih => exact ih.comp (analytic_T m b)

lemma rows_smooth (h : ContDiffAt ℝ 1 γ t) (j : ℕ) :
    ContDiffAt ℝ 1 (rows m b γ j) t := by
  unfold rows
  cd [h, analytic_obs m b, iter m b j]

lemma arcOut_smooth (h : ContDiffAt ℝ 1 γ t) (j : ℕ) :
    ContDiffAt ℝ 1 (arcOut m b γ j) t := by
  unfold arcOut
  cd [h, smooth m, iter m b (3 + j)]

def Speedy (c : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  Fast c j (rows m b γ j t) (deriv (rows m b γ j) t)

structure Hit (j : ℕ) (t : ℝ) : Prop where
  value : cone (arcOut m b γ j t)
  tangent : cone (deriv (arcOut m b γ j) t)
  near : |height (arcOut m b γ j t) - rows m b γ (j + 1) t 3| <
    0.1 * rows m b γ (j + 1) t 3

variable {m b γ}

lemma speedy_step (hp : Params m b) (hs : ContDiffAt ℝ 1 γ t)
    {j : ℕ} (hc : 0 < c) (h : Speedy m b γ c j t) :
    Speedy m b γ c (j + 1) t ∧ Hit m b γ j t := by
  unfold Speedy at *
  let x := rows m b γ j
  let n (s : ℝ) := fresh m b 1 (x s) (x s)
  have d : DifferentiableAt ℝ x t := (rows_smooth m b γ hs j).differentiableAt (by simp)
  have dn := deriv_fresh m b d
  have da := deriv_advance d dn
  have df := deriv_finish m b d dn.differentiableAt
  rw [dn.deriv] at df
  have hl : 10 ^ 5 < x t 3 := lt_of_le_of_lt (by est) h.large
  have a := exit hp h.val h.val hl (k := 1) le_rfl (by est)
  have v := exit hp h.val h.vel hl (k := 2) (by est) le_rfl
  have eq : rows m b γ (j + 1) = fun s => advance (x s) (n s) := by
    ext s : 1
    rw [rows, Function.iterate_succ_apply', shift_obs]
    rfl
  have ef : arcOut m b γ j = fun s => finish m b 1 (x s) (x s) (n s) := by
    ext s : 1
    rw [arcOut, Function.iterate_add_apply, finish_obs]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq, da.deriv]
    exact h.step hc a v
  · rw [ef]
    exact a.cone
  · rw [ef, df.deriv]
    exact v.cone
  · rw [eq, ef]
    exact a.near

/-- One fixed subarc works at all lengths. -/
lemma amplify (hp : Params m b) (ha : Arc m b γ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Ioo 0 r, ∃ c > 0, ∀ t ∈ Icc (-ρ) ρ,
      ContDiffAt ℝ 1 γ t ∧ ∀ j, Speedy m b γ c j t ∧ Hit m b γ j t := by
  let x := rows m b γ 0
  have k : Cone (x 0) (deriv x 0) := ha.cone
  obtain ⟨c, hc, speed⟩ : ∃ c > 0, c * 2 * x 0 3 < deriv x 0 3 := by
    refine ⟨deriv x 0 3 / (4 * x 0 3), ?_, ?_⟩ <;> est [k.pos, k.large]
  have d : ContDiffAt ℝ 1 x 0 := rows_smooth m b γ ha.smooth 0
  have h := d.continuousAt.tendsto
  have g := (d.derivWithin (m := 0) (by simp)).continuousAt.tendsto
  have v := ((tendsto_pi_nhds.mp h 3).const_mul (c * 2)).eventually_lt
    (tendsto_pi_nhds.mp g 3) speed
  have e : ∀ᶠ t in 𝓝 0, t < r ∧ ContDiffAt ℝ 1 γ t ∧ Speedy m b γ c 0 t := by
    filter_upwards [gt_mem_nhds hr, ha.smooth.eventually (by decide),
      k.eventually h g, v] with t tr s p q
    refine ⟨tr, s, p.value, p.velocity, ?_, ?_⟩
    · rw [Nat.cast_zero, add_zero]; exact p.large
    · rw [Nat.cast_zero, add_zero]; exact q
  obtain ⟨ρ, hρ, i⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp e
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at i
  refine ⟨ρ, ⟨hρ, (i (right_mem_Icc.mpr (by est [hρ]))).1⟩, c, hc, fun t ht => ?_⟩
  obtain ⟨-, hs, hv⟩ := i ht
  have all (j : ℕ) : Speedy m b γ c j t := by
    induction j with
    | zero => exact hv
    | succ _ ih => exact (speedy_step hp hs hc ih).1
  exact ⟨hs, fun j => ⟨all j, (speedy_step hp hs hc (all j)).2⟩⟩

private lemma ratio {f : ℝ → ℝ} {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k)
    (h : ∀ t ∈ Icc (-ρ) ρ, DifferentiableAt ℝ f t ∧ 0 < f t ∧ k * f t < deriv f t) :
    k * (ρ - -ρ) * f (-ρ) < f ρ := by
  have a : Convex ℝ _ := convex_Icc (-ρ) ρ
  have d : DifferentiableOn ℝ f (Icc (-ρ) ρ) :=
    fun _ ht => (h _ ht).1.differentiableWithinAt
  have e := d.mono interior_subset
  have g : MonotoneOn f (Icc (-ρ) ρ) := by
    refine monotoneOn_of_deriv_nonneg a d.continuousOn e fun t ht => ?_
    obtain ⟨_, ht₁, ht₂⟩ := h t (interior_subset ht)
    est [ht₁, ht₂, hk]
  have i : -ρ < ρ := by est [hρ]
  have l := left_mem_Icc.mpr i.le
  have lower (t) (ht : t ∈ interior (Icc (-ρ) ρ)) : k * f (-ρ) < deriv f t := by
    have z := interior_subset ht
    est [g l z z.1, (h t z).2.2, hk]
  have v := a.mul_sub_lt_image_sub_of_lt_deriv d.continuousOn e lower (-ρ) l ρ
    (right_mem_Icc.mpr i.le) i
  est [v, (h _ l).2.1]

private lemma compare {M a b k x y : ℝ}
    (hk : 0 < k) (hm : 2 * M < k)
    (hx : |x - a| < 0.1 * a) (hy : |y - b| < 0.1 * b)
    (h : k * a < b) :
    M * x < y := by
  est [hk, hm, hx, hy, h]

lemma conjugacy (hp : Params m b) : Conjugacy m b (coords m) where
  chart := chart m
  smooth_inv := smooth_to m
  step := shift m b
  reversal := reversal m
  scalar z := by change 2 * (z.1 0 / 2) = _; est
  escape γ ha r hr M := by
    obtain ⟨ρ, ⟨hρ, hρ'⟩, c, hc, all⟩ := amplify hp ha hr
    obtain ⟨j, hj⟩ := exists_nat_gt (max (2 * M) (2 * M / (c * (ρ - -ρ))))
    obtain ⟨hj, hw⟩ := max_lt_iff.mp hj
    let k := c * (2 + ((j + 1 : ℕ) : ℝ))
    have hk : 0 < k := by unfold k; est [hc]
    have hm : 2 * M < k * (ρ - -ρ) := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one]
      est [hc, hρ, hw]
    let x := rows m b γ (j + 1)
    let f (t : ℝ) := x t 3
    have data (t : ℝ) (ht : t ∈ Icc (-ρ) ρ) :
        Fast c (j + 1) (x t) (deriv x t) := ((all t ht).2 _).1
    have hit (t : ℝ) (ht : t ∈ Icc (-ρ) ρ) := ((all t ht).2 j).2
    have i : -ρ ≤ ρ := by est [hρ]
    have left := left_mem_Icc.mpr i
    have hl := hit _ left
    refine ⟨ρ, ⟨hρ, hρ'⟩, 3 + j, by omega, ?_, ?_, ?_⟩
    · change Escapes (arcOut m b γ j) ρ
      exact fun t ht => ⟨arcOut_smooth m b γ (all t ht).1 j, (hit t ht).value, (hit t ht).tangent⟩
    · change M < height (arcOut m b γ j (-ρ))
      have g := (data _ left).large
      rw [Nat.cast_add, Nat.cast_one] at g
      est +zeta [hj, hl.near, g]
    · refine (compare (mul_pos hk (by est [hρ])) hm hl.near
        (hit _ (right_mem_Icc.mpr i)).near (ratio (f := f) hρ hk ?_) : _)
      intro t ht
      have d : DifferentiableAt ℝ x t :=
        (rows_smooth m b γ (all t ht).1 _).differentiableAt (by simp)
      have e : HasDerivAt f (deriv x t 3) t := hasDerivAt_pi.mp d.hasDerivAt 3
      exact ⟨e.differentiableAt, dominant_pos (data t ht).val, e.deriv.symm ▸ (data t ht).speed⟩

end Verification

public theorem conjugacySpec : ConjugacySpec := fun _ _ hp => ⟨_, Verification.conjugacy hp⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
