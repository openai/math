module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Render
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Pose crossing

We prove the finite-dimensional crossing criterion
`CrossingTheory`. The proof has four parts:

1. The real calculation of force and lock rank at the design.
2. The two-scale secant argument.
3. Transfer of cube crossing to K.
4. Application and bordered rank.

Part of the reflecting proof; ADS §H primary solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
noncomputable section

/-!
# Force and lock rank at the classical design

This is part of the crossing argument in pose space. Real calculation.
See ADS §H. Variables are (times, doses), the latter scaled so that
the minority fraction is dose divided by the large log.
-/

section
namespace Layout
open scoped SmoothAt

open scoped ContDiff Real Topology FastInstances FastInstances.Normed
open Filter

variable [Request] [Design] [Book]

/-! ## Compactified cost -/

section

abbrev Vars := (Chamber → ℝ) × (Chamber → ℝ)

def start : Vars :=
  (book.T, fun i => book.lock i / (2 * book.m i))

def mass (i : Chamber) : ℝ := book.factor * book.m i

def beta (e : Side) : ℝ := if e.2 then -book.R e.1 else book.R e.1

def pair (t r : ℝ) : ℝ := Pair.F t r + (Real.log 2 - 1)

/-- First parameter = inverse large log; others = fees multiplied by it. -/
abbrev Rates := ℝ × (Side → Side → ℝ)

def energy (p : Vars) (q : Rates) (e : Side) : ℝ :=
  let v := p.2 e.1 * q.1
  mass e.1 * if e.2 then v else 1 - v

def level (p : Vars) (q : Rates) : ℝ :=
  ∑ e, energy p q e * pair (-p.1 e.1) (beta e)

def pairCost (p : Vars) (q : Rates) (a t : Chamber → ℝ) (e e' : Side) : ℝ :=
  let i := e.1
  let j := e'.1
  if i = j ∧ e ≠ e' then
    (mass i / a i)^2 * (1 - p.2 i * q.1) * p.2 i *
      (1 + q.2 e e' - q.1 * Real.log (a i))
  else
    energy p q e / a i * (energy p q e' / a j) *
      pair (p.1 i + t i - (p.1 j + t j)) (a i * beta e + a j * beta e')

def burst (k : Chamber) (d : ℝ) : Chamber → ℝ :=
  fun i => if i = k then d else 0

abbrev Args := Vars × Rates × ℝ

def center : Args := (start, 0, 0)

/-- Move chamber k at time rate u and dilation rate v. -/
def action (u v : ℝ) (k : Chamber) (x : Args) : ℝ :=
  let p := x.1
  let q := x.2.1
  let d := x.2.2
  let a := 1 + burst k (v*d)
  let t := burst k (u*d)
  (∑ e, ∑ e', pairCost p q a t e e') / 2 + mass k * level p q * (v*d)

def feed (u v : ℝ) (k : Chamber) (x : Args) : ℝ :=
  deriv (fun d => action u v k (x.1, x.2.1, d)) x.2.2

def plan (p : Vars) : Plan book.n :=
  { book with T := p.1 }

def belt (p : Vars) : ℝ :=
  2 / √π / target * (plan p).slope

end

/-! ## Smoothness -/

lemma beta_ne (e : Side) : beta e ≠ 0 := by
  have h := (book_good.R_pos e.1).ne'
  unfold beta
  split <;> simp only [ne_eq, neg_eq_zero] <;> exact h

lemma spread (e e' : Side) (h : ¬ (e.1 = e'.1 ∧ e ≠ e')) :
    (book.T e.1 - book.T e'.1)^2 + (beta e + beta e')^2 ≠ 0 := by
  apply ne_of_gt
  by_cases r : e.1 = e'.1
  · obtain rfl : e = e' := not_not.mp fun z => h ⟨r, z⟩
    apply add_pos_of_nonneg_of_pos (sq_nonneg _)
    apply sq_pos_of_ne_zero
    rw [←two_mul]
    exact mul_ne_zero (by norm_num) (beta_ne _)
  · have z := sub_ne_zero.mpr (book_good.T_inj.ne r)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero z) (sq_nonneg _)

private lemma cd_energy (e : Side) :
    ContDiffAt ℝ 2 (fun x : Args => energy x.1 x.2.1 e) center := by
  simp only [energy]
  split <;> smooth_at

private lemma cd_level :
    ContDiffAt ℝ 2 (fun x : Args => level x.1 x.2.1) center := by
  simp only [level]
  apply ContDiffAt.sum
  intro e _
  refine (cd_energy e).mul ?_
  have h : (-center.1.1 e.1)^2 + (beta e)^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (beta_ne _))).ne'
  unfold pair Pair.F
  smooth_at

  exact h

variable (u v : ℝ) (k : Chamber)

lemma burst_zero : burst k 0 = 0 := funext fun i => by simp [burst]

private lemma cd_pair {a t : Args → Chamber → ℝ}
    (ca : ∀ i, ContDiffAt ℝ 2 (a · i) center) (ct : ∀ i, ContDiffAt ℝ 2 (t · i) center)
    (ea : a center = 1) (et : t center = 0) (e e' : Side) :
    ContDiffAt ℝ 2 (fun x => pairCost x.1 x.2.1 (a x) (t x) e e') center := by
  have ca₁ := ca e.1
  have ca₂ := ca e'.1
  have ct₁ := ct e.1
  have ct₂ := ct e'.1
  have ha i : a center i ≠ 0 := by rw [ea]; exact one_ne_zero
  simp only [pairCost]
  split
  · smooth_at
    all_goals exact ha _
  · rename_i h
    refine (((cd_energy _).div ca₁ (ha _)).mul ((cd_energy _).div ca₂ (ha _))).mul ?_
    unfold pair Pair.F
    smooth_at
    rw [ea, et]
    simp only [Pi.zero_apply, Pi.one_apply, add_zero, one_mul]
    exact spread _ _ h

lemma cd_action : ContDiffAt ℝ 2 (action u v k) center := by
  unfold action
  dsimp only
  refine ContDiffAt.add (.div_const ?_ 2) ?_
  · apply ContDiffAt.sum
    intro e _
    apply ContDiffAt.sum
    intro e' _
    refine cd_pair (a := fun x => 1+burst k (v*x.2.2)) (t := fun x => burst k (u*x.2.2)) ?_ ?_ ?_ ?_ _ _
    · intro i
      simp only [Pi.add_apply, burst]
      split <;> smooth_at
    · intro i
      simp only [burst]
      split <;> smooth_at
    · simp only [center, mul_zero, burst_zero, add_zero]
    · simp only [center, mul_zero, burst_zero]
  · have h := cd_level
    smooth_at

lemma cd_feed : ContDiffAt ℝ 1 (feed u v k) center := by
  let f (x : Args) (d : ℝ) := action u v k (x.1, x.2.1, d)
  let g (y : Args × ℝ) : Args := (y.1.1, y.1.2.1, y.2)
  have hg : ContDiffAt ℝ 2 g (center, center.2.2) := by
    unfold g; smooth_at
  have ca : ContDiffAt ℝ 2 (action u v k) (g (center, center.2.2)) := cd_action u v k
  have c : ContDiffAt ℝ 2 (Function.uncurry f) (center, center.2.2) := ca.comp _ hg
  have cd : ContDiffAt ℝ 1 (fun x => fderiv ℝ (f x) x.2.2) center := c.fderiv (by smooth_at) (by decide)
  exact cd.clm_apply contDiffAt_const

lemma C_pos (i : Chamber) : 0 < book.C i := by
  by_contra! h
  have hw := book_good.width_pos i
  rw [Plan.width, Real.sqrt_eq_zero_of_nonpos h, zero_div] at hw
  exact (lt_irrefl _ hw)

lemma cd_belt : ContDiffAt ℝ 1 belt start := by
  unfold belt Plan.slope
  refine ContDiffAt.mul contDiffAt_const ?_
  apply ContDiffAt.sum
  intro i _
  have hn : (start.1 i ^ 2 + book.R i ^ 2)^2 ≠ 0 := by
    have := book_good.R_pos i
    positivity
  refine ContDiffAt.div ?_ ?_ ((book_good.width_pos i).ne')
  · simp only [Pattern.kick, plan]
    smooth_at
    exact hn
  · rw [show (fun p => (plan p).width i) = (fun p => √((plan p).C i) / book.ip i) from rfl]
    refine ContDiffAt.div_const (.sqrt ?_ ?_) _
    simp only [Plan.C, plan]
    smooth_at
    exact hn
    exact (C_pos i).ne'

lemma start_belt : belt start = 0 := by
  change 2 / √π / target * book.slope = _
  rw [book_good.cancel, mul_zero]

/-! ## At zero rates only the majority and the lock product survive -/

variable (p : Vars) (a t : Chamber → ℝ)

def aim (i j : Chamber) : ℝ :=
  pair (p.1 i + t i - (p.1 j + t j)) (a i * book.R i + a j * book.R j)

def clash (i j : Chamber) : ℝ :=
  (mass i / a i) * (mass j / a j) * aim p a t i j

def lock (i : Chamber) : ℝ :=
  (mass i / a i)^2 * p.2 i

lemma pair_zero (i j : Chamber) :
    (∑ b, ∑ c, pairCost p 0 a t (i, b) (j, c)) =
    clash p a t i j + (if i=j then 2*lock p a i else 0) := by
  by_cases hij : i = j
  · subst j
    simp [pairCost, energy, beta, clash, aim, lock]
    ring
  · simp [pairCost, energy, beta, clash, aim, hij]

lemma level_zero :
    level p 0 = ∑ i, mass i * pair (-p.1 i) (book.R i) := by
  rw [level, Fintype.sum_prod_type]
  simp [energy, beta]

lemma cost_zero :
    (∑ e, ∑ e', pairCost p 0 a t e e') =
    (∑ i, ∑ j, clash p a t i j) + ∑ i, 2*lock p a i := by
  simp_rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [pair_zero]
  rw [Finset.sum_add_distrib]
  simp

/-! ## First variation -/

omit [Request] [Design] [Book] in
lemma pair_deriv {x y : ℝ → ℝ} {x' y' : ℝ}
    (hx : HasDerivAt x x' 0) (hy : HasDerivAt y y' 0) (hne : 0 < y 0) :
    HasDerivAt (fun d => pair (x d) (y d))
      (-Pair.f (x 0) (y 0)*x' + Pair.dR (x 0) (y 0)*y') 0 := by
  have h := (hx.pow 2).add (hy.pow 2)
  have hn : x 0^2+y 0^2 ≠ 0 := by positivity
  refine ((((h.log hn).neg.div_const 2).add ((hx.pow 2).div h hn)).add_const
    (Real.log 2-1)).congr_deriv ?_
  simp only [Pair.f, Pair.dR, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp
  ring

omit [Request] [Design] [Book] in
lemma f_deriv {x : ℝ → ℝ} {x' y : ℝ} (hx : HasDerivAt x x' 0) (hy : 0 < y) :
    HasDerivAt (fun d => Pair.f (x d) y) (Pair.fT (x 0) y * x') 0 := by
  have hn : x 0^2+y^2 ≠ 0 := by positivity
  refine ((hx.mul ((hx.pow 2).sub_const (y^2))).div
    (((hx.pow 2).add_const (y^2)).pow 2) (pow_ne_zero 2 hn)).congr_deriv ?_
  simp only [Pair.fT, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp
  ring

def amt (d : ℝ) := (1 + burst k (v*d))

def mark (i : Chamber) : ℝ := if i=k then 1 else 0

lemma burst_d (i : Chamber) : HasDerivAt (fun d => burst k (v*d) i) (mark k i * v) 0 := by
  simp only [burst, mark]
  split
  · simpa only [mul_one, one_mul] using (hasDerivAt_id' (0 : ℝ)).const_mul v
  · rw [zero_mul]
    exact hasDerivAt_const _ _

lemma amt_d (i : Chamber) : HasDerivAt (fun d => amt v k d i) (mark k i * v) 0 :=
  (burst_d v k i).const_add 1

lemma amt_init (i : Chamber) : amt v k 0 i = 1 := by
  simp [amt, burst_zero]

lemma mass_d (i : Chamber) : HasDerivAt (fun d => mass i / amt v k d i)
    (-(mass i)*(mark k i*v)) 0 := by
  refine ((hasDerivAt_const (0 : ℝ) (mass i)).div (amt_d v k i)
    (by rw [amt_init]; exact one_ne_zero)).congr_deriv ?_
  rw [amt_init]
  ring

def score (i j : Chamber) : ℝ :=
  let x := p.1 i-p.1 j
  let y := book.R i+book.R j
  mass i * mass j * (-Pair.f x y * u + (book.R i * Pair.dR x y - pair x y) * v)

omit [Request] [Design] [Book] in
lemma sym (x y : ℝ) :
    Pair.f (-x) y = -Pair.f x y ∧ Pair.dR (-x) y = Pair.dR x y ∧ pair (-x) y = pair x y := by
  simp [Pair.f, Pair.dR, pair, Pair.F, neg_div]

lemma clash_d (i j : Chamber) :
    HasDerivAt (fun d => clash p (amt v k d) (burst k (u*d)) i j)
      (mark k i * score u v p i j + mark k j * score u v p j i) 0 := by
  let x d := p.1 i + burst k (u*d) i - (p.1 j + burst k (u*d) j)
  let y d := amt v k d i * book.R i + amt v k d j * book.R j
  have x0 : x 0 = p.1 i - p.1 j := by simp [x, burst_zero]
  have y0 : y 0 = book.R i + book.R j := by simp [y, amt_init]
  have hx : HasDerivAt x (mark k i*u-mark k j*u) 0 :=
    ((burst_d ..).const_add _).sub ((burst_d ..).const_add _)
  have hy : HasDerivAt y (mark k i*v*book.R i + mark k j*v*book.R j) 0 :=
    ((amt_d ..).mul_const _).add ((amt_d ..).mul_const _)
  refine (((mass_d v k i).mul (mass_d v k j)).mul
    (pair_deriv hx hy (by rw [y0]; exact add_pos (book_good.R_pos _) (book_good.R_pos _)))).congr_deriv ?_
  simp only [amt_init, x0, y0, div_one, Pi.mul_apply, score]
  rw [←neg_sub (p.1 i), add_comm (book.R j), (sym ..).1, (sym ..).2.1, (sym ..).2.2]
  ring

lemma lock_d (i : Chamber) :
    HasDerivAt (fun d => 2*lock p (amt v k d) i)
      (mark k i * (-4*mass i^2*p.2 i*v)) 0 := by
  refine ((((mass_d v k i).pow 2).mul_const (p.2 i)).const_mul 2).congr_deriv ?_
  rw [amt_init]
  ring

lemma feed_eq :
    feed u v k (p, 0, 0) =
      (∑ j, score u v p k j) +
        (mass k * level p 0 - 2 * mass k ^ 2 * p.2 k) * v := by
  unfold feed
  simp only [action, cost_zero]
  apply HasDerivAt.deriv
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => clash_d u v k p i j))
  have hl := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => lock_d v k p i)
  refine (((hd.add hl).div_const 2).add (((hasDerivAt_id' (0 : ℝ)).const_mul v).const_mul
    (mass k * level p 0))).congr_deriv ?_
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [mark]
  ring

lemma row_formula : feed u v k (p, 0, 0) = mass k * book.factor *
    (-u * (∑ j, book.m j * (plan p).pull k j) + v * (plan p).lock k)
    - 2 * mass k ^ 2 * p.2 k * v := by
  rw [feed_eq, sub_mul, ←add_sub_assoc]
  congr 1
  rw [level_zero]
  unfold Pattern.lock Pattern.dilation Pattern.level
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [score, plan, Pattern.pull, mass, pair]
  ring

lemma feed_center : feed u v k center = 0 := by
  unfold center
  rw [row_formula]
  change mass k * book.factor *
    (-u * (∑ j, book.m j * book.pull k j) + v * book.lock k) -
    2 * mass k ^ 2 * (book.lock k / (2 * book.m k)) * v = 0
  rw [book_good.force]
  unfold mass
  have := book_good.m_pos k
  field_simp
  ring

/-! ## Rank calculation -/

lemma factor_pos : 0 < book.factor := by
  unfold Pattern.factor Wave.p₀ Pattern.total
  have : 0 < c 11 := c_pos (by decide)
  exact div_pos (by positivity) (Finset.sum_pos (fun _ _ => book_good.m_pos _) Finset.univ_nonempty)

lemma mass_pos (i : Chamber) : 0 < mass i :=
  mul_pos factor_pos (book_good.m_pos i)

def resp : Vars →L[ℝ] ℝ :=
  (fderiv ℝ (feed u v k) center).comp (ContinuousLinearMap.inl ℝ _ _)

def angle : Vars →L[ℝ] ℝ :=
  fderiv ℝ belt start

lemma feed_move (w : Vars) :
    HasDerivAt (fun t : ℝ => feed u v k (start+t • w, 0, 0)) (resp u v k w) 0 := by
  have h : HasDerivAt (fun t : ℝ => (start+t • w, (0 : Rates), (0 : ℝ))) (w, 0, 0) 0 := by
    have h :=
      (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add start).prodMk
        (hasDerivAt_const _ ((0:Rates), (0:ℝ)))
    rw [one_smul] at h
    exact h
  exact ((cd_feed u v k).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ h
    (by simp [center])

lemma response_le (w : Vars) (hz : ∀ k : Chamber, k ≠ 0 → resp 1 0 k w = 0)
    (i : Chamber) : w.1 i ≤ w.1 0 := by
  let val (t : ℝ) (k : Chamber) := (start+t • w).1 k
  have hv k : HasDerivAt (fun t => val t k) (w.1 k) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (w.1 k)).const_add (start.1 k)
    rw [one_mul] at h; exact h
  let c (k j : Chamber) := Pair.fT (val 0 k - val 0 j) (book.R k + book.R j)
  have hp k j : k ≠ j → 0 < c k j := by
    simpa only [c, val, zero_smul, add_zero, start] using book_good.rank k j
  have zero (k : Chamber) (hk : k ≠ 0) :
      ∑ j, book.m j * (c k j * (w.1 k - w.1 j)) = 0 := by
    have f := feed_move 1 0 k w
    simp only [row_formula, zero_mul, add_zero, mul_zero, sub_zero, hz k hk] at f
    have d (j : Chamber) : HasDerivAt (fun t : ℝ => (plan (start+t • w)).pull k j)
        (c k j * (w.1 k - w.1 j)) 0 := by
      have h := f_deriv ((hv k).sub (hv j)) (add_pos (book_good.R_pos k) (book_good.R_pos j))
      exact h
    have eq := (((HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (d j).const_mul (book.m j))).const_mul (-1)).const_mul
      (mass k * book.factor)).unique f
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
      (mul_pos (mass_pos k) factor_pos).ne')).resolve_left (by norm_num)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ w.1 Finset.univ_nonempty
  refine le_trans (hk _ (Finset.mem_univ i)) ?_
  by_contra! ht
  have hn : k ≠ 0 := by rintro rfl; exact ht.false
  refine (zero k hn).not_gt (Finset.sum_pos' ?_ ?_)
  · intro j hj
    by_cases e : k = j
    · simp [e]
    exact (mul_nonneg (book_good.m_pos j).le (mul_nonneg (hp k j e).le
      (sub_nonneg.mpr (hk j hj))))
  · exact ⟨0, Finset.mem_univ _, mul_pos (book_good.m_pos _) (mul_pos (hp k 0 hn)
      (sub_pos.mpr ht))⟩

lemma response_const (w : Vars) (hz : ∀ k : Chamber, k ≠ 0 → resp 1 0 k w = 0)
    (i : Chamber) : w.1 i = w.1 0 :=
  le_antisymm (response_le w hz i) (neg_le_neg_iff.mp
    (response_le (-w) (fun k hk => by rw [map_neg, hz k hk, neg_zero]) i))

lemma response_angle (w : Vars) (hw : ∀ i, w.1 i = w.1 0) (ha : angle w = 0) :
    w.1 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ => belt (start+t • w)) (angle w) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add start
    rw [one_smul] at h
    exact (cd_belt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)
  rw [ha] at hd
  have e (t : ℝ) : plan (start+t • w) = book.shift (t * w.1 0) := by
    have t_eq : (start+t • w).1 = (fun i => book.T i + t * w.1 0) := funext fun i => by
      change book.T i + t * w.1 i = _
      rw [hw i]
    unfold plan; rw [t_eq]; rfl
  simp only [belt, e] at hd
  obtain ⟨b, hb, h⟩ := book_good.simple
  have hd₂ := h.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).mul_const (w.1 0)) (zero_mul _).symm
  have eq := (hd₂.const_mul _).unique hd
  have pos : 0 < 2 / √π / target := by unfold target; positivity
  rw [one_mul] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos.ne')).resolve_left hb

lemma response_lock (w : Vars) (hw : w.1 = 0)
    (hd : ∀ i, resp 0 1 i w = 0) (i : Chamber) : w.2 i = 0 := by
  have E (t : ℝ) : plan (start+t • w) = book := by
    unfold plan
    rw [Prod.fst_add, Prod.smul_fst, hw, smul_zero, add_zero]
    rfl
  have f := feed_move 0 1 i w
  simp only [row_formula, hd, neg_zero, zero_mul, zero_add, mul_one, one_mul, E] at f
  have g := ((hasDerivAt_id' (0 : ℝ)).mul_const (w.2 i)).const_add (start.2 i)
  rw [one_mul] at g
  have eq := (((g.const_mul (2 * mass i ^ 2)).const_sub
    (mass i * book.factor * book.lock i))).unique f
  exact (mul_eq_zero.mp (neg_eq_zero.mp eq)).resolve_left (by have := mass_pos i; positivity)

lemma rank (w : Vars)
    (ht : ∀ i : Chamber, i ≠ 0 → resp 1 0 i w = 0)
    (hd : ∀ i, resp 0 1 i w = 0)
    (hs : angle w = 0 ∨ w.1 0 = 0) : w = 0 := by
  have he := response_const w ht
  have h : w.1 0 = 0 := hs.elim (response_angle w he) id
  have z : w.1 = 0 := funext fun i => (he i).trans h
  exact Prod.ext z (funext (response_lock w z hd))

end Layout
end
/-!
# Finite secants for the pose crossing

For values with arguments near the design we can replace `leading`
by a feed (ordinary classical directional derivative) at a slightly
displaced argument. We thus automatically obtain a **C¹** estimate
at the two scales of interest:

1. tiny compared with every real number, but larger than the cost inverse-log
   fluctuations; across this pose window we shall apply a cube-crossing
   lemma with the common translation and slope tune included;
2. tiny like a small power, a secant simulating the derivative at an
   actual solution.

So the log singularity and the tiny minority energy do not lead to
any losses in the argument for invertibility.

Part of the reflecting proof, ADS §H primary solve.
-/

section
namespace Window

open Ultra ZoomCalc Wave
open Wave.Mem (plume)
open scoped ContDiff Topology FastInstances FastInstances.Normed
open Filter

open Asymptotics in
lemma secant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {f : E → ℝ} {x y : Hy E} {k : Hy ℝ} (hf : ContDiffAt ℝ 1 f a)
    (hx : Tendsto @x uf (𝓝 a)) (hy : Tendsto @y uf (𝓝 a))
    (hd : Near (𝓝 b) (k • (y-x))) :
    Near (𝓝 (fderiv ℝ f a b)) (k * (f y - f x)) := by
  have h := (hf.hasStrictFDerivAt (by decide)).isLittleO.comp_tendsto (hy.prodMk_nhds hx)
  have g := (isBigO_refl @k uf).smul_isLittleO h
  have u := (isLittleO_one_iff ℝ).mp (g.trans_isBigO (hd.isBigO_one ℝ))
  have v := u.add (((fderiv ℝ f a).continuous.tendsto b).comp hd)
  simpa only [Function.comp_def, map_smul, ← smul_add, sub_add_cancel, zero_add] using! v

variable [Request] [Design] [Book] [Block]
open Layout (Args Vars Rates center start)
open Pose

abbrev Fees := Side → Side → K
abbrev Small := K × (Side → Side → K)

def rates (fee : Fees) : Small :=
  (logPlume⁻¹, fun e g => logPlume⁻¹ * fee e g)

/-! ## Reading the leading action -/

section

lemma read_mass (i : Chamber) : Reads (mass i) (Layout.mass i) :=
  .real _

lemma read_beta (e : Side) : Reads (beta e) (Layout.beta e) := by
  unfold beta Layout.beta; split
  · exact .neg (.real _)
  · exact .real _

variable {fee : Fees} {p : Pose} {x : Hy Vars} {q : Hy Rates}

lemma read_energy (rp : Reads p x) (rq : Reads (rates fee) q) (e : Side) :
    Reads (p.energy e) (Layout.energy x q e) := by
  simp only [energy, Layout.energy, div_eq_mul_inv]
  have h := (rp.snd.apply e.1).mul rq.fst
  split
  · exact (read_mass _).mul h
  · exact (read_mass _).mul (.sub .one h)

omit [Book] in
lemma read_pair {t r : K} {x y : Hy ℝ} (ht : Reads t x) (hr : Reads r y)
    (nz : t^2 + r^2 ≠ 0) : Reads (pair t r) (Layout.pair x y) := by
  have h := (ht.pow 2).add (hr.pow 2)
  exact ((((h.log nz).neg.div (.ofNat 2) (by norm_num)).add ((ht.pow 2).div h nz)).add
    (((Reads.ofNat 2).log (by norm_num)).sub .one))

lemma read_level (rp : Reads p x) (rq : Reads (rates fee) q) :
    Reads (level p) (Layout.level x q) := by
  refine .sum fun e _ => (read_energy rp rq e).mul (read_pair (rp.fst.apply _).neg (read_beta e) ?_)
  have h := (read_beta e).shadow_const.ne_zero (Layout.beta_ne e)
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'

variable {a t : Chamber → K} {r s : Hy (Chamber → ℝ)}

omit [Request] [Design] [Book] [Block] in
lemma resolve {F : Type} [Field F] (l : F) (hl : l ≠ 0) (m b a f g : F) :
    m * (1-b/l) / a * (m * (b/l) / a) * (l+f-g) =
      (m/a)^2 * (1-b*l⁻¹) * b * (1+l⁻¹*f-l⁻¹*g) := by
  have e : l⁻¹ * (l+f-g) = 1+l⁻¹*f-l⁻¹*g := by rw [mul_sub, mul_add, inv_mul_cancel₀ hl]
  rw [←e]
  simp only [div_eq_mul_inv, sq]
  generalize l+f-g = z, 1-b*l⁻¹ = s
  ring

lemma pairCost_opposite (lp : logPlume ≠ 0) (e g : Side)
    (op : e.1 = g.1 ∧ e ≠ g) :
    pairCost fee p a t e g =
      let i := e.1
      (mass i / a i)^2 * (1 - p.b i * (rates fee).1) * p.b i *
        (1 + (rates fee).2 e g - (rates fee).1 * K.log (a i)) := by
  simp only [pairCost, ite_eq_left op, energy, rates]
  rcases e with ⟨i, b⟩
  rcases g with ⟨j, c⟩
  obtain rfl : i = j := op.1
  have h : b ≠ c := fun h => op.2 (Prod.ext rfl h)
  cases b <;> cases c
  · contradiction
  · exact resolve _ lp ..
  · rw [mul_comm (_ / _) (_ / _)]
    exact resolve _ lp ..
  · contradiction

lemma read_pairCost (lp : logPlume ≠ 0)
    (hp : Shadows p start) (ha : Shadows a 1) (ht : Shadows t 0)
    (rp : Reads p x) (rq : Reads (rates fee) q)
    (ra : Reads a r) (rs : Reads t s) (e g : Side) :
    Reads (pairCost fee p a t e g) (Layout.pairCost x q r s e g) := by
  have nz i := (ha.apply i).ne_zero one_ne_zero
  simp only [Layout.pairCost]
  split
  · rename_i op
    rw [pairCost_opposite lp _ _ op]
    exact (((((read_mass _).div (ra.apply _) (nz _)).pow 2).mul
      (.sub .one ((rp.snd.apply _).mul rq.fst))).mul (rp.snd.apply _)).mul
      ((.sub (.add .one ((rq.snd.apply _).apply _)) (rq.fst.mul ((ra.apply _).log (nz _)))))
  · rename_i no
    simp only [pairCost, ite_eq_right no]
    have t' i := (rp.fst.apply i).add (rs.apply i)
    have r' (w : Side) := (ra.apply w.1).mul (read_beta w)
    refine (((read_energy rp rq _).div (ra.apply _) (nz _)).mul
      ((read_energy rp rq _).div (ra.apply _) (nz _))).mul
        (read_pair ((t' _).sub (t' _)) ((r' _).add (r' _)) ?_)
    have ts i := (hp.fst.apply i).add (ht.apply i)
    have rs' (w : Side) := (ha.apply w.1).mul (read_beta w).shadow_const
    refine ((((ts _).sub (ts _)).pow 2).add (((rs' _).add (rs' _)).pow 2)).ne_zero ?_
    simp only [Pi.zero_apply, add_zero, Pi.one_apply, one_mul]; exact Layout.spread e g no

def action (fee : Fees) (p : Pose) (u v : ℝ) (i : Chamber) (d : K) : K :=
  selfCost fee p (1 + Pi.single i (K.real v * d)) (Pi.single i (K.real u * d)) +
    mass i * level p * (K.real v * d)

variable (u v : ℝ) (i : Chamber) {d : K} {z : Hy ℝ}

lemma read_burst (rd : Reads d z) : Reads (Pi.single i d : Chamber → K) (Layout.burst i z) := by
  intro j
  simp only [Pi.single_apply, Layout.burst]
  split
  · exact rd
  · exact .zero

lemma burst_shadow (hd : Shadows d 0) :
    Shadows (Pi.single i (K.real v * d) : Chamber → K) 0 := by
  refine .pi fun j => ?_
  simp only [Pi.single_apply, Pi.zero_apply]
  split
  · simpa only [mul_zero] using (Shadows.real v).mul hd
  · exact .zero

lemma read_action (lp : logPlume ≠ 0) (hp : Shadows p start) (hd : Shadows d 0)
    (rp : Reads p x) (rq : Reads (rates fee) q) (rd : Reads d z) :
    Reads (action fee p u v i d) (Layout.action u v i (x, q, z)) := by
  have h := (Shadows.one (A := Chamber → K)).add (burst_shadow v i hd)
  rw [add_zero] at h
  have vd := (Reads.real v).mul rd
  exact .add
    (.div (.sum fun _ _ => .sum fun _ _ =>
      read_pairCost lp hp h (burst_shadow u i hd) rp rq
        (.add .one (read_burst i vd)) (read_burst i ((Reads.real _).mul rd)) _ _)
      (.ofNat 2) (by norm_num))
    (((read_mass i).mul (read_level rp rq)).mul vd)
end

omit [Block] in
lemma mvt (u v : ℝ) (i : Chamber) {x : Hy Vars} {q : Hy Rates} {d : Hy ℝ}
    (hx : Tendsto @x uf (𝓝 start)) (hq : Tendsto @q uf (𝓝 0))
    (hd : Tendsto @d uf (𝓝 0)) (pos : Ev (0 < d)) :
    Ev (∃ z ∈ Set.Ioo 0 d,
      Layout.feed u v i (x, q, z) =
        (Layout.action u v i (x, q, d) - Layout.action u v i (x, q, 0)) / d) := by
  let f [UIdx] (s : ℝ) := Layout.action u v i (x, q, s)
  have diff : Ev (∀ z ∈ Set.Icc 0 d, DifferentiableAt ℝ f z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have tz : Tendsto @z uf (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
        (hz.mono fun h => h.1) (hz.mono fun h => h.2)
    have ha : Near (𝓝 center) (x, q, z) := hx.prodMk_nhds (hq.prodMk_nhds tz)
    refine (ha.ev ((Layout.cd_action u v i).eventually (by decide))).mono fun h => ?_
    exact (h.differentiableAt (by decide)).comp
      (f := fun s => (x, q, s)) _ ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk differentiableAt_id))
  filter_upwards [pos, diff] with j hp diff
  obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope f hp
    (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (diff s (Set.Ioo_subset_Icc_self hs)).differentiableWithinAt)
  rw [sub_zero] at eq
  exact ⟨z, hz, eq⟩

def Tst (u v : ℝ) (i : Chamber) (p : Pose) (r : Small) (a : K) : Prop :=
  ∃ d y : K, Price 0.15 d ∧ Price 0.15 (a-y) ∧
    ∃ z : Hy Args, Reads (p, r, d) z ∧ Reads y (Layout.feed u v i z)

lemma tst_of_slope (u v : ℝ) (i : Chamber) (lp : logPlume ≠ 0)
    {fee : Fees} {p : Pose} (hp : Shadows p start) (hr : Shadows (rates fee) 0)
    {a : K} (ha : Price 0.15 (a -
      (action fee p u v i (mon 0.25) - action fee p u v i 0) / mon 0.25)) :
    Tst u v i p (rates fee) a := by
  obtain ⟨x, rp⟩ := exists_reads p
  obtain ⟨q, rq⟩ := exists_reads (rates fee)
  obtain ⟨z, rd⟩ := exists_reads (mon 0.25)
  have pd := Price.mon 0.25
  have sd := (pd.high (by norm_num)).shadows
  obtain ⟨b, hb⟩ := ev_exists.mp (mvt u v i (hp rp) (hr rq) (sd rd) (rd.ev_pos (mon_pos _)))
  have lo := hb.mono fun h => h.1.1.le
  have hi := hb.mono fun h => h.1.2.le
  have h := (rd.moderate.of_bound (.of_le lo hi)).reads
  exact ⟨_, _, ((pd.of_le (h.nonneg lo) (h.le rd hi)).mono (by norm_num)), ha, _,
    rp.pair (rq.pair h),
    (((read_action u v i lp hp sd rp rq rd).sub
      (read_action u v i lp hp .zero rp rq .zero)).div rd (mon_pos _).ne').congr
      (hb.mono fun e => e.2.symm)⟩

def base : Pose :=
  (fun i => K.real (book.T i), targetB)

lemma read_base : Reads base start :=
  .pair (fun _ => .real _) (fun _ => .real _)

lemma base_shadow : Shadows base start := read_base.shadow_const

structure Seen (p : Pose) (r : Small) (y : Pose) : Prop where
  pose : Shadows p start
  rates : Shadows r 0
  time (i) : Tst 1 0 i p r (y.1 i)
  dil (i) : Tst 0 1 i p r (y.2 i)

lemma tst_base (u v : ℝ) (i : Chamber) : Tst u v i base 0 0 := by
  refine ⟨0, 0, .zero, by rw [sub_self]; exact .zero, center, read_base.pair .zero, ?_⟩
  change Reads (0 : K) (Layout.feed u v i center)
  rw [Layout.feed_center]
  exact .zero

lemma seen_base : Seen base 0 0 := ⟨base_shadow, .zero, tst_base 1 0, tst_base 0 1⟩

lemma seen (lp : logPlume ≠ 0)
    {fee : Fees} {p y : Pose} (hp : Shadows p start) (hr : Shadows (rates fee) 0)
    (h : CostOK fee p y) : Seen p (rates fee) y := by
  refine ⟨hp, hr, fun i => tst_of_slope _ _ _ lp hp hr ?_, fun i => tst_of_slope _ _ _ lp hp hr ?_⟩
  · simp only [action, map_one, map_zero, zero_mul, one_mul, Pi.single_zero, mul_zero, add_zero]
    exact h.1 i
  · simp only [action, map_one, map_zero, zero_mul, one_mul, Pi.single_zero, mul_zero, add_zero]
    rw [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ (mon_pos _).ne']
    exact h.2 i

def force (w : Vars) : Vars :=
  (fun i => Layout.resp 1 0 i w, fun i => Layout.resp 0 1 i w)

lemma Seen.sec {p q y z : Pose} {r s : Small} {k : K} {w : Vars}
    (hp : Seen p r y) (hq : Seen q s z) (pk : Price (-0.1) k)
    (dp : Shadows (k • (q-p)) w) (dr : Shadows (k • (s-r)) 0) :
    Shadows (k • (z-y)) (force w) := by
  have h (u v : ℝ) (i : Chamber) (a b : K)
      (ha : Tst u v i p r a) (hb : Tst u v i q s b) :
      Shadows (k * (b-a)) (Layout.resp u v i w) := by
    obtain ⟨d, c, pd, hc, x, rx, rc⟩ := ha
    obtain ⟨e, f, pe, hf, l, rl, rf⟩ := hb
    have hx := hp.pose.pair (hp.rates.pair (pd.high (by norm_num)).shadows)
    have hl := hq.pose.pair (hq.rates.pair (pe.high (by norm_num)).shadows)
    have dd := dp.pair (dr.pair ((pk.mul (pe.sub pd)).high (by norm_num)).shadows)
    obtain ⟨m, rm⟩ := exists_reads k
    have hs : Shadows (k * (f-c)) (Layout.resp u v i w) :=
      (rm.mul (rf.sub rc)).shadows
        (secant (b := (w, 0, 0)) (Layout.cd_feed u v i) (hx rx) (hl rl)
          (dd (rm.smul (rl.sub rx))))
    have g := hs.add ((pk.mul (hf.sub hc)).high (by norm_num)).shadows
    rw [add_zero, ←mul_add, show f-c+(b-f-(a-c)) = b-a by abel] at g
    exact g
  exact shadows_prod_iff.mpr ⟨.pi (fun i => h _ _ i _ _ (hp.time i) (hq.time i)),
    .pi (fun i => h _ _ i _ _ (hp.dil i) (hq.dil i))⟩

omit [Request] [Design] [Book] [Block] in
lemma variance_pos {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (t : F) {r g : F} (hr : 0 < r) (hg : 0 < g) :
    0 < (((2*t)^2 * r^2 * g + (r^2 - t^2)^2 / g) / (t^2+r^2)^2) := by
  have r2 := pow_pos hr 2
  refine div_pos ?_ (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) r2) _)
  by_cases h : t = 0
  · rw [h, mul_zero, sq (0 : F), mul_zero, zero_mul, zero_mul, zero_add, sub_zero]
    exact div_pos (pow_pos r2 _) hg
  · have h2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero h)
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos h2 r2) hg)
      (div_nonneg (sq_nonneg _) hg.le)

lemma read_belt {p : Pose} {x : Hy Vars} (rp : Reads p x) :
    Reads (belt p) (Layout.belt x) := by
  refine .mul (.real _) (.sum fun i _ => ?_)
  have ht := rp.fst.apply i
  have hr : Reads (R i) (book.R i) := .real _
  have hg := Reads.real book.g
  have hi := Reads.real (book.ip i)
  have rpos := hr.shadow_const.pos (book_good.R_pos i)
  have gpos := hg.shadow_const.pos book_good.g_pos
  have ipos := hi.shadow_const.pos (book_good.ip_pos i)
  have pos : 0 < width p i := div_pos (K.sqrt_pos.mpr (variance_pos _ rpos gpos)) ipos
  have dn : ((p.T i)^2 + (R i)^2)^2 ≠ 0 := by positivity
  have hd := ((ht.pow 2).add (hr.pow 2)).pow 2
  exact .div
    (.div (((Reads.ofNat 2).mul (.real _)).mul (ht.neg.pow 3)) hd dn)
    (.div (.sqrt (.div
      (((((Reads.ofNat 2).mul ht).pow 2).mul (hr.pow 2) |>.mul hg).add
      ((((hr.pow 2).sub (ht.pow 2)).pow 2).div hg gpos.ne'))
      hd dn)) hi ipos.ne')
    pos.ne'

lemma belt_step {p : Pose} {k : K} {w : Vars}
    (hp : Shadows p start) (dp : Shadows (k • (p-base)) w) :
    Shadows (k * belt p) (Layout.angle w) := by
  obtain ⟨x, rx⟩ := exists_reads p
  obtain ⟨m, rm⟩ := exists_reads k
  have s := secant Layout.cd_belt (base_shadow read_base) (hp rx)
    (k := m) (dp (rm.smul (rx.sub read_base)))
  simp only [Layout.start_belt, sub_zero] at s
  exact (rm.mul (read_belt rx)).shadows s

/-! ## Two scales -/

omit [Book] in
lemma pair_flip (t r : K) : pair t (-r) = pair t r := by rw [pair, neg_sq]; rfl

lemma level_eq (p : Pose) :
    level p = ∑ i, mass i * pair (-p.T i) (R i) := by
  rw [level, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [beta, energy, pair_flip]
  ring

def span : K := haze ^ 2

/-- Elementary scale hypotheses. -/
structure Scales : Prop where
  lp : 1 < logPlume
  haze_pos : 0 < haze
  haze_price : ExactPrice 0 haze
  haze_shadow : Shadows haze 0
  tiny : Shadows (span⁻¹ * (logPlume⁻¹ * K.sqrt logPlume)) 0
  plume_small : High 0 plume

lemma level_limit (facts : Scales) (p : Pose) (hp : p.Valid) :
    Shadows (level p) (book.factor * (book.level + book.total * (Real.log 2 - 1))) := by
  rw [level_eq, Pattern.level, Pattern.total, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Shadows.sum fun i _ => ?_
  rw [←mul_add, ←mul_assoc]
  refine (read_mass i).shadow_const.mul ?_
  have ht := (facts.haze_shadow.of_abs_le (hp.time i)).add (Shadows.real (book.T i))
  rw [zero_add, sub_add_cancel] at ht
  have hr : Shadows (R i) (book.R i) := .real _
  have hv := ht.neg.pow 2
  have hd := hv.add (hr.pow 2)
  have hn : (-book.T i)^2 + (book.R i)^2 ≠ 0 := by
    have := book_good.R_pos i
    positivity
  exact (((hd.log hn).neg.div (.ofNat 2) (by norm_num)).add (hv.div hd hn)).add
    (((Shadows.ofNat 2).log (by norm_num)).sub .one)

namespace Scales

variable (facts : Scales)
include facts

section
omit [Book]

lemma log_pos : 0 < logPlume := one_pos.trans facts.lp

lemma span_pos : 0 < span := pow_pos facts.haze_pos _

lemma span_zero : Shadows span 0 := by
  simpa using! facts.haze_shadow.pow 2

lemma span_inv : Price 0 span⁻¹ := by
  simpa only [mul_zero, neg_zero] using! (facts.haze_price.pow 2).inv.price

end

lemma rate_small {fee : Fees} (h : FeeOK fee) :
    Shadows (span⁻¹ • rates fee) 0 := by
  have hu := inv_pos.mpr facts.span_pos
  have hv := inv_pos.mpr facts.log_pos
  have g : 1 ≤ K.sqrt logPlume := (K.sqrt_one).symm.le.trans (K.sqrt_mono facts.lp.le)
  have step {x : K} (hx : |x| ≤ K.sqrt logPlume) :
      Shadows (span⁻¹ * (logPlume⁻¹ * x)) 0 := by
    refine facts.tiny.of_abs_le ?_
    rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hv.le) hu.le
  refine shadows_prod_iff.mpr ⟨?_, .pi fun e => .pi fun g => step (h e g)⟩
  simpa only [mul_one] using! step (abs_one.le.trans g)

lemma rate_zero {fee : Fees} (h : FeeOK fee) :
    Shadows (rates fee) 0 := by
  simpa only [smul_zero, smul_inv_smul₀ facts.span_pos.ne'] using facts.span_zero.smul (facts.rate_small h)

end Scales

def put (w : Pose) := base + span • w

def Core (p : Pose) : Prop := ∃ w, Limited w ∧ p = put w

lemma core_put {w : Pose} (hw : Limited w) : Core (put w) :=
  ⟨_, hw, rfl⟩

namespace Core

variable {p : Pose}

lemma shadow (hp : Core p) (facts : Scales) : Shadows p start := by
  obtain ⟨w, ⟨_, hw⟩, rfl⟩ := hp
  simpa only [zero_smul, add_zero] using! base_shadow.add (facts.span_zero.smul hw)

lemma closed (hp : Core p) (facts : Scales) (q : Pose) (h : High 0 (q-p)) : Core q := by
  obtain ⟨w, hw, rfl⟩ := hp
  have h' := facts.span_inv.smul_high h
  rw [add_zero] at h'
  refine ⟨_, hw.add h'.shadows.limited, ?_⟩
  rw [put, smul_add, smul_inv_smul₀ facts.span_pos.ne', ← add_assoc]
  exact (add_sub_cancel ..).symm

lemma valid (hp : Core p) (facts : Scales) : p.Valid := by
  have hb (i : Chamber) := (hp.shadow facts).snd.apply i
  have pos i : 0 < start.2 i := div_pos (book_good.lock_pos _) (mul_pos (by norm_num) (book_good.m_pos _))
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨w, ⟨_, hw⟩, rfl⟩ := hp
    have h := (facts.haze_shadow.mul (hw.fst.apply i)).abs.lt .one (by simp)
    change |K.real _ + haze^2 * w.1 i - _| ≤ _
    rw [add_sub_cancel_left, sq, mul_assoc, abs_mul, abs_of_pos facts.haze_pos]
    exact mul_le_of_le_one_right facts.haze_pos.le h.le
  · have s : Shadows (0.95 : K) 0.95 := by
      convert Shadows.real 0.95; norm_num [map_ofNat]
    exact ((s.mul (base_shadow.snd.apply i)).lt (hb i) (by have := pos i; linarith)).le
  · have s : Shadows (1.05 : K) 1.05 := by
      convert Shadows.real 1.05; norm_num [map_ofNat]
    exact ((hb i).lt (s.mul (base_shadow.snd.apply i)) (by have := pos i; linarith)).le

end Core

variable {row : Pose → Pose} {slope : Pose → K}

/-- Secant comparison at pose-window scale. -/
lemma start_step (facts : Scales) (cross : Crossing row slope)
    {w : Pose} {z : Vars} (hw : Shadows w z) :
    Shadows (span⁻¹ • row (put w)) (force z) ∧
    Shadows (span⁻¹ * (plume * slope (put w) - plume * K.sqrt plume)) (Layout.angle z) := by
  have hp := core_put hw.limited
  have s := hp.shadow facts
  have v := hp.valid facts
  have dp : Shadows (span⁻¹ • (put w-base)) z := by
    rwa [put, add_sub_cancel_left, inv_smul_smul₀ facts.span_pos.ne']
  constructor
  · obtain ⟨fee, h, g⟩ := cross.approx
    have e := seen facts.log_pos.ne' s (facts.rate_zero h) (g _ v)
    have step := seen_base.sec e (facts.span_inv.mono (by norm_num)) dp
      (by rw [sub_zero]; exact facts.rate_small h)
    rwa [sub_zero] at step
  · have old := belt_step s dp
    have along := cross.beltway _ v
    rw [div_eq_inv_mul] at along
    change Shadows (span⁻¹ * _) 0 at along
    have sm := facts.plume_small
    have hi := facts.span_inv.mul_high (sm.mul_price sm.shadows.sqrt.price)
    rw [add_zero, add_zero] at hi
    have st := (along.add old).sub hi.shadows
    rwa [zero_add, sub_zero, ←mul_add, sub_add_cancel, ←mul_sub] at st

/-- Secant comparison at power scale. -/
lemma small_step (facts : Scales) (cross : Crossing row slope)
    {p w : Pose} {z : Vars} (hp : Core p) (hw : Shadows w z) :
    Shadows ((mon 0.08)⁻¹ • (row (p + mon 0.08 • w) - row p)) (force z) := by
  obtain ⟨fee, h, g⟩ := cross.approx
  have seen_core (q : Pose) (hq : Core q) :=
    seen facts.log_pos.ne' (hq.shadow facts) (facts.rate_zero h) (g _ (hq.valid facts))
  have hm := ExactPrice.mon 0.08
  have pk : Price (-0.1) (mon 0.08)⁻¹ := hm.inv.price.mono (by norm_num)
  have hq : Core (p + mon 0.08 • w) :=
    hp.closed facts _ (by rw [add_sub_cancel_left]; exact (hm.price.smul hw.price).high (by norm_num))
  exact (seen_core _ hp).sec (seen_core _ hq) pk
    (by rwa [add_sub_cancel_left, inv_smul_smul₀ (mon_pos _).ne'])
    (by rw [sub_self, smul_zero]; exact .zero)

end Window
end

/-! # Cube crossing in symbolic calculus -/

section
namespace Window

open Ultra ZoomCalc Wave Filter
open Wave.Mem (plume)
open scoped Topology FastInstances FastInstances.Normed

section Cubical

variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A R]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]

lemma closure_lift {X : Type} [TopologicalSpace X] {g : X → R} (cg : Continuous g)
    {x : Hy X} {a : A} (rx : Reads a (g x))
    {U : Hy (Set X)} (hx : Ev (x ∈ closure U)) :
    ∃ y : Hy X, Reads a (g y) ∧ Ev (y ∈ U) := by
  obtain ⟨ε, hp, hf⟩ := Render.exists_pos_flat
  have h : Ev (∃ y ∈ U, ‖g y - g x‖ ≤ ε) := by
    filter_upwards [hx, hp] with i hx hp
    obtain ⟨y, h, hy⟩ := mem_closure_iff_nhds.mp hx _
      ((cg.tendsto x) (Metric.ball_mem_nhds (g x) hp))
    exact ⟨y, hy, by rw [←dist_eq_norm]; exact (Metric.mem_ball.mp h).le⟩
  obtain ⟨y, hy⟩ := ev_exists.mp h
  exact ⟨y, rx.of_flat_norm (hf.of_bound (.of_le (.of_forall (norm_nonneg _)) hy.right)), hy.left⟩

/-- A map with nonsingular linear shadow hits zero. No continuity of a
chosen representative required: for cube separation we use arbitrary
sign tests. -/
lemma hits_zero [ShadowReps A R] {F : A → A}
    (lift : LiftsOn F {x | Limited x}) (L : R ≃ₗ[ℝ] R)
    (sh : ∀ (a : A) y, Shadows a y → Shadows (F a) (L y)) :
    ∃ a, Limited a ∧ F a = 0 := by
  obtain ⟨f, hf⟩ := lift
  let V := Cart.Index A → ℝ
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  let C : R ≃ₗ[ℝ] V := RepsCart.coord (A:=A)
  let c : V := fun _ => 1/2
  let g (x : V) := L.symm (C.symm (x-c))
  have cg : Continuous g := L.symm.continuous_of_finiteDimensional.comp
    (C.symm.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  let cube : Set V := Set.Icc 0 1
  have rd (x : Hy V) (hx : Ev (x ∈ cube)) :
      ∃ z : V, Tendsto @x uf (𝓝 z) ∧ ∃ a : A, Reads a (g x) ∧ Shadows a (g z) := by
    have hc : IsCompact cube := isCompact_Icc
    obtain ⟨z, _, hz⟩ := hc.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)
    have tg := (cg.tendsto z).comp (show Tendsto @x uf (𝓝 z) from hz)
    have h := tg.norm.eventually (gt_mem_nhds (lt_add_one _))
    have m : Moderate ‖g x‖ := (Moderate.const _).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (h.mono fun _ => le_of_lt))
    obtain ⟨a, r⟩ := m.exists_norm_value (A:=A)
    exact ⟨z, hz, a, r, r.shadows tg⟩
  let out [UIdx] (x : V) := C (f (g x))
  have good : Ev (∀ x ∈ cube, ∀ i, |out x i - (x i - 1/2)| < 1/2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => eventually_all.mpr fun i => ?_
    obtain ⟨z, hz, a, r, s⟩ := rd x hx
    have h := sh _ _ s (hf s.limited r)
    have u := tendsto_pi_nhds.mp
      ((C.continuous_of_finiteDimensional.tendsto _).comp h) i
    change Tendsto _ _ (𝓝 (C (L (g z)) i)) at u
    rw [show C (L (g z)) = z-c by simp [g]] at u
    have v := (u.sub ((tendsto_pi_nhds.mp hz i).sub_const (1/2))).abs
    exact v.eventually (gt_mem_nhds (by change |z i - 1/2 - _| < _; rw [sub_self]; norm_num))
  let lo [UIdx] (i : Cart.Index A) := {x | out x i ≤ 0}
  let hi [UIdx] (i : Cart.Index A) := {x | 0 ≤ out x i}
  have h : Ev (∃ x ∈ cube, ∀ i, x ∈ closure (lo i) ∧ x ∈ closure (hi i)) := by
    filter_upwards [good] with j hj
    refine Cubical.crossing lo hi (fun i x hx e => ?_) (fun i x hx e => ?_)
      (fun i x _ => le_total (out x i) 0)
    · change out x i ≤ 0
      linarith only [e, (abs_lt.mp (hj x hx i)).2]
    · change 0 ≤ out x i
      linarith only [e, (abs_lt.mp (hj x hx i)).1]
  obtain ⟨x, hx⟩ := ev_exists.mp h
  obtain ⟨_, _, a, r, s⟩ := rd x hx.left
  refine ⟨a, s.limited, Cart.coord.injective ?_⟩
  rw [map_zero]
  funext i
  obtain ⟨_, rl, hl⟩ := closure_lift cg r (hx.right.all i).left
  obtain ⟨_, rh, hh⟩ := closure_lift cg r (hx.right.all i).right
  exact le_antisymm
    ((RepsCart.reads_iff.mp (hf s.limited rl) i).le .zero hl)
    ((RepsCart.reads_iff.mp (hf s.limited rh) i).nonneg hh)

lemma exact_of_shadow [ShadowReps A R] [ShadowPrice A R]
    (L : A →ₗ[K] A)
    (h : ∀ a y, Shadows a y → y ≠ 0 → ExactPrice 0 (L a))
    (a : A) (ha : a ≠ 0) : ∃ p, ExactPrice p a ∧ ExactPrice p (L a) := by
  obtain ⟨x, rx⟩ := exists_reads a
  obtain ⟨d, rd⟩ := rx.moderate_norm.exists_value
  have d0 : d ≠ 0 := fun e => ha (rx.flat_norm_iff.mp (rd.flat_iff.mpr e))
  have de := rd.ev_pos (lt_of_le_of_ne (rd.nonneg (.of_forall (norm_nonneg _))) (Ne.symm d0))
  have r := (rd.inv d0).smul rx
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have s : Ev (‖x‖⁻¹ • x ∈ Metric.sphere (0:R) 1) := de.mono fun hd => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  obtain ⟨y, hy, sh⟩ := r.exists_shadow_mem (isCompact_sphere ..) s
  have yn : y ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨p, hp⟩ := exists_exact d0
  refine ⟨p, ?_, ?_⟩
  · simpa only [smul_inv_smul₀ d0, add_zero] using hp.smul (sh.exactPrice yn)
  · simpa only [map_smul, smul_inv_smul₀ d0, add_zero] using hp.smul (h _ _ sh yn)

end Cubical

/-! ## Border manipulation -/

variable [Request] [Design] [Book]

open Layout (Vars resp angle)

abbrev Space (F : Type) := (Chamber → F) × (Chamber → F)

def stitch {F : Type} (v : Space F) (b : F) : Space F :=
  (Function.update v.1 0 b, v.2)

lemma stitch_zero {F : Type} [Zero F] {v : Space F} {b : F} (h : stitch v b = 0) :
    (∀ i : Chamber, i ≠ 0 → v.1 i = 0) ∧ v.2 = 0 ∧ b = 0 := by
  have he (i : Chamber) : Function.update v.1 0 b i = 0 :=
    congrArg (fun p : Space F => p.1 i) h
  exact ⟨fun i hi => by simpa only [Function.update_of_ne hi] using he i,
    congrArg Prod.snd h, by simpa using he 0⟩

def stitchL {F : Type} [Field F] (v : Space F →ₗ[F] Space F)
    (b : Space F →ₗ[F] F) : Space F →ₗ[F] Space F where
  toFun x := stitch (v x) (b x)
  map_add' x y := by
    rw [map_add, map_add]
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases h : i = 0 <;> simp [stitch, h]
  map_smul' a x := by
    rw [map_smul, map_smul]
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases h : i = 0 <;> simp [stitch, h]

def mkForce : Vars →ₗ[ℝ] Vars :=
  (LinearMap.pi (fun i => (resp 1 0 i).toLinearMap)).prod
    (LinearMap.pi (fun i => (resp 0 1 i).toLinearMap))

def gate : Vars ≃ₗ[ℝ] Vars := .ofInjectiveEndo
  (stitchL mkForce angle.toLinearMap)
  (by
    refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
    obtain ⟨ht, hd, hb⟩ := stitch_zero (show stitch (force x) (angle x) = 0 from h)
    exact Layout.rank x ht (congrFun hd) (.inl hb))

variable [Block]

lemma stitch_shadows {v : Pose} {b : K} {w : Vars} {c : ℝ}
    (hv : Shadows v w) (hb : Shadows b c) :
    Shadows (stitch v b) (stitch w c) := by
  refine .pair (.pi fun i => ?_) hv.snd
  by_cases h : i = 0
  · rwa [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact hv.fst.apply _

lemma stitch_lift {v : Pose → Pose} {b : Pose → K} {U : Set Pose}
    (hv : LiftsOn v U) (hb : LiftsOn b U) :
    LiftsOn (fun x => stitch (v x) (b x)) U := by
  refine .pair (.pi fun i => ?_) hv.snd
  by_cases h : i = 0
  · simpa only [h, Function.update_self] using hb
  · simpa only [Function.update_of_ne h] using hv.fst.apply i

variable {row : Pose → Pose} {slope : Pose → K} (facts : Scales) (cross : Crossing row slope)
include facts cross

lemma zero_rows : ∃ p, Core p ∧ slope p = K.sqrt plume ∧ row p = 0 := by
  let U := {x : Pose | Limited x}
  let F (x : Pose) := stitch (span⁻¹ • row (put x))
    (span⁻¹ * (plume * slope (put x) - plume * K.sqrt plume))
  have put_lift : LiftsOn put U := .add (.const _) (.smul (.const _) .id)
  have valid : Set.MapsTo put U {p | p.Valid} := fun _ h => (core_put h).valid facts
  have lift : LiftsOn F U :=
    stitch_lift (.smul (.const _) (cross.lift_row.comp put_lift valid))
      (.mul (.const _) (.sub (.mul (.const _) (cross.lift_slope.comp put_lift valid)) (.const _)))
  obtain ⟨x, hx, h⟩ := hits_zero lift gate fun _ _ s =>
    let ⟨a, b⟩ := start_step facts cross s
    stitch_shadows a b
  obtain ⟨ht, hd, hb⟩ := stitch_zero h
  have ne := inv_ne_zero facts.span_pos.ne'
  refine ⟨_, core_put hx, mul_left_cancel₀ Mem.plume_pos.ne'
    (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left ne)), Prod.ext ?_ ?_⟩
  · have hv : (put x).Valid := valid hx
    have nz (i : Chamber) (hi : i ≠ 0) : (row (put x)).1 i = 0 :=
      (mul_eq_zero.mp (ht i hi)).resolve_left ne
    funext i
    by_cases hi : i = 0
    · have hs := cross.sum _ hv
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun j _ => nz j)] at hs
      subst i; exact hs
    · exact nz i hi
  · exact (smul_eq_zero.mp hd).resolve_left ne

/-! ## Secants give the bordered rank -/

omit cross in
lemma core_disc {p : Pose} (hp : Core p) : ∀ q ∈ disc 0.01 p, Core q :=
  fun q hq => hp.closed facts q ((mem_disc.mp hq).mono (by norm_num))

variable [ArcTheory]

lemma hol {p : Pose} (hp : Core p) : Hol row (disc 0.01 p) :=
  hol_of_line fun _ hq => cross.arc
    (fun _ hs => ((core_disc facts hp _ hq).closed facts _ hs).valid facts)

lemma deriv_limit {p : Pose} (hp : Core p) {w : Pose} {y : Vars} (hw : Shadows w y) :
    Shadows (difZ row p w) (force y) := by
  have d := hol facts cross hp
  have atp : HolAt row p := ⟨_, d⟩
  have m := ExactPrice.mon 0.08
  have step : Price 0.08 (p + mon 0.08 • w - p) := by
    simpa only [add_sub_cancel_left, add_zero] using m.price.smul hw.price
  have h := d.price_sub_difZ_disc (fun _ hq => cross.price _ ((core_disc facts hp _ hq).valid facts))
    (mem_disc.mpr (step.high (by norm_num))) step
  have u := m.inv.price.smul h
  rw [add_sub_cancel_left, atp.difZ_dir_smul, smul_sub, inv_smul_smul₀ m.ne_zero] at u
  have g := (small_step facts cross hp hw).sub (u.high (by norm_num)).shadows
  rwa [sub_sub_cancel, sub_zero] at g

lemma lock_rank {p : Pose} (hp : Core p) : Rank row p := by
  have atp : HolAt row p := ⟨_, hol facts cross hp⟩
  let B : Pose →ₗ[K] Pose := stitchL atp.difZLinear
    ((LinearMap.proj 0).comp (LinearMap.fst ..))
  have exactB := exact_of_shadow B fun w y hw ny =>
    (stitch_shadows (deriv_limit facts cross hp hw) (hw.fst.apply 0)).exactPrice fun e =>
      let ⟨ht, hd, hb⟩ := stitch_zero e
      ny (Layout.rank y ht (congrFun hd) (.inr hb))
  constructor
  · change Function.Surjective B
    apply LinearMap.surjective_of_injective
    refine (injective_iff_map_eq_zero B).mpr fun w hw => ?_
    by_contra ne
    obtain ⟨_, _, he⟩ := exactB w ne
    exact he.ne_zero hw
  · intro q w hw
    by_cases h : w = 0
    · rw [h]; exact .zero
    obtain ⟨_, pa, pb⟩ := exactB w h
    exact pa.price.mono (hw.le pb.low)

omit cross in
lemma tuning : CrossingTheory where
  level_limit := level_limit facts
  tune h := by
    obtain ⟨p, hp, tune, zero⟩ := zero_rows facts h
    exact ⟨p, {
      valid := hp.valid facts
      inside := fun s hs => (hp.closed facts s hs).valid facts
      tune := tune
      zero := zero
      lock := (hp.shadow facts).snd.apply
      rank := lock_rank facts h hp
    }⟩

end Window
end

section
namespace Window

open ZoomCalc Wave Pose
open Wave.Mem (halo slip)
variable [Request] [Design] [Block]

/-! ## Scale check -/

omit [Block] in
lemma pos : 0 < 1 - a₀ := by
  have h : 0 < c 1 := c_pos (by decide)
  have g : c 1 < c 20 :=
    (Slot.lt_step _).trans_le (c_step (by decide) (by decide) (by decide))
  have H : (1 : ℝ) < c 20 := by exact_mod_cast (Nat.succ_le_of_lt h).trans_lt g
  exact sub_pos.mpr ((div_lt_one (one_pos.trans H)).mpr H)

lemma make_scales
    (log_eq : logPlume = K.real (1-a₀) * K.logSize)
    (hp : 0 < haze) (hq : ExactPrice 0 haze)
    (pow : haze ^ 1024 = slip)
    (hs : ∀ x : ℝ, 0 < x → haze < K.real x) : Scales := by
  have k := (Shadows.real (1-a₀)).pos pos
  have hl : 1 < logPlume := by
    rw [log_eq, mul_comm, ←div_lt_iff₀ k]
    simpa using K.real_lt_logSize (1/(1-a₀))
  have zero : Shadows haze 0 := shadows_zero_iff.mpr fun ε h => by simpa only [abs_of_pos hp] using hs ε h
  refine ⟨hl, hp, hq, zero, ?_, Mem.plume_price.price.high pos⟩
  have bound : haze⁻¹ ^ 6 ≤ K.logSize := by
    have b₁ : slip⁻¹ < halo := by simpa using Mem.slip_small 1
    have b₂ : halo < K.logSize.log := by simpa using Mem.halo_small 1
    have b₃ : K.logSize.log < K.logSize := by simpa using Mem.log_small K.real_lt_logSize 1
    apply le_trans _ ((b₁.trans (b₂.trans b₃)).le)
    rw [←pow, ←inv_pow]
    exact pow_le_pow_right₀
      ((one_lt_inv₀ hp).mpr (zero.lt .one zero_lt_one)).le (by decide)
  let x := span⁻¹ * (logPlume⁻¹ * K.sqrt logPlume)
  have lp := one_pos.trans hl
  have e : x^2 = (haze ^ 2 / K.real (1-a₀)) * (haze⁻¹ ^ 6 / K.logSize) := by
    rw [show x = (haze^2)⁻¹ * (logPlume⁻¹ * K.sqrt logPlume) from rfl,
      mul_pow, mul_pow, K.sq_sqrt lp.le, log_eq]
    have := K.logSize_pos
    field_simp
  have top := (zero.pow 2).div (Shadows.real _) pos.ne'
  rw [zero_pow (by decide), zero_div] at top
  have sq := Shadows.zero.squeeze top (sq_nonneg x) (by
    rw [e]
    exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) k.le)
      ((div_le_one K.logSize_pos).mpr bound))
  have t := sq.sqrt
  rw [K.sqrt_sq_eq_abs, Real.sqrt_zero] at t
  exact t.of_abs_le le_rfl

open PoseTheory

public theorem crossing [Book] [Loom] [PoseTheory] [ArcTheory] : CrossingTheory :=
  tuning (make_scales logPlume_eq haze_pos haze_price haze_pow haze_small)

end Window
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Primary.Window.crossing

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
