module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.Plane
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice

/-!
# Hyperbolic estimates

* Preliminaries, including the expanding label H
* Stable fibers
* Unstable arcs and distortion
* Holonomy estimate and cost comparison
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false

noncomputable section
open scoped StableAttractors.Price StableAttractors.VPrice

open Set
local notation "J" => Icc (0:ℝ) 1

/-! ## Preliminaries on the drives on the plane.

`Fitted` = basic trapping and hyperbolicity.
`Reference` = plus lattice equivariance and regularity bounds.
-/

@[expose] public section

lemma beta_gt : 1 < beta := by price only [beta_bounds]
lemma beta_pos : 0 < beta := zero_lt_one.trans beta_gt
lemma r_lt_one : r < 1 := by price only [r_lt]

variable {τ : Trap} {p : Pt} {s : Turn Pt} {d : Drive Pt} {C : ℝ}

lemma Trap.Inside.mem (h : τ.Inside p) : p ∈ τ.S :=
  h (Metric.mem_closedBall_self τ.pos.le)

lemma Fits.mem (h : Fits τ s) : MapsTo s.go τ.S τ.S :=
  fun _ hp => (h.maps _ hp).mem

lemma Fits.cont (h : Fits τ s) : ContinuousOn s.go τ.S :=
  fun p hp => (h.diff p hp).continuousAt.continuousWithinAt

def Fitted (τ : Trap) (d : Drive Pt) : Prop :=
  ∀ n, Fits τ (d n)

lemma Fitted.drop (h : Fitted τ d) (p : ℕ) : Fitted τ (d.drop p) :=
  fun _ => h _

lemma Fitted.mem (h : Fitted τ d) (n : ℕ) : MapsTo (d.orbit n) τ.S τ.S := by
  induction n with
  | zero => exact fun _ => id
  | succ n ih => exact (h n).mem.comp ih

lemma Fitted.cont (h : Fitted τ d) (n : ℕ) : ContinuousOn (d.orbit n) τ.S := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih => exact (h n).cont.comp ih (h.mem n)

structure Reference (τ : Trap) (d : Drive Pt) (C : ℝ) : Prop where
  one : 1 ≤ C
  turn : ∀ n, ModelTurn τ (d n) C

lemma Reference.fitted (h : Reference τ d C) : Fitted τ d :=
  fun n => (h.turn n).toFits

lemma Reference.drop (h : Reference τ d C) (p : ℕ) :
    Reference τ (d.drop p) C :=
  ⟨h.one, fun _ => h.turn _⟩

lemma drop_add (d : Drive Pt) (p q : ℕ) :
    d.drop (p + q) = (d.drop p).drop q :=
  funext (fun n => congrArg d (Nat.add_assoc p q n))

lemma Reference.total_bound (h : Reference τ d C) (hp : p ∈ τ.S) (n : ℕ) :
    |d.total n p| ≤ C * (n : ℝ) := by
  induction n with
  | zero => rw [Drive.total_zero]; simp
  | succ n ih =>
    rw [Drive.total_succ, Drive.tick]
    price only [ih, (h.turn n).cost_bound _ (h.fitted.mem n hp)]

/-! Equivariance with the lattice action. -/

def moved : ℕ → Pt → Pt
  | 0 => id
  | n+1 => fun q => A (moved n q)

lemma Lattice.moved {q : Pt} (h : Lattice q) (n : ℕ) : Lattice (moved n q) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.image

lemma moved_x (n : ℕ) (q : Pt) : (moved n q).1 = beta ^ n * q.1 := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih => rw [pow_succ', mul_assoc, ← ih]; rfl

lemma Reference.orbit_shift (h : Reference τ d C) (hp : p ∈ τ.S)
    {q : Pt} (hq : Lattice q) (n : ℕ) :
    d.orbit n (p + q) = d.orbit n p + moved n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Drive.orbit_succ, ih]
    exact ((h.turn n).translate _ (h.fitted.mem n hp) _ (hq.moved n)).1

lemma Reference.total_shift (h : Reference τ d C) (hp : p ∈ τ.S)
    {q : Pt} (hq : Lattice q) (n : ℕ) :
    d.total n (p + q) = d.total n p :=
  Finset.sum_congr rfl fun k _ => by
    rw [Drive.tick, h.orbit_shift hp hq]
    exact ((h.turn k).translate _ (h.fitted.mem k hp) _ (hq.moved k)).2

end

/-! ### Horizontal label

Every fitted drive has a continuous horizontal *label* on the trap,
uniformly close to the first coordinate and taking the dynamics to
exact multiplication by beta.
-/
public section
open Filter Topology

private def approx (d : Drive Pt) (n : ℕ) (p : Pt) : ℝ :=
  r ^ n * (d.orbit n p).1

/-- The expanding label. Think: the quotient by stable leaves (locally). -/
def H (d : Drive Pt) (p : Pt) : ℝ :=
  limUnder atTop fun n => approx d n p

namespace Fitted

variable {τ : Trap} {d : Drive Pt} (h : Fitted τ d) {p : Pt}
include h

private lemma stepBound (hp : p ∈ τ.S) (n : ℕ) :
    dist (approx d n p) (approx d (n+1) p) ≤ τ.δ / 200 * r ^ n := by
  rw [approx, approx, Real.dist_eq, Drive.orbit_succ, pow_succ]
  price only [(h n).horiz _ (h.mem n hp), beta_mul_r, r_pos, r_lt,
    pow_nonneg r_pos.le n]

private lemma approx_limit (hp : p ∈ τ.S) :
    Tendsto (fun n => approx d n p) atTop (𝓝 (H d p)) :=
  (cauchySeq_of_le_geometric _ _ r_lt_one (h.stepBound hp)).tendsto_limUnder

private lemma approx_error (hp : p ∈ τ.S) (n : ℕ) :
    dist (H d p) (approx d n p) ≤ τ.δ / 200 * r ^ n / (1 - r) := by
  rw [dist_comm]
  exact dist_le_of_le_geometric_of_tendsto _ _ r_lt_one
    (h.stepBound hp) (h.approx_limit hp) n

lemma near (hp : p ∈ τ.S) : |H d p - p.1| ≤ τ.δ / 100 := by
  have E := h.approx_error hp 0
  rw [approx, pow_zero, one_mul, Drive.orbit_zero, Real.dist_eq] at E
  price only [E, r_lt, τ.pos]

lemma continuous : ContinuousOn (H d) τ.S := by
  have lim : Tendsto (fun n : ℕ => τ.δ / 200 * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one r_pos.le r_lt_one).const_mul
        (τ.δ / 200)).div_const (1 - r)
  have unif : TendstoUniformlyOn (approx d) (H d) atTop τ.S :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
      (lim.eventually (gt_mem_nhds hε)).mono fun n hn _ hp =>
        (h.approx_error hp n).trans_lt hn
  exact unif.continuousOn (Frequently.of_forall fun n =>
    continuousOn_const.mul (h.cont n).fst)

lemma orbit (hp : p ∈ τ.S) (n : ℕ) :
    H (d.drop n) (d.orbit n p) = beta ^ n * H d p := by
  refine tendsto_nhds_unique ((h.drop n).approx_limit (h.mem n hp)) ?_
  refine (((h.approx_limit hp).comp (tendsto_add_atTop_nat n)).const_mul
    (beta ^ n)).congr fun k => ?_
  dsimp only [Function.comp, approx]
  rw [Nat.add_comm k, Drive.orbit_add, pow_add, mul_assoc,
    ← mul_assoc, ← mul_pow, beta_mul_r, one_pow, one_mul]

lemma step (hp : p ∈ τ.S) :
    H (d.drop 1) ((d 0).go p) = beta * H d p := by
  simpa only [pow_one, Drive.orbit_succ, Drive.orbit_zero] using h.orbit hp 1

end Fitted

lemma Reference.H_shift {τ : Trap} {d : Drive Pt} {C : ℝ} (h : Reference τ d C)
    {p q : Pt} (hp : p ∈ τ.S) (hq : Lattice q) :
    H d (p + q) = H d p + q.1 := by
  refine tendsto_nhds_unique (h.fitted.approx_limit (τ.translate hp hq)) ?_
  refine ((h.fitted.approx_limit hp).add_const q.1).congr fun k => ?_
  rw [approx, approx, h.orbit_shift hp hq, Prod.fst_add, moved_x, mul_add,
    ← mul_assoc, mul_comm (r ^ k) (beta ^ k), ← mul_pow, beta_mul_r, one_pow, one_mul]

end

/-! ## Stable fibers.

We start with two drives that are close with summable errors. Pairs
of nearby points with the same horizontal label remain close and the
distances between their orbits are summable, by a cone argument.
Specializing to zero errors gives contraction of local stable fibers.

Since our trap needn't be convex, we include a locality condition
for applying derivative bounds to pairs of points. We then chain
the estimate along vertical lanes.
-/

@[expose] public section

variable {τ : Trap} {p q z : Pt} {d m : Drive Pt} {error : ℕ → ℝ}

/-- Two drives compared on a common trap. -/
structure Coupled (τ : Trap) (actual model : Drive Pt) (error : ℕ → ℝ) : Prop where
  fits : Fitted τ model
  summable : Summable error
  turn : ∀ n, CloseTurn τ (actual n) (model n) (error n)

lemma Coupled.actual (h : Coupled τ d m error) : Fitted τ d :=
  fun n => (h.turn n).toFits

lemma CloseTurn.self {s : Turn Pt} (h : Fits τ s) : CloseTurn τ s s 0 where
  toFits := h
  near := fun _ _ => by rw [dist_self]; price only [τ.pos]
  jet := fun _ _ => by simp
  cost := fun _ _ => by simp

private lemma Fitted.selfCoupled (h : Fitted τ d) : Coupled τ d d (fun _ => 0) :=
  ⟨h, summable_zero, fun n => CloseTurn.self (h n)⟩

/-- Nonnegative on the vertical cone. -/
private def potential (p q : Pt) : ℝ := 2 * (|p.2 - q.2| - |p.1 - q.1|)

private structure Local (τ : Trap) (p q : Pt) : Prop where
  small : dist p q ≤ 2 * τ.δ
  path : ∃ S ⊆ τ.S, Convex ℝ S ∧ p ∈ S ∧ q ∈ S

private lemma ball_local (hz : τ.Inside z)
    (hp : dist p z ≤ τ.δ) (hq : dist q z ≤ τ.δ) : Local τ p q :=
  ⟨by price only [hp, hq, dist_triangle_right p q z],
    _, hz, convex_closedBall _ _, hp, hq⟩

private lemma Local.mem (l : Local τ p q) : p ∈ τ.S ∧ q ∈ τ.S := by
  obtain ⟨_, hs, _, hp, hq⟩ := l.path
  exact ⟨hs hp, hs hq⟩

private lemma Local.potential_bound (l : Local τ p q) : |potential p q| ≤ 1 := by
  unfold potential
  vprice +splitProd only [l.small, τ.small]

private lemma Coupled.cone (h : Coupled τ d m error) (l : Local τ p q) (n : ℕ) :
    |((d n).go p).2 - ((m n).go q).2| ≤ dist p q / 5 + min (error n) (τ.δ / 50) ∧
    dist p q + potential ((d n).go p) ((m n).go q) ≤ potential p q + 4 * error n := by
  obtain ⟨_, hs, hc, hp, hq⟩ := l.path
  have chord := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (h.fits n).diff x (hs hx)) (fun x hx => (h.fits n).slopes x (hs hx)) hq hp
  rw [A_apply] at chord
  unfold potential
  have y : |((d n).go p).2 - ((m n).go q).2| ≤ dist p q / 5 + min (error n) (τ.δ / 50) := by
    vprice only [chord, (h.turn n).near _ (hs hp), r_pos, r_lt]
  have x : 10 * |p.1 - q.1| - dist p q / 10 - error n ≤
      |((d n).go p).1 - ((m n).go q).1| := by
    vprice only [chord, (h.turn n).near _ (hs hp), beta_bounds]
  vprice +splitProd only [x, y]

private lemma Coupled.locality (h : Coupled τ d m error) (l : Local τ p q)
    (eq : H d p = H m q) (n : ℕ) : Local τ (d.orbit n p) (m.orbit n q) := by
  induction n with
  | zero => exact l
  | succ n ih =>
    refine ball_local ((h.fits n).maps _ ih.mem.2) ?_ ?_
    · rw [← Drive.orbit_succ]
      -- Horizontal closeness follows first, from labels.
      have dx : |(d.orbit (n+1) p).1 - (m.orbit (n+1) q).1| ≤ τ.δ / 50 := by
        have a := (h.actual.drop (n+1)).near (h.actual.mem (n+1) l.mem.1)
        have b := (h.fits.drop (n+1)).near (h.fits.mem (n+1) l.mem.2)
        rw [h.actual.orbit l.mem.1, eq] at a
        rw [h.fits.orbit l.mem.2] at b
        price only [a, b]
      have dy := (h.cone ih n).1
      rw [← Drive.orbit_succ, ← Drive.orbit_succ] at dy
      vprice +splitProd only [dx, dy, ih.small]
    · rw [← Drive.orbit_succ, dist_self]
      exact τ.pos.le

def budget (C : ℝ) (error : ℕ → ℝ) : ℝ :=
  2 * C + (1 + 4 * C) * (∑' i, error i)

/-- Summability for shadowing orbits, phrased in terms of the recurrence
used for both cost and log expansion. -/
lemma Coupled.accumulate (h : Coupled τ d m error) {C : ℝ} (hC : 1 ≤ C)
    (hz : τ.Inside z) (hp : dist p z ≤ τ.δ) (hq : dist q z ≤ τ.δ)
    (eq : H d p = H m q) (g : ℕ → ℝ)
    (step : ∀ n, g (n+1) ≤ g n + error n + C * dist (d.orbit n p) (m.orbit n q))
    (n : ℕ) : g n ≤ g 0 + budget C error := by
  have hl := h.locality (ball_local hz hp hq) eq
  let V (n : ℕ) := potential (d.orbit n p) (m.orbit n q)
  have sum : g n + C * V n ≤
      g 0 + C * V 0 + (1 + 4 * C) * (∑ i ∈ Finset.range n, error i) := by
    induction n with
    | zero => rw [Finset.sum_range_zero, mul_zero, add_zero]
    | succ n ih =>
      have cone : dist (d.orbit n p) (m.orbit n q) + V (n+1) ≤ V n + 4 * error n :=
        (h.cone (hl n) n).2
      rw [Finset.sum_range_succ]
      price only [ih, step n, cone, hC]
  have le := h.summable.sum_le_tsum (Finset.range n)
    (fun i _ => dist_nonneg.trans (le_min_iff.mp ((h.turn i).near _ hz.mem)).1)
  unfold budget
  price only [hC, sum, le, show |V n| ≤ 1 from (hl n).potential_bound,
    show |V 0| ≤ 1 from (hl 0).potential_bound]

lemma Coupled.total (h : Coupled τ d m error) {C : ℝ} (ref : Reference τ m C)
    (hz : τ.Inside z) (hp : dist p z ≤ τ.δ) (hq : dist q z ≤ τ.δ)
    (eq : H d p = H m q) (n : ℕ) :
    |d.total n p - m.total n q| ≤ budget C error := by
  refine le_trans (h.accumulate ref.one hz hp hq eq (fun k => |d.total k p - m.total k q|) ?_ n)
    (by simp only [Drive.total_zero, sub_zero, abs_zero, zero_add, le_refl])
  intro k
  rw [Drive.total_succ, Drive.total_succ, Drive.tick, Drive.tick]
  have a := h.actual.mem k (hz hp)
  have b := h.fits.mem k (hz hq)
  price only [(h.turn k).cost _ a, (ref.turn k).cost_lip _ a _ b]

/-! ### Exact fibers -/

private lemma nonneg_of_decrease (V : ℕ → ℝ) (b : ∀ n, |V n| ≤ 1)
    (d : ∀ n, V (n+1) ≤ V n * (3/2)) (n : ℕ) : 0 ≤ V n := by
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / -V n) (show (1:ℝ) < 3/2 by price only)
  have iter : V (n+k) ≤ V n * (3/2) ^ k := by
    clear hk
    induction k with
    | zero => rw [pow_zero, mul_one, Nat.add_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      price only [ih, d (n+k)]
  rw [div_lt_iff₀ (neg_pos.mpr h)] at hk
  price! only [hk, b (n+k), iter]

private lemma Fitted.decay (h : Fitted τ d) (l : Local τ p q)
    (eq : H d p = H d q) (n : ℕ) :
    dist (d.orbit n p) (d.orbit n q) ≤ |p.2 - q.2| * (1/2)^n := by
  have hl := h.selfCoupled.locality l eq
  have cone := fun k => h.selfCoupled.cone (hl k) k
  -- If any pair were outside the vertical cone, its negative
  -- potential would grow ever more negative.
  have nonneg : ∀ k, 0 ≤ potential (d.orbit k p) (d.orbit k q) := by
    apply nonneg_of_decrease _ (fun k => (hl k).potential_bound)
    intro k
    have aux := (cone k).2
    rw [Drive.orbit_succ, Drive.orbit_succ]
    unfold potential at aux ⊢
    vprice only [aux]
  have dist_eq (k : ℕ) :
      dist (d.orbit k p) (d.orbit k q) = |(d.orbit k p).2 - (d.orbit k q).2| := by
    unfold potential at nonneg
    vprice +splitProd only [nonneg k]
  induction n with
  | zero => rw [dist_eq, Drive.orbit_zero, Drive.orbit_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [dist_eq, Drive.orbit_succ, Drive.orbit_succ, pow_succ]
    price only [ih, (cone n).1]

lemma Fitted.dist_bound (h : Fitted τ d) (hz : τ.Inside z)
    (hp : dist p z ≤ τ.δ) (hq : dist q z ≤ τ.δ) (eq : H d p = H d q) :
    dist p q ≤ |p.2 - q.2| := by
  simpa only [Drive.orbit_zero, pow_zero, mul_one] using h.decay (ball_local hz hp hq) eq 0

private lemma Fitted.ivt (h : Fitted τ d) {a b y u : ℝ}
    (row : ∀ x ∈ Icc a b, (x,y) ∈ τ.S)
    (hu : u ∈ Icc (a + τ.δ / 100) (b - τ.δ / 100)) :
    ∃ x ∈ Icc a b, H d (x, y) = u := by
  have le : a ≤ b := by price only [hu, τ.pos]
  have c : ContinuousOn (fun x => H d (x, y)) (Icc a b) :=
    h.continuous.comp (continuousOn_id.prodMk continuousOn_const) (fun x => row x)
  refine intermediate_value_Icc le c ?_
  have l := h.near (row _ (left_mem_Icc.mpr le))
  have r := h.near (row _ (right_mem_Icc.mpr le))
  dsimp only at l r ⊢
  price only [hu, l, r]

lemma Fitted.fiber (h : Fitted τ d) (hz : τ.Inside z) {y u : ℝ}
    (hy : |y - z.2| ≤ τ.δ) (hu : |u - z.1| ≤ τ.δ / 2) :
    ∃ p, dist p z ≤ τ.δ ∧ p.2 = y ∧ H d p = u := by
  have row (x : ℝ) (hx : x ∈ Icc (z.1 - τ.δ) (z.1 + τ.δ)) : dist (x,y) z ≤ τ.δ := by
    vprice +splitProd only [hx, hy]
  obtain ⟨x,hx,eq⟩ := h.ivt (u := u) (fun x hx => hz (row x hx)) (by price only [hu])
  exact ⟨_, row x hx, rfl, eq⟩

/-- A point of the inner trap can be shadowed starting at
any nearby height. -/
lemma Fitted.shadow (h : Fitted τ d) (hz : τ.Inside z) {w : ℝ}
    (hw : |w - z.2| ≤ τ.δ / 2) :
    ∃ q, q ∈ τ.S ∧ q.2 = w ∧ ∀ n, dist (d.orbit n q) (d.orbit n z) ≤ |w - z.2| := by
  obtain ⟨q, hq, rfl, eq⟩ := h.fiber hz (y := w) (u := H d z)
    (by price only [hw]) (by price only [h.near hz.mem])
  refine ⟨q, hz hq, rfl, fun n => (h.decay ?_ eq n).trans ?_⟩
  · exact ball_local hz hq ((dist_self z).le.trans τ.pos.le)
  · exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀
      (by price only) (by price only))

/-! ### Lanes

Decay over a whole rectangle, by vertical chaining inside
a single fiber. The trap can have holes elsewhere.
-/

private lemma Fitted.chain (h : Fitted τ d) {u a b c e : ℝ}
    (rect : Icc a b ×ˢ Icc c e ⊆ τ.S)
    (hu : u ∈ Icc (a + τ.δ/100) (b - τ.δ/100))
    (hp : p ∈ Icc a b ×ˢ Icc c e) (hq : q ∈ Icc a b ×ˢ Icc c e)
    (ep : H d p = u) (eq : H d q = u) (n k : ℕ)
    (small : |p.2 - q.2| ≤ 2^k * τ.δ) :
    dist (d.orbit n p) (d.orbit n q) ≤ |p.2 - q.2| * (1/2)^n := by
  induction k generalizing p q with
  | zero =>
    apply h.decay _ (ep.trans eq.symm)
    exact ⟨by
      vprice +splitProd only [ep, eq, small, h.near (rect hp), h.near (rect hq)],
      _, rect, (convex_Icc _ _).prod (convex_Icc _ _), hp, hq⟩
  | succ k ih =>
    -- Find an intermediary point at the midpoint height.
    let y := (p.2 + q.2) / 2
    have hy : y ∈ Icc c e := by price +zeta only [hp.2, hq.2]
    have row (x : ℝ) (hx : x ∈ Icc a b) : (x, y) ∈ τ.S :=
      rect ⟨hx, hy⟩
    obtain ⟨x, hx, ex⟩ := h.ivt row hu
    have hm : (x, y) ∈ Icc a b ×ˢ Icc c e := ⟨hx, hy⟩
    have l : |p.2 - y| = |p.2 - q.2| / 2 := by price +zeta only
    have r : |y - q.2| = |p.2 - q.2| / 2 := by price +zeta only
    have s : |p.2 - q.2| / 2 ≤ 2^k * τ.δ := by
      rw [pow_succ] at small
      price only [small]
    refine (dist_triangle _ (d.orbit n (x,y)) _).trans ?_
    refine (add_le_add (ih hp hm ep ex (l.le.trans s))
      (ih hm hq ex eq (r.le.trans s))).trans ?_
    dsimp only
    rw [l, r, ← add_mul, add_halves]

lemma Fitted.lane_decay (h : Fitted τ d)
    (hp : p ∈ τ.S) (hq : q ∈ τ.S) (eq : H d p = H d q) {l r : ℝ}
    (safe : ∀ z : Pt, |z.1 - p.1| ≤ τ.δ → z.2 - p.2 ∈ Icc l r → z ∈ τ.S)
    (center : (0:ℝ) ∈ Icc l r)
    (offset : q.2 - p.2 ∈ Icc l r) (n : ℕ) :
    dist (d.orbit n p) (d.orbit n q) ≤ |p.2 - q.2| * (1/2)^n := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|p.2 - q.2| / τ.δ) one_lt_two
  have rect : Icc (p.1 - τ.δ) (p.1 + τ.δ) ×ˢ Icc (p.2 + l) (p.2 + r) ⊆ τ.S :=
    fun z hz => safe z (by price only [hz.1]) (by price only [hz.2])
  refine h.chain rect ?_ ?_ ?_ rfl eq.symm n k ((div_lt_iff₀ τ.pos).mp hk).le
  · price only [h.near hp]
  · exact ⟨by price only [τ.pos], by price only [center]⟩
  · exact ⟨by price only [h.near hp, h.near hq, eq], by price only [offset]⟩

end

/-! ## Unstable arcs.

An arc is parametrized (on the unit interval); this remembers the
distribution we push along the arc. We only restrict via positive affine
changes of parameter. For the reference drive we get bounded distortion.

Basic facts for any fitted drive:
* the derivative is in an invariant cone;
* horizontal width gives chord distance, with expansion between 1000 and 1003;
* the expanding label is strictly monotone along an arc.
-/

@[expose] public section

lemma leftJ : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
lemma rightJ : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one

/-- A parameter interval for restricting an arc. -/
structure Window where
  a : ℝ
  b : ℝ
  left : a ∈ J
  right : b ∈ J
  lt : a < b

lemma affine_deriv (a b t : ℝ) : HasDerivAt (fun x => a + b*x) b t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add a

namespace Window

def full : Window := ⟨0, 1, leftJ, rightJ, zero_lt_one⟩

variable (w : Window)

def into (t : ℝ) : ℝ := w.a + (w.b - w.a) * t

lemma full_into (t : ℝ) : full.into t = t := by simp [into, full]
lemma zero : w.into 0 = w.a := by rw [into, mul_zero, add_zero]
lemma one : w.into 1 = w.b := by rw [into, mul_one, add_sub_cancel]

lemma strict : StrictMono w.into :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr w.lt)) _

lemma middle {t : ℝ} (ht : t ∈ J) : w.into t ∈ Icc w.a w.b := by
  rw [← w.zero, ← w.one]
  exact ⟨w.strict.monotone ht.1, w.strict.monotone ht.2⟩

lemma mem {t : ℝ} (ht : t ∈ J) : w.into t ∈ J :=
  Icc_subset_Icc w.left.1 w.right.2 (w.middle ht)

def nest (v : Window) : Window :=
  ⟨w.into v.a, w.into v.b, w.mem v.left, w.mem v.right, w.strict v.lt⟩

lemma nest_into (v : Window) (t : ℝ) : (w.nest v).into t = w.into (v.into t) := by
  unfold into nest
  dsimp only [into]
  price only

lemma deriv (t : ℝ) : HasDerivAt w.into (w.b - w.a) t :=
  affine_deriv _ _ _

end Window

structure Arc (τ : Trap) where
  z : ℝ → Pt
  v : ℝ → ℝ
  s : ℝ → ℝ
  mem : ∀ {t}, t ∈ J → z t ∈ τ.S
  pos : ∀ {t}, t ∈ J → 0 < v t
  slope : ∀ {t}, t ∈ J → |s t| ≤ 1
  deriv : ∀ {t}, t ∈ J → HasDerivAt z (v t • ((1:ℝ), s t)) t

namespace Arc
variable {τ : Trap} (c : Arc τ)

/-- Horizontal coordinate. -/
abbrev x (t : ℝ) := (c.z t).1

lemma continuous : ContinuousOn c.z J :=
  fun _ ht => (c.deriv ht).continuousAt.continuousWithinAt

/-! Restricting and shifting. -/

def part (w : Window) : Arc τ where
  z t := c.z (w.into t)
  v t := (w.b - w.a) * c.v (w.into t)
  s t := c.s (w.into t)
  mem ht := c.mem (w.mem ht)
  pos ht := mul_pos (sub_pos.mpr w.lt) (c.pos (w.mem ht))
  slope ht := c.slope (w.mem ht)
  deriv ht := by
    rw [mul_smul]
    exact (c.deriv (w.mem ht)).scomp _ (w.deriv _)

def translate {p : Pt} (hp : Lattice p) : Arc τ where
  z t := c.z t + p
  v := c.v
  s := c.s
  mem ht := τ.translate (c.mem ht) hp
  pos := c.pos
  slope := c.slope
  deriv ht := by exact (c.deriv ht).add_const p

/-- A horizontal interval. -/
def line (a v y : ℝ) (hv : 0 < v) (h : ∀ t ∈ J, (a + v*t, y) ∈ τ.S) : Arc τ where
  z t := (a + v*t, y)
  v _ := v
  s _ := 0
  mem ht := h _ ht
  pos _ := hv
  slope _ := by simp
  deriv _ := by
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
    exact (affine_deriv ..).prodMk (hasDerivAt_const ..)

private lemma derivX {t : ℝ} (ht : t ∈ J) : HasDerivAt c.x (c.v t) t := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (c.deriv ht)
  change HasDerivAt c.x (c.v t * 1) t at h
  rwa [mul_one] at h

private lemma derivY {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun u => (c.z u).2) (c.v t * c.s t) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (c.deriv ht)

variable {a b : ℝ}

lemma mvt (ha : a ∈ J) (hb : b ∈ J) (le : a ≤ b) :
    ∃ t ∈ Icc a b, t ∈ J ∧ c.x b - c.x a = c.v t * (b - a) := by
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨_, left_mem_Icc.mpr le, ha, by simp⟩
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope c.x c.v lt (c.continuous.fst.mono sub)
    (fun _ ht => c.derivX (sub (Ioo_subset_Icc_self ht)))
  exact ⟨_, Ioo_subset_Icc_self ht, sub (Ioo_subset_Icc_self ht),
    ((eq_div_iff (sub_pos.mpr lt).ne').mp eq).symm⟩

lemma strict : StrictMonoOn c.x J := by
  intro a ha b hb lt
  obtain ⟨t, -, ht, eq⟩ := c.mvt ha hb lt.le
  rw [← sub_pos, eq]
  exact mul_pos (c.pos ht) (sub_pos.mpr lt)

private lemma ratio_ordered (g ψ : ℝ → ℝ)
    (h : ∀ t ∈ J, HasDerivAt g (c.v t * ψ t) t)
    (ha : a ∈ J) (hb : b ∈ J) (lt : a < b) :
    ∃ t ∈ J, g b - g a = (c.x b - c.x a) * ψ t := by
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨t,ht,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    c.x c.v lt (c.continuous.fst.mono sub)
    (fun _ ht => c.derivX (sub (Ioo_subset_Icc_self ht)))
    g (fun t => c.v t * ψ t)
    (fun _ ht => (h _ (sub ht)).continuousAt.continuousWithinAt)
    (fun _ ht => h _ (sub (Ioo_subset_Icc_self ht)))
  have tj := sub (Ioo_subset_Icc_self ht)
  refine ⟨t, tj, mul_right_cancel₀ (c.pos tj).ne' ?_⟩
  rw [eq, mul_assoc, mul_comm (c.v t)]

private lemma ratio (g ψ : ℝ → ℝ)
    (h : ∀ t ∈ J, HasDerivAt g (c.v t * ψ t) t)
    (ha : a ∈ J) (hb : b ∈ J) :
    ∃ t ∈ J, g b - g a = (c.x b - c.x a) * ψ t := by
  rcases lt_trichotomy a b with lt|rfl|gt
  · exact c.ratio_ordered g ψ h ha hb lt
  · exact ⟨_, ha, by simp⟩
  · obtain ⟨t,ht,e⟩ := c.ratio_ordered g ψ h hb ha gt
    exact ⟨_, ht, by price only [e]⟩

lemma dist_eq (ha : a ∈ J) (hb : b ∈ J) : dist (c.z a) (c.z b) = |c.x a - c.x b| := by
  obtain ⟨t,ht,e⟩ := c.ratio _ _ (fun _ h => c.derivY h) hb ha
  unfold x at *
  vprice +splitProd only [e, c.slope ht]

end Arc

/-! ### The invariant tangent cone -/

def dilation (T : Pt →L[ℝ] Pt) (s : ℝ) := (T (1, s)).1

def tilt (T : Pt →L[ℝ] Pt) (s : ℝ) := (T (1, s)).2 / dilation T s

structure ConeImage (T : Pt →L[ℝ] Pt) (s : ℝ) : Prop where
  big : dilation T s ∈ Icc 1000 1003
  slope : |tilt T s| ≤ 1
  y : (T (1, s)).2 = dilation T s * tilt T s

variable {T : Pt →L[ℝ] Pt} {s : ℝ}

lemma ConeImage.pos (h : ConeImage T s) : 0 < dilation T s := by
  price only [h.big]

lemma ConeImage.apply (h : ConeImage T s) :
    T (1, s) = dilation T s • ((1:ℝ), tilt T s) :=
  Prod.ext (show dilation T s = _ * 1 from (mul_one _).symm) h.y

lemma coneImage (ht : ‖T - A‖ ≤ 1 / 10) (hs : |s| ≤ 1) : ConeImage T s := by
  have chord : ‖T (1,s) - A (1,s)‖ ≤ 1 / 10 := by
    vprice +splitProd only [ht, hs]
  rw [A_apply] at chord
  have big : dilation T s ∈ Icc 1000 1003 := by
    unfold dilation
    vprice only [chord, beta_bounds]
  have y : |(T (1,s)).2| ≤ 1 := by
    vprice only [chord, hs, r_pos, r_lt]
  refine ⟨big, ?_, ?_⟩ <;> unfold tilt <;> price only [big, y]

namespace Arc
variable {τ : Trap} (c : Arc τ) {f : Turn Pt}

lemma cone (h : Fits τ f) {t : ℝ} (ht : t ∈ J) :
    ConeImage (fderiv ℝ f.go (c.z t)) (c.s t) :=
  coneImage (h.slopes _ (c.mem ht)) (c.slope ht)

/-- The pushforward arc. -/
def step (h : Fits τ f) : Arc τ where
  z t := f.go (c.z t)
  v t := c.v t * dilation (fderiv ℝ f.go (c.z t)) (c.s t)
  s t := tilt (fderiv ℝ f.go (c.z t)) (c.s t)
  mem ht := h.mem (c.mem ht)
  pos ht := mul_pos (c.pos ht) (c.cone h ht).pos
  slope ht := (c.cone h ht).slope
  deriv ht := by
    rw [mul_smul, ← (c.cone h ht).apply, ← map_smul]
    exact (h.diff _ (c.mem ht)).hasFDerivAt.comp_hasDerivAt _ (c.deriv ht)

/-- Expansion of every interval. -/
lemma grows (h : Fits τ f) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    |(c.step h).x a - (c.step h).x b| ∈
      Icc (1000 * |c.x a - c.x b|) (1003 * |c.x a - c.x b|) := by
  obtain ⟨t, ht, eq⟩ := c.ratio (c.step h).x
    (fun t => dilation (fderiv ℝ f.go (c.z t)) (c.s t))
    (fun _ hu => (c.step h).derivX hu) hb ha
  rw [eq, abs_mul, abs_of_pos (c.cone h ht).pos]
  price only [(c.cone h ht).big]

variable {d : Drive Pt}

def run (h : Fitted τ d) : ℕ → Arc τ
  | 0 => c
  | n+1 => (run h n).step (h n)

lemma run_z (h : Fitted τ d) (n : ℕ) (t : ℝ) : (c.run h n).z t = d.orbit n (c.z t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg _ ih

private lemma run_grows (h : Fitted τ d) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (n : ℕ) :
    1000^n * |c.x a - c.x b| ≤ |(c.run h n).x a - (c.run h n).x b| := by
  induction n with
  | zero => rw [pow_zero, one_mul, run]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by price only)).trans
      ((c.run h n).grows (h n) ha hb).1

/-- Label on the arc. -/
def label (d : Drive Pt) (t : ℝ) := H d (c.z t)

lemma label_near (h : Fitted τ d) {t : ℝ} (ht : t ∈ J) :
    |c.label d t - c.x t| ≤ τ.δ / 100 :=
  h.near (c.mem ht)

lemma run_label (h : Fitted τ d) (n : ℕ) {t : ℝ} (ht : t ∈ J) :
    (c.run h n).label (d.drop n) t = beta ^ n * c.label d t := by
  rw [label, run_z]
  exact h.orbit (c.mem ht) n

lemma label_continuous (h : Fitted τ d) : ContinuousOn (c.label d) J :=
  h.continuous.comp c.continuous (fun _ ht => c.mem ht)

lemma label_strict (h : Fitted τ d) : StrictMonoOn (c.label d) J := by
  intro a ha b hb lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |c.x b - c.x a|) (show (1:ℝ) < 1000 by price only)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_pos.mpr (c.strict ha hb lt)).ne')] at hn
  refine lt_of_mul_lt_mul_left ?_ (pow_pos beta_pos n).le
  rw [← c.run_label h n ha, ← c.run_label h n hb]
  price only [hn.trans_le (c.run_grows h hb ha n), (c.run h n).strict ha hb lt,
    (c.run h n).label_near (h.drop n) ha, (c.run h n).label_near (h.drop n) hb, τ.small]

lemma label_ivt (h : Fitted τ d) {u : ℝ} (hu : u ∈ Icc (c.label d 0) (c.label d 1)) :
    ∃ t ∈ J, c.label d t = u :=
  intermediate_value_Icc zero_le_one (c.label_continuous h) hu

end Arc

end

/-! ### Distortion bounds

Measure the difference between two tangent vectors in the cone by
absolute differences of log (horizontal) velocity plus slope difference.
Pushing by a matrix doesn't increase this distance; in fact slope
differences get contracted, paying even for some error in expansion.
This is robust to using two different matrices (add the matrix distance).

Consequently for the reference drive we have an invariant family of arcs
with uniform regularity in this metric. This yields bounded distortion, and
in particular that at small scales the arc parametrization is almost affine.
-/

@[expose] public section

private lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log y - Real.log x) * x ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  price only [hx, h]

lemma ratio_bound {x y D : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x - Real.log y ≤ D) :
    x ≤ Real.exp D * y := by
  have e := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  rwa [Real.exp_log hx, Real.exp_add, Real.exp_log hy] at e

/-! ### Comparing two tangent vectors -/

section
variable {T T' : Pt →L[ℝ] Pt} {s s' : ℝ}

private lemma change_input (ht : ‖T - A‖ ≤ 1 / 10) (hs' : |s'| ≤ 1) :
    dist (T (1, s)) (T' (1, s')) ≤ |s - s'| + ‖T - T'‖ := by
  refine (dist_triangle _ (T (1, s')) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, ← map_sub, Prod.mk_sub_mk, sub_self]
    have gap : ‖T (0, s - s') - A (0, s - s')‖ ≤ (1/10) * |s - s'| := by
      vprice +splitProd only [ht]
    rw [A_apply] at gap
    vprice! +splitProd only [gap, r_pos, r_lt]
  · vprice +splitProd only [hs']

private lemma compare_output (h : ConeImage T s) (h' : ConeImage T' s') :
    |Real.log (dilation T s) - Real.log (dilation T' s')| +
      |tilt T s - tilt T' s'| ≤ dist (T (1, s)) (T' (1, s')) := by
  let D := dist (T (1, s)) (T' (1, s'))
  have dx : |dilation T s - dilation T' s'| ≤ D := by
    unfold dilation D
    vprice only
  have dy : |dilation T s * tilt T s - dilation T' s' * tilt T' s'| ≤ D := by
    rw [← h.y, ← h'.y]
    unfold D
    vprice only
  have log : |Real.log (dilation T s) - Real.log (dilation T' s')| ≤ D / 2 := by
    price only [log_tangent h.pos h'.pos, log_tangent h'.pos h.pos, h.big, h'.big, dx]
  have angle : |tilt T s - tilt T' s'| ≤ D / 2 := by
    price only [dx, dy, h.big, h'.slope]
  exact (add_le_add log angle).trans (add_halves D).le

end

namespace Arc

variable {τ : Trap} {a b C : ℝ}

/-- Distance in the space of tangent vectors. -/
def gap (c c' : Arc τ) (a b : ℝ) :=
  |Real.log (c.v a) - Real.log (c'.v b)| + |c.s a - c'.s b|

lemma step_gap (c c' : Arc τ) {f g : Turn Pt}
    (h : Fits τ f) (h' : Fits τ g) (ha : a ∈ J) (hb : b ∈ J) :
    (c.step h).gap (c'.step h') a b ≤ c.gap c' a b +
      ‖fderiv ℝ f.go (c.z a) - fderiv ℝ g.go (c'.z b)‖ := by
  have left := c.cone h ha
  have right := c'.cone h' hb
  have change := (compare_output left right).trans
    (change_input (h.slopes _ (c.mem ha)) (c'.slope hb))
  dsimp only [gap, step]
  rw [Real.log_mul (c.pos ha).ne' left.pos.ne', Real.log_mul (c'.pos hb).ne' right.pos.ne']
  price! only [change]

/-- Regularity of both slope and velocity, in terms of the current
horizontal coordinate. Invariant for the reference drive. -/
structure Regular (c : Arc τ) (C : ℝ) : Prop where
  one : 1 ≤ C
  bound {a b : ℝ} : a ∈ J → b ∈ J → c.gap c a b ≤ C * |c.x a - c.x b|

variable {c : Arc τ}

lemma line_regular (hC : 1 ≤ C) (a v y : ℝ) (hv h) :
    (line (τ := τ) a v y hv h).Regular C := by
  refine ⟨hC, fun _ _ => ?_⟩
  dsimp only [gap, line]
  price only [hC]

namespace Regular

variable (R : c.Regular C)
include R

lemma step {f : Turn Pt} (h : ModelTurn τ f C) : (c.step h.toFits).Regular C := by
  refine ⟨R.one, fun {a b} ha hb => (c.step_gap c h.toFits h.toFits ha hb).trans ?_⟩
  have lip := h.lip _ (c.mem ha) _ (c.mem hb)
  rw [c.dist_eq ha hb] at lip
  price only [R.one, R.bound ha hb, lip, (c.grows h.toFits ha hb).1]

lemma run {m : Drive Pt} (ref : Reference τ m C) (n : ℕ) :
    (c.run ref.fitted n).Regular C := by
  induction n with
  | zero => exact R
  | succ n ih => exact ih.step (ref.turn n)

lemma part (w : Window) : (c.part w).Regular C := by
  refine ⟨R.one, fun ha hb => ?_⟩
  dsimp only [Arc.part, gap]
  have ne := (sub_pos.mpr w.lt).ne'
  rw [Real.log_mul ne (c.pos (w.mem ha)).ne', Real.log_mul ne (c.pos (w.mem hb)).ne',
    add_sub_add_left_eq_sub]
  exact R.bound (w.mem ha) (w.mem hb)

lemma translate {p : Pt} (hp : Lattice p) : (c.translate hp).Regular C := by
  refine ⟨R.one, fun ha hb => ?_⟩
  dsimp only [Arc.translate, x, Prod.fst_add]
  rw [add_sub_add_right_eq_sub]
  exact R.bound ha hb

lemma log_bound (ha : a ∈ J) (hb : b ∈ J) {i j : ℝ} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) :
    |Real.log (c.v i) - Real.log (c.v j)| ≤ C * (c.x b - c.x a) := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have range {t : ℝ} (ht : t ∈ Icc a b) : c.x t ∈ Icc (c.x a) (c.x b) :=
    ⟨c.strict.monotoneOn ha (sub ht) ht.1, c.strict.monotoneOn (sub ht) hb ht.2⟩
  have h := R.bound (sub hi) (sub hj)
  unfold gap at h
  price only [R.one, h, range hi, range hj]

omit R in
private lemma mean (c : Arc τ) : ∃ t ∈ J, c.v t = c.x 1 - c.x 0 := by
  obtain ⟨t,ht,-,eq⟩ := c.mvt leftJ rightJ zero_le_one
  rw [sub_zero, mul_one] at eq
  exact ⟨_, ht, eq.symm⟩

/-- Uniform expansion bound from parameter to horizontal distance
on any arc of bounded horizontal width. -/
lemma stretch (size : c.x 1 - c.x 0 ≤ 2) (ha : a ∈ J) (hb : b ∈ J) (le : a ≤ b) :
    c.x b - c.x a ≤ (2 * Real.exp (2*C)) * (b - a) := by
  obtain ⟨i, -, hi, ei⟩ := c.mvt ha hb le
  obtain ⟨j, hj, ej⟩ := mean c
  have log : Real.log (c.v i) - Real.log (c.v j) ≤ 2*C := by
    price only [R.log_bound leftJ rightJ hi hj, size, R.one]
  rw [ei]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr le)
  price only [ratio_bound (c.pos hi) (c.pos hj) log, ej, size, Real.exp_pos (2*C)]

-- Compare mean velocities on the interval and a subinterval.
-- By log velocity control, their difference is bounded by
-- C * chord length * (the larger of the two velocities).

private lemma error {t : ℝ} (ht : t ∈ J) :
    |c.x t - c.x 0 - t * (c.x 1 - c.x 0)| ≤ C * (c.x 1 - c.x 0)^2 := by
  obtain ⟨i, -, hi, ei⟩ := c.mvt leftJ ht ht.1
  obtain ⟨j, hj, ej⟩ := mean c
  rw [sub_zero] at ei
  price only [R.log_bound leftJ rightJ hi hj, ei, ej, ht, c.pos hi, c.pos hj, R.one,
    c.strict.monotoneOn ht rightJ ht.2, log_tangent (c.pos hi) (c.pos hj),
    log_tangent (c.pos hj) (c.pos hi)]

/-- Almost-affine at small scales, with error quadratic in chord length. -/
lemma distortion (w : Window) {t : ℝ} (ht : t ∈ J) :
    |c.x (w.into t) - c.x w.a - t * (c.x w.b - c.x w.a)| ≤ C * (c.x w.b - c.x w.a)^2 := by
  rw [← w.zero, ← w.one]
  exact (R.part w).error ht

end Regular
end Arc

end

/-! ## Holonomy estimate.

We reduce the actual drive to reading the reference drive along a suitable
arc, in local bi-Lipschitz coordinates and up to bounded cost errors. The
coordinates are (arc parameter matched by expanding label, vertical height).

Vertical comparisons are from the stable fiber lemma. For horizontal
comparisons we iterate matched intervals until the label width is of
order one; the terminal horizontal widths are then controlled from both
sides. Expansion rates are comparable at matched points by coupling of
both the orbits and the tangent vectors. Bounded distortion on the model
side then gives comparison anywhere within these intervals (in particular
at MVT points). We don't require any derivative bounds on the actual
side beyond first-order closeness.
-/

@[expose] public section

open Filter Topology

variable {τ : Trap} {d m : Drive Pt} {error : ℕ → ℝ} {C : ℝ} {z : Pt}

namespace Coupled

/-! First compare velocities of two arcs at matched points. -/

private lemma gap_run (h : Coupled τ d m error) (ref : Reference τ m C)
    (hz : τ.Inside z)
    {a b : Arc τ} {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (da : dist (a.z s) z ≤ τ.δ) (db : dist (b.z t) z ≤ τ.δ)
    (eq : a.label d s = b.label m t) (n : ℕ) :
    (a.run h.actual n).gap (b.run h.fits n) s t ≤ a.gap b s t + budget C error := by
  refine h.accumulate ref.one hz da db eq
    (fun k => (a.run h.actual k).gap (b.run h.fits k) s t) ?_ n
  intro k
  rw [← a.run_z h.actual, ← b.run_z h.fits, add_assoc]
  refine ((a.run h.actual k).step_gap (b.run h.fits k) (h.actual k) (h.fits k) hs ht).trans
    (add_le_add le_rfl ?_)
  have ma := (a.run h.actual k).mem hs
  have mb := (b.run h.fits k).mem ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((h.turn k).jet _ ma) ((ref.turn k).lip _ ma _ mb))

/-! Now compare parameters on matched intervals. -/

private lemma stop {w : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) :
    ∃ n : ℕ, beta ^ n * w ∈ Icc 1 1002 := by
  obtain ⟨k,h₁,h₂⟩ := exists_nat_pow_near ((le_div_iff₀ hw.1).mpr
    (show 1*w ≤ 1 from (one_mul w).le.trans hw.2)) beta_gt
  rw [le_div_iff₀ hw.1] at h₁
  rw [div_lt_iff₀ hw.1] at h₂
  refine ⟨k+1, h₂.le, ?_⟩
  rw [pow_succ', mul_assoc]
  price! only [h₁, beta_bounds]

private lemma terminal (h : Fitted τ d) (a : Arc τ) (w : Window) (n : ℕ)
    (stop : beta ^ n * (a.label d w.b - a.label d w.a) ∈ Icc 1 1002) :
    (a.run h n).x w.b - (a.run h n).x w.a ∈ Icc (1/2) 1003 := by
  have near {t} (ht : t ∈ J) := (a.run h n).label_near (h.drop n) ht
  price only [near w.left, near w.right, stop, a.run_label h n w.left,
    a.run_label h n w.right, τ.small]

private lemma width_compare {u v x y D : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : u * x ∈ Icc (1/2) 1003)
    (hy : v * y ∈ Icc (1/2) 1003)
    (h : |Real.log u - Real.log v| ≤ D) :
    x ≤ (3000 * Real.exp D) * y ∧ y ≤ (3000 * Real.exp D) * x := by
  have a := ratio_bound hu hv ((le_abs_self _).trans h)
  rw [abs_sub_comm] at h
  have b := ratio_bound hv hu ((le_abs_self _).trans h)
  price +logs only [a, b, hu, hv, hx, hy]

private def factor (C : ℝ) (error : ℕ → ℝ) (D : ℝ) : ℝ :=
  3000 * Real.exp (D + budget C error + C * 1003)

section
variable (h : Coupled τ d m error) (ref : Reference τ m C) (hz : τ.Inside z)
    {a b : Arc τ} {D : ℝ} (rb : b.Regular C)
    (da : ∀ s ∈ J, dist (a.z s) z ≤ τ.δ)
    (db : ∀ t ∈ J, dist (b.z t) z ≤ τ.δ)
    (dg : ∀ s ∈ J, ∀ t ∈ J, a.gap b s t ≤ D)
include h ref hz rb da db dg

private lemma aligned (i j : Window)
    (el : a.label d i.a = b.label m j.a) (er : a.label d i.b = b.label m j.b) :
    i.b - i.a ≤ factor C error D * (j.b - j.a) ∧
    j.b - j.a ≤ factor C error D * (i.b - i.a) := by
  have mono := a.label_strict h.actual
  have small (s : ℝ) (hs : s ∈ J) : |a.label d s - z.1| ≤ 1/2 := by
    have near := a.label_near h.actual hs
    unfold Arc.x at near
    vprice only [near, da s hs, τ.small]
  obtain ⟨n, hn⟩ := stop (w := a.label d i.b - a.label d i.a)
    ⟨sub_pos.mpr (mono i.left i.right i.lt),
      by price only [small _ i.left, small _ i.right]⟩
  let a' := a.run h.actual n
  let b' := b.run h.fits n
  have wa := terminal h.actual a i n hn
  rw [el, er] at hn
  have wb := terminal h.fits b j n hn

  obtain ⟨s, si, hs, ea⟩ := a'.mvt i.left i.right i.lt.le
  obtain ⟨t, tj, ht, eb⟩ := b'.mvt j.left j.right j.lt.le
  refine width_compare (a'.pos hs) (b'.pos ht) (by rw [← ea]; exact wa)
    (by rw [← eb]; exact wb) ?_

  -- Pair the first MVT point by label, then use bounded distortion
  -- on the second arc.
  have sub := Icc_subset_Icc j.left.1 j.right.2
  obtain ⟨r,rj,eq⟩ := intermediate_value_Icc j.lt.le ((b.label_continuous h.fits).mono sub)
    (show a.label d s ∈ _ from
      ⟨el ▸ mono.monotoneOn i.left hs si.1, er ▸ mono.monotoneOn hs i.right si.2⟩)
  have gap : a'.gap b' s r ≤ D + budget C error :=
    (h.gap_run ref hz hs (sub rj) (da s hs) (db r (sub rj)) eq.symm n).trans
      (add_le_add (dg s hs r (sub rj)) le_rfl)
  unfold Arc.gap at gap
  price! only [gap, (rb.run ref n).log_bound j.left j.right rj tj, ref.one, wb.2]

private lemma compare {s s' t t' : ℝ} (hs : s ∈ J) (hs' : s' ∈ J)
    (ht : t ∈ J) (ht' : t' ∈ J)
    (el : a.label d s = b.label m t) (er : a.label d s' = b.label m t') :
    |s - s'| ≤ factor C error D * |t - t'| ∧ |t - t'| ≤ factor C error D * |s - s'| := by
  have ma := a.label_strict h.actual
  have mb := b.label_strict h.fits
  rcases lt_trichotomy s s' with l|rfl|g
  · have r : t < t' := (mb.lt_iff_lt ht ht').mp (el ▸ er ▸ ma hs hs' l)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr l), abs_sub_comm, abs_of_pos (sub_pos.mpr r)]
    exact h.aligned ref hz rb da db dg ⟨_, _, hs, hs', l⟩ ⟨_, _, ht, ht', r⟩ el er
  · rw [mb.injOn ht ht' (el.symm.trans er)]
    simp
  · have r : t' < t := (mb.lt_iff_lt ht' ht).mp (el ▸ er ▸ ma hs' hs g)
    rw [abs_of_pos (sub_pos.mpr g), abs_of_pos (sub_pos.mpr r)]
    exact h.aligned ref hz rb da db dg ⟨_, _, hs', hs, g⟩ ⟨_, _, ht', ht, r⟩ er el

end

/-! Specialize to matching points on a horizontal line. -/

private lemma horizontal (h : Coupled τ d m error) (ref : Reference τ m C)
    (hz : τ.Inside z) {b : Arc τ} (rb : b.Regular C)
    (db : ∀ t ∈ J, dist (b.z t) z ≤ τ.δ) :
    ∃ K, 0 < K ∧ ∀ p q : Pt, dist p z ≤ τ.δ → dist q z ≤ τ.δ → p.2 = q.2 →
      ∀ t ∈ J, ∀ t' ∈ J, H d p = b.label m t → H d q = b.label m t' →
        dist p q ≤ K * |t - t'| ∧ |t - t'| ≤ K * dist p q := by
  let v := 2 * τ.δ
  have hv : v ∈ Ioc (0:ℝ) 1 := by price +zeta only [τ.pos, τ.small]
  let D := C + |Real.log v - Real.log (b.v 0)| + 1
  have pos : 0 < factor C error D :=
    mul_pos (by price only) (Real.exp_pos _)
  refine ⟨factor C error D / v, div_pos pos hv.1, ?_⟩
  intro p q dp dq same t ht t' ht' e e'

  -- Parametrize their shared row of the δ-box.
  let x := z.1 - τ.δ
  have row (s : ℝ) (hs : s ∈ J) : dist (x + v*s, p.2) z ≤ τ.δ := by
    vprice +splitProd +zeta only [dp, hs]
  let a : Arc τ := Arc.line x v p.2 hv.1 fun s hs => hz (row s hs)
  have covers (r : Pt) (dr : dist r z ≤ τ.δ) (y : r.2 = p.2) :
      ∃ s ∈ J, a.z s = r := by
    refine ⟨(r.1 - x) / v, ?_, Prod.ext ?_ y.symm⟩
    · rw [mem_Icc, le_div_iff₀ hv.1, div_le_iff₀ hv.1]
      vprice +zeta only [dr]
    · change x + v * _ = _
      rw [mul_div_cancel₀ _ hv.1.ne', add_sub_cancel]

  obtain ⟨s, hs, ep⟩ := covers p dp rfl
  obtain ⟨s', hs', eq⟩ := covers q dq same.symm

  have dg (u : ℝ) (_ : u ∈ J) (t : ℝ) (ht : t ∈ J) : a.gap b u t ≤ D := by
    have dx : |b.x t - b.x 0| ≤ 1 := by
      rw [← b.dist_eq ht leftJ]
      price only [dist_triangle_right (b.z t) (b.z 0) z, db _ ht, db _ leftJ, τ.small]
    have g := rb.bound ht leftJ
    unfold Arc.gap at g
    change |Real.log v - Real.log (b.v t)| + |0 - b.s t| ≤ _
    unfold D
    price only [rb.one, g, dx, b.slope ht]

  rw [← ep] at e
  rw [← eq] at e'
  have cmp := h.compare ref hz rb (a := a) row db dg hs hs' ht ht' e e'
  rw [← ep, ← eq, a.dist_eq hs hs']
  have gap : |a.x s - a.x s'| = v * |s - s'| := by
    change |x + v*s - (x + v*s')| = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hv.1]
  rw [gap]
  price only [cmp, hv]

end Coupled

/-! ### Local chart -/

/-- Bi-Lipschitz coordinates reducing the observation up to bounded errors. -/
def Chart (d : Drive Pt) (z : Pt) (read : ℕ → ℝ → ℝ) : Prop :=
  ∃ (ξ : Pt → Pt) (C : ℝ), ∃ U ∈ 𝓝 z,
    0 < C ∧
    (∀ x ∈ U, ∀ y ∈ U,
      dist (ξ x) (ξ y) ≤ C * dist x y ∧ dist x y ≤ C * dist (ξ x) (ξ y)) ∧
    ContDiffAt ℝ 1 (fun x ↦ (ξ x).2) z ∧
    Filter.map ξ (𝓝 z) = 𝓝 (ξ z) ∧
    (∀ x ∈ U, (ξ x).1 ∈ Ioo (0:ℝ) 1) ∧
    ∀ x ∈ U, ∃ K, ∀ n, |d.total n x - read n (ξ x).1| ≤ K

lemma Chart.transfer {f g : ℕ → ℝ → ℝ} (ch : Chart d z f) (B : ℝ)
    (close : ∀ n, ∀ t ∈ J, |f n t - g n t| ≤ B) :
    Chart d z g := by
  obtain ⟨ξ, C, U, hz, pos, lip, smooth, eq, ran, cost⟩ := ch
  refine ⟨ξ, C, U, hz, pos, lip, smooth, eq, ran, fun x hx => ?_⟩
  obtain ⟨K,hK⟩ := cost x hx
  exact ⟨K + B, fun n => by price only [hK n, close n _ (Ioo_subset_Icc_self (ran x hx))]⟩

private lemma maps_nhds {U : Set Pt} (hz : U ∈ 𝓝 z) (ξ : Pt → Pt) (pos : 0 < C)
    (lip : ∀ x ∈ U, ∀ y ∈ U,
      dist (ξ x) (ξ y) ≤ C * dist x y ∧ dist x y ≤ C * dist (ξ x) (ξ y))
    (cover : ξ '' U ∈ 𝓝 (ξ z)) : Filter.map ξ (𝓝 z) = 𝓝 (ξ z) := by
  have zU := mem_of_mem_nhds hz
  apply le_antisymm
  · apply Metric.tendsto_nhds.mpr
    intro ε εpos
    filter_upwards [hz, Metric.ball_mem_nhds z (div_pos εpos pos)] with x hx e
    exact (lip x hx z zU).1.trans_lt ((lt_div_iff₀' pos).mp e)
  · intro S hS
    obtain ⟨ε, εpos, sub⟩ := Metric.mem_nhds_iff.mp (Filter.mem_map.mp hS)
    refine mem_of_superset (inter_mem cover (Metric.ball_mem_nhds _ (div_pos εpos pos))) ?_
    rintro _ ⟨⟨x,hx,rfl⟩, e⟩
    exact sub ((lip x hx z zU).2.trans_lt ((lt_div_iff₀' pos).mp e))

namespace Coupled

section
variable (h : Coupled τ d m error) (ref : Reference τ m C) (hz : τ.Inside z)
    {b : Arc τ} (rb : b.Regular C) (tiny : ∀ t ∈ J, dist (b.z t) z ≤ τ.δ / 4)

include tiny in
private lemma tiny_le : ∀ t ∈ J, dist (b.z t) z ≤ τ.δ := fun t ht => by
  price only [τ.pos, tiny t ht]

include h hz tiny in
private lemma realize {t y : ℝ} (ht : t ∈ J) (hy : |y - z.2| ≤ τ.δ) :
    ∃ p, dist p z ≤ τ.δ ∧ p.2 = y ∧ H d p = b.label m t := by
  apply h.actual.fiber hz hy
  have near := b.label_near h.fits ht
  unfold Arc.x at near
  vprice only [near, tiny t ht]

include h ref hz rb tiny

private lemma both :
    ∃ K, 0 < K ∧ ∀ p q : Pt, dist p z ≤ τ.δ → dist q z ≤ τ.δ →
      ∀ t ∈ J, ∀ t' ∈ J, H d p = b.label m t → H d q = b.label m t' →
        dist (t,p.2) (t',q.2) ≤ K * dist p q ∧ dist p q ≤ K * dist (t,p.2) (t',q.2) := by
  obtain ⟨K,pos,line⟩ := h.horizontal ref hz rb (tiny_le tiny)
  refine ⟨2*K + 1, by price only [pos], ?_⟩
  intro p q dp dq t ht t' ht' ep eq
  -- First move horizontally, then within the local stable fiber.
  obtain ⟨r, dr, same, er⟩ := h.realize hz tiny ht' (y := p.2) (by vprice only [dp])
  have move := line p r dp dr same.symm t ht t' ht' ep er

  have fiber := h.actual.dist_bound hz dr dq (er.trans eq.symm)
  rw [same] at fiber
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have le : |p.2 - q.2| ≤ dist p q := by vprice only
  dsimp only
  price only [pos, le, move, fiber, dist_triangle p r q, dist_triangle_right p r q]

private lemma chart (mid : H d z ∈ Ioo (b.label m 0) (b.label m 1)) :
    Chart d z (fun n t => m.total n (b.z t)) := by
  have mono := b.label_strict h.fits
  let U := Metric.closedBall z τ.δ ∩ H d ⁻¹' Ioo (b.label m 0) (b.label m 1)
  have nh : U ∈ 𝓝 z := inter_mem (Metric.closedBall_mem_nhds _ τ.pos)
    ((h.actual.continuous.continuousAt (τ.openS.mem_nhds hz.mem))
      (isOpen_Ioo.mem_nhds mid))

  choose! t tj label using (fun p (hp : p ∈ U) =>
    b.label_ivt h.fits (Ioo_subset_Icc_self hp.2))
  let ξ (p : Pt) := (t p, p.2)
  have ran (p : Pt) (hp : p ∈ U) : t p ∈ Ioo (0:ℝ) 1 := by
    rw [mem_Ioo, ← mono.lt_iff_lt leftJ (tj p hp), ← mono.lt_iff_lt (tj p hp) rightJ,
      label p hp]
    exact hp.2

  obtain ⟨K,pos,estimate⟩ := h.both ref hz rb tiny
  have lip := fun p (hp : p ∈ U) q (hq : q ∈ U) =>
    estimate p q hp.1 hq.1 _ (tj p hp) _ (tj q hq) (label p hp).symm (label q hq).symm
  refine ⟨ξ, K, U, nh, pos, lip,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt, maps_nhds nh ξ pos lip ?_, ran, ?_⟩

  · -- The image contains the target rectangle.
    have rect : (Ioo (0:ℝ) 1 ×ˢ Metric.closedBall z.2 τ.δ) ∈ 𝓝 (ξ z) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (isOpen_Ioo.mem_nhds (ran z (mem_of_mem_nhds nh)))
        (Metric.closedBall_mem_nhds z.2 τ.pos)
    refine mem_of_superset rect ?_
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have sj : s ∈ J := Ioo_subset_Icc_self hs
    obtain ⟨p,dp,py,eq⟩ := h.realize hz tiny sj (y := y) hy
    have hp : p ∈ U := by
      refine ⟨dp, ?_⟩
      rw [mem_preimage, eq]
      exact ⟨mono leftJ sj hs.1, mono sj rightJ hs.2⟩
    exact ⟨p,hp,Prod.ext (mono.injOn (tj p hp) sj ((label p hp).trans eq)) py⟩
  · -- Accumulated cost errors.
    intro p hp
    exact ⟨_, h.total ref hz hp.1 (tiny_le tiny _ (tj p hp)) (label p hp).symm⟩

end

/-- Local reduction to observing the reference drive on a regular arc.

Even after restricting to *any* subinterval containing the parameter
matched to the central point, there's a bi-Lipschitz chart comparing total
costs to those of the restricted arc. -/
lemma route (h : Coupled τ d m error) (ref : Reference τ m C) (hz : τ.Inside z) :
    ∃ b : Arc τ, b.Regular C ∧ ∃ u ∈ Ioo (0:ℝ) 1,
      ∀ w : Window, u ∈ Ioo w.a w.b →
        Chart d z (fun n t => m.total n (b.z (w.into t))) := by
  let x := z.1 - τ.δ / 4
  have row (t : ℝ) (ht : t ∈ J) :
      dist (x + (τ.δ / 2) * t, z.2) z ≤ τ.δ / 4 := by
    vprice +splitProd +zeta only [ht, τ.pos]
  let b : Arc τ := Arc.line x (τ.δ / 2) z.2 (by price only [τ.pos])
    fun t ht => hz ((row t ht).trans (by price only [τ.pos]))
  have rb : b.Regular C := Arc.line_regular ref.one ..
  have mono := b.label_strict h.fits
  have mid : H d z ∈ Ioo (b.label m 0) (b.label m 1) := by
    have near (t : ℝ) (ht : t ∈ J) : |b.label m t - (x + (τ.δ / 2) * t)| ≤ τ.δ / 100 :=
      b.label_near h.fits ht
    price +zeta only [near _ leftJ, near _ rightJ, τ.pos, h.actual.near hz.mem]
  obtain ⟨u,hu,eq⟩ := b.label_ivt h.fits (Ioo_subset_Icc_self mid)
  refine ⟨b, rb, u, ?_, ?_⟩
  · rw [mem_Ioo, ← mono.lt_iff_lt leftJ hu, ← mono.lt_iff_lt hu rightJ, eq]
    exact mid
  intro w uw
  change Chart d z (fun n t => m.total n ((b.part w).z t))
  refine h.chart ref hz (rb.part w) (fun _ ht => row _ (w.mem ht)) ?_
  change H d z ∈ Ioo (b.label m (w.into 0)) (b.label m (w.into 1))
  rw [← eq, w.zero, w.one]
  exact ⟨mono w.left hu uw.1, mono hu w.right uw.2⟩

end Coupled

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
