module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Loft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Punch
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Ruling sweep: from loft to corridor

EBad.5 (also toward EXBand). `Rails.fit` builds a corridor
for one sweep (`Armed.sweep`), covering targets near the segment.
We'll use it in succession along the ruling in `Release`.

The geometry is set up with rails (a thin rectangle in optical coordinates
running alongside the ruling) with enough screen margin to localize
support from the inner seed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

noncomputable section

open scoped Price

open ER Rough Set Filter Topology Metric
open Ep (K H)

/-! ### Null frames -/

namespace Frame

variable {B : Box} {x : X 4}

variable (h : B.Valid) (hx : x ∈ B.dom)
include h hx

lemma futureD : FutureAt B x (B.D x) := by
  have m := h.norm_fr 0 0 x hx
  rw [metric_bil] at m
  have d := inv_pos.mpr (h.depth_pos x hx)
  exact ⟨(mul_eq_zero.mp m |>.resolve_left d.ne').le,
    by rw [dtCov, single_dotProduct, one_mul]; exact (h.future x hx).le⟩

variable (t : Temporal (tensor B.g (B.y x)))
include t

lemma futureL : FutureAt B x (B.L x) := by
  have d := inv_pos.mpr (h.depth_pos x hx)
  apply t.future_of_neg (futureD h hx)
  · have m := h.norm_fr 1 1 x hx
    rw [metric_bil] at m
    exact (mul_eq_zero.mp m |>.resolve_left d.ne').le
  · have m := h.norm_fr 0 1 x hx
    rw [metric_bil] at m
    exact neg_of_mul_neg_right (m.trans_lt (show (-1 : ℝ) < 0 by norm_num)) d.le

/-- Causal coefficients in the null frame. -/
lemma expand {v : X 4} (hv : FutureAt B x v) :
    ∃ p q r s : ℝ, (∀ i, v i = B.D x i * p + B.L x i * q + B.E 0 x i * r + B.E 1 x i * s) ∧
      0 ≤ p ∧ 0 ≤ q ∧ r^2 + s^2 ≤ 2*p*q := by
  obtain ⟨u, rfl⟩ := Mat.mv_surjective
    (show (B.frame x).tp.det ≠ 0 by rw [Mat.det_tp]; exact h.det_fr x hx) v
  have bil w (hw : FutureAt B x ((B.frame x).tp.mv w)) : Box.η.bil w u ≤ 0 := by
    rw [← Box.box_frame h hx, Mat.pull_bil, metric_bil]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (h.depth_pos x hx)).le (t.bil_nonpos hw hv)
  have coef i (hi : FutureAt B x (B.fr i x)) : ![-u 1, -u 0, u 2, u 3] i ≤ 0 := by
    have e : (B.frame x).tp.mv (axis (X 4) i) = B.fr i x := funext fun _ => Mat.mv_axis_apply ..
    rw [← Box.eta_mv, ← Mat.bil_axis_left]
    exact bil _ (e.symm ▸ hi)
  refine ⟨u 0, u 1, u 2, u 3, ?_, neg_nonpos.mp (coef 1 (futureL h hx t)),
    neg_nonpos.mp (coef 0 (futureD h hx)), ?_⟩
  · intro i
    simp only [Mat.mv_apply, Fin.sum_univ_four]
    rfl
  · have m := bil u hv
    rw [Box.eta_bil] at m
    price only [m]

end Frame

namespace Rails
open scoped Dominance

open Bad.Frame

/-! ### Screen velocity costs

Here comes the width tradeoff. Down a long corridor we can afford
only a small coefficient for velocity along the corridor. We'll select
a very narrow range of null levels; we can thus afford a large coefficient
for velocity in this coordinate.

Write p, q, r, s for coefficients in the D, L, E frame.
For the screen velocity:

* D contribution is tiny times p by alignment,
* L contribution is O(M) times q,
* E contributions are O(M) times √(2pq) by causality.

Here we can bound q by M times the level velocity (component 0), and
p by the clock velocity (component 1). This gives `cone` with
tolls M¹⁶ on level velocity, M⁻⁷ on clock velocity, with lots of
slack for the geometric mean (`share`: even the max of these
payments suffices there).
-/

-- The small constants we absorb with a power of M. Supply explicitly
-- when reasoning in log coordinates.

lemma gaps {M : ℝ} (h : 100 ≤ M) :
    2 ≤ M ∧ 4 ≤ M ∧ 6 ≤ M ∧ 8 ≤ M ∧ (2 : ℝ)^2 ≤ M := by
  price only [h]

/-- Elementary screen cost via geometric mean. -/
lemma share {M p q a b z e : ℝ} (hm : 100 ≤ M)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : M⁻¹ * q ≤ a) (hb : p ≤ b)
    (hz : z^2 ≤ 2*p*q) (he : |e| ≤ M) :
    |e * z| ≤ (M^16 * a + M⁻¹^7 * b)/4 := by
  rw [abs_mul]
  rw [← sq_abs] at hz
  have h : |e| * |z| ≤ max (M^16 * a/4) (M⁻¹^7 * b/4) := by
    price +logs only [hp, hq, ha, hb, hz, he, gaps hm]
  price only [hm, h, hp, hb, hq, ha]

lemma cone {B : Box} {x : X 4} {M : ℝ}
    (h : B.Valid) (hx : x ∈ B.dom) (t : Temporal (tensor B.g (B.y x)))
    (hm : 100 ≤ M) (frame : ‖B.frame x‖ ≤ M)
    (lo : M⁻¹ ≤ B.L x 0) (pos : 0 ≤ B.L x 1)
    (screen_small : ∀ i, |B.D x (screen i)| ≤ M⁻¹^9)
    {v : X 4} (hv : FutureAt B x v) :
    0 ≤ v 0 ∧ 0 ≤ v 1 ∧ ∀ i, |v (screen i)| ≤ M^16 * v 0 + M⁻¹^7 * v 1 := by
  obtain ⟨p, q, r, s, eqn, hp, hq, hz⟩ := expand h hx t hv
  have a : M⁻¹ * q ≤ v 0 := by
    simp only [eqn, h.D_U x hx, h.E_U _ x hx, zero_mul, zero_add, add_zero]
    exact mul_le_mul_of_nonneg_right lo hq
  have b : p ≤ v 1 := by
    simp only [eqn, h.D_t x hx, h.E_t _ x hx, zero_mul, one_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg pos hq)
  have aa : 0 ≤ v 0 := by price only [hm, hq, a]
  refine ⟨aa, hp.trans b, fun i => ?_⟩
  have fr (k) : |B.fr k x (screen i)| ≤ M :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm (B.frame x) k).trans frame)
  have d : |B.D x (screen i) * p| ≤ M⁻¹^7 * v 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hp]
    price +logs only [gaps hm, hp, b, screen_small i]
  have l : |B.L x (screen i) * q| ≤ M^16 * v 0 / 2 := by
    rw [abs_mul, abs_of_nonneg hq]
    price! +logs only [gaps hm, hq, a, fr 1]
  have fe j : |B.E j x (screen i)| ≤ M := fr _
  have u := share (z := r) hm hp hq a b (by price only [hz]) (fe 0)
  have w := share (z := s) hm hp hq a b (by price only [hz]) (fe 1)
  rw [eqn (screen i)]
  price only [d, l, u, w]

/-! ### Fitting a clipped rectangle

Above the segment [a,b]. Choose M subpower but large; h = M⁻⁴
for screen half-width, k = M⁻²⁴ for level half-width, r = M⁻²⁸
for target resolution. Also use h to pad the time range.
The clock is T with cutoff z (needed for the tilted crossings
in the exterior). For pricing the corridor we'll use j
(a large power of H). If there are targets to cover there will
be enough height left even after clipping the top at the cutoff.
-/

structure Data where
  d : Loft
  l : Ruling
  T : X 4 → ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  δ : ℝ
  M : ℝ
  j : ℝ

namespace Data

variable (p : Data)

def h := p.M⁻¹^4
def k := p.M⁻¹^24
def r := p.M⁻¹^28

def τ (t : ℝ) := p.T (p.l.pt t)
def port (t : ℝ) := p.d.port (p.τ t)
def I := Icc p.a p.b

-- Want image of enlarged cut within this disk (δ-tube through clock cutoff z),
-- and enlarged cut itself in the loft's test region.

def disk := clip p.T p.z (tube p.l p.a p.b p.δ)
def tests := p.d.tests p.l p.T p.a p.b

def top := min (p.τ p.b + p.h) (p.z - p.j⁻¹)

def cut : Cut where
  B := p.d.B
  r := p.d.r
  A := p.d.A
  lo i := if i = 0 then p.d.μ 0 - p.k
    else if i = 1 then p.τ p.a - p.h - p.d.μ 1 else p.d.μ i - p.h
  hi i := if i = 0 then p.d.μ 0 + p.k
    else if i = 1 then p.top - p.d.μ 1 else p.d.μ i + p.h
  u := p.M^16
  v := p.M⁻¹^7

lemma lo0 : p.cut.lo 0 = p.d.μ 0 - p.k := rfl
lemma lo1 : p.cut.lo 1 = p.τ p.a - p.h - p.d.μ 1 := rfl
lemma los (i) : p.cut.lo (screen i) = p.d.μ (screen i) - p.h := by fin_cases i <;> rfl
lemma hi0 : p.cut.hi 0 = p.d.μ 0 + p.k := rfl
lemma hi1 : p.cut.hi 1 = p.top - p.d.μ 1 := rfl
lemma his (i) : p.cut.hi (screen i) = p.d.μ (screen i) + p.h := by fin_cases i <;> rfl
lemma port0 (t) : p.port t 0 = p.d.μ 0 := rfl
lemma port1 (t) : p.port t 1 = p.τ t - p.d.μ 1 := rfl
lemma ports (t) (i) : p.port t (screen i) = p.d.μ (screen i) := by fin_cases i <;> rfl

lemma wid0 : p.cut.width 0 = 2*p.k := by rw [Corridor.width, lo0, hi0]; price only
lemma wid1 : p.cut.width 1 = p.top - p.τ p.a + p.h := by rw [Corridor.width, lo1, hi1]; price only
lemma wids (i) : p.cut.width (screen i) = 2*p.h := by rw [Corridor.width, los, his]; price only

variable [Epoch] [Cur]

/-- Concrete inequalities we'll need, in particular the power gaps. -/
structure Setup (R : Region) : Prop extends
    Loft.Valid probes budget R.actual R.aux p.l p.T p.a p.b p.d where
  le : p.a ≤ p.b
  large : 100 ≤ p.M
  l : p.d.L ≤ p.M
  log : Real.log H.val ≤ p.M
  radius : p.M⁻¹ ≤ p.δ
  tol : Loft.tolerance ≤ p.r
  mj : p.M ≤ p.j
  hj : H.val ≤ p.j
  jgap : p.j⁻¹ ≤ p.k / 100
  jclip : 5 * p.j⁻¹ ≤ H.val⁻¹
  jlt : p.j⁻¹ ≤ H.val⁻¹ / (4 * p.M^2)
  chron : Chron R.actual
  smooth : COn ⊤ p.T p.disk
  temp : ∀ y ∈ p.disk, Temp R.actual p.T H.val⁻¹ y

/-- Points to cover: before cutoff by H⁻¹ and within r of the segment. -/
def targets := {y : X 4 | (∃ t ∈ p.I, dist y (p.l.pt t) ≤ p.r) ∧ p.T y ≤ p.z - H.val⁻¹}

namespace Setup

variable {p} {R : Region} (s : Setup p R)
include s

lemma pos : 0 < p.M := by price only [s.large]
lemma jp : 0 < p.j := s.pos.trans_le s.mj
lemma lp : 0 < p.d.L := by price only [s.L]
lemma rp : 0 < p.r := pow_pos (inv_pos.mpr s.pos) _
lemma hp : 0 < p.h := pow_pos (inv_pos.mpr s.pos) _
lemma kp : 0 < p.k := pow_pos (inv_pos.mpr s.pos) _
lemma kh : p.k ≤ p.h := by unfold k h; price +logs only [s.large]
lemma small : 4 * p.h ≤ p.M⁻¹ := by
  unfold h; price +logs only [gaps s.large]
lemma step : 2 * p.h < p.d.L⁻¹ := by price only [s.hp, s.small, s.lp, s.l]
lemma h1 : p.h ≤ 1 := by price only [s.small, s.large]

lemma left : p.a ∈ p.I := left_mem_Icc.mpr s.le
lemma right : p.b ∈ p.I := right_mem_Icc.mpr s.le

lemma range {t} (ht : t ∈ p.I) : p.τ t ∈ Icc (p.τ p.a) (p.τ p.b) :=
  ⟨s.mono s.left ht ht.1, s.mono ht s.right ht.2⟩

lemma budget_time : max p.d.A (4 + (p.τ p.b - p.τ p.a)) ≤ p.M := by
  have t := s.time.trans s.log
  change _ * (4 + (p.τ p.b - p.τ p.a)) ≤ _ at t
  have ap : p.d.A ≤ p.d.A ^ budget := le_self_pow₀ (by price only [s.A]) budget_pos.ne'
  price only [s.A, (s.range s.left).2, t, ap]

variable {t : ℝ} {x y : X 4}

lemma around (ht : t ∈ p.I) (hx : dist x (p.port t) ≤ p.d.L⁻¹) :
    Loft.At probes p.T p.d x := s.at_point x ⟨t, ht, hx⟩

/-! ### Inner coverage

Lift to near a port. With clearance from cutoff, must be in seed.
This implies enough time width whenever there are targets. -/

lemma cover (ht : t ∈ p.I) (hy : dist y (p.l.pt t) ≤ p.r) :
    ∃ x, p.d.B.y x = y ∧ dist x (p.port t) ≤ p.k/8 := by
  have d : dist y (p.d.B.y (p.port t)) ≤ 2*p.r :=
    (dist_triangle _ (p.l.pt t) _).trans (by
      rw [two_mul, dist_comm (p.l.pt t)]
      exact add_le_add hy ((s.track t ht).trans s.tol))
  have bound : 4 * p.d.L * dist y (p.d.B.y (p.port t)) ≤ p.k/8 := by
    unfold Data.r at d
    unfold k
    price +logs only [gaps s.large, s.l, d, s.lp]
  have lt : p.k/8 < p.d.L⁻¹ := by price only [s.kh, s.step, s.hp]
  obtain ⟨e, f⟩ := rise s.box
    (fun z hz => ⟨(s.around ht hz).mem, (s.around ht hz).inv⟩) s.lp.le (bound.trans_lt lt)
  exact ⟨_, e, f.trans bound⟩

lemma seed : p.targets ⊆ p.cut.seed p.j := by
  rintro y ⟨⟨t, ht, near⟩, before⟩
  obtain ⟨x, rfl, hx⟩ := s.cover ht near
  rw [(s.around ht (hx.trans (by price only [s.kh, s.step, s.hp]))).clock] at before
  refine ⟨x, ⟨?_, ?_, fun i => ?_⟩, rfl⟩
  · rw [lo0, hi0]
    have b := ibd hx 0; rw [port0] at b
    constructor <;> price! only [b, s.jgap, s.kp]
  · rw [lo1, hi1, top]
    have b := ibd hx 1; rw [port1] at b
    constructor <;>
      price! only [b, s.kh, s.jgap, s.hp, s.jclip, before, (s.range ht).1, (s.range ht).2]
  · rw [wids, Cut.mid, los, his]
    have b := ibd hx (screen i); rw [ports] at b
    price only [b, s.kh, s.hp]

lemma width_top : p.cut.width 1 ≤ 4 + (p.τ p.b - p.τ p.a) := by
  rw [wid1, top]
  price only [s.h1]

lemma size (ne : p.targets.Nonempty) (i) : p.cut.width i ∈ Icc (2/p.j) p.j := by
  induction i using optical with
  | u => rw [wid0]; constructor <;> price! only [s.kh, s.jgap, s.kp, s.h1, s.large, s.mj]
  | s i => rw [wids]; constructor <;> price! only [s.kh, s.jgap, s.hp, s.h1, s.large, s.mj]
  | v =>
    refine ⟨?_, s.width_top.trans ((le_max_right ..).trans (s.budget_time.trans s.mj))⟩
    obtain ⟨_, x, ⟨_, b, _⟩, _⟩ := ne.mono s.seed
    rw [Corridor.width]
    price! only [b.1, b.2, s.jp]

/-! ### Outer coverage

Enlarged cut points are close to ports, thus still loft test points, and map into disk. -/

lemma near (hx : x ∈ p.cut.enlarge p.j) :
    ∃ t ∈ p.I, dist x (p.port t) ≤ 2*p.h := by
  let w := max (p.τ p.a) (min (p.τ p.b) (x 1 + p.d.μ 1))
  have wc : w ∈ Icc (p.τ p.a) (p.τ p.b) :=
    ⟨le_max_left .., max_le (s.range s.left).2 (min_le_left ..)⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc s.le s.continuous wc
  change p.τ t = w at e
  refine ⟨t, ht, (dist_pi_le_iff (by price only [s.hp])).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  have lo := hx.1 i
  have hi := hx.2 i
  dsimp only at lo hi
  induction i using optical with
  | u =>
    rw [port0]; rw [lo0] at lo; rw [hi0] at hi
    price only [lo, hi, s.kh, s.jgap, s.hp]
  | s i =>
    rw [ports]; rw [los] at lo; rw [his] at hi
    price only [lo, hi, s.kh, s.jgap, s.hp]
  | v =>
    rw [port1, e]; rw [lo1] at lo; rw [hi1, top] at hi
    price! only [lo, hi, s.kh, s.jgap, s.hp, (s.range s.left).2]

lemma tests_near (hx : x ∈ p.cut.enlarge p.j) : p.tests ∈ 𝓝 x := by
  obtain ⟨t, ht, d⟩ := s.near hx
  have b : x ∈ ball (p.port t) p.d.L⁻¹ := d.trans_lt s.step
  exact mem_of_superset (isOpen_ball.mem_nhds b) (fun y hy => ⟨t, ht, (mem_ball.mp hy).le⟩)

lemma loft (hx : x ∈ p.cut.enlarge p.j) : Loft.At probes p.T p.d x :=
  s.at_point x (mem_of_mem_nhds (s.tests_near hx))

lemma disk (hx : x ∈ p.cut.enlarge p.j) : p.d.B.y x ∈ p.disk := by
  obtain ⟨t, ht, n⟩ := s.near hx
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · have d := dist_jac (convex_closedBall (p.port t) p.d.L⁻¹)
      (fun w hw => ⟨s.box.smooth_y w (s.around ht hw).mem, (s.around ht hw).jac⟩)
      (mem_closedBall.mpr (n.trans s.step.le))
      (mem_closedBall_self (inv_nonneg.mpr s.lp.le))
    apply (dist_triangle _ (p.d.B.y (p.port t)) _).trans
    apply (add_le_add d ((s.track t ht).trans s.tol)).trans
    apply le_trans _ s.radius
    rw [← add_halves p.M⁻¹]
    unfold h at n
    apply add_le_add
    · price +logs only [s.lp, s.l, n, gaps s.large]
    · unfold Data.r
      price +logs only [gaps s.large]
  · change p.T _ ≤ p.z
    rw [(s.loft hx).clock]
    have b : x 1 ≤ p.cut.hi 1 + p.j⁻¹ := hx.2 1
    rw [hi1, top] at b
    price only [b]

/-! ### Costs and validity

Lift the clock quantitative spacelike condition and read off Corridor hypotheses
and toll bounds. -/

lemma clock_deriv (hx : x ∈ p.cut.enlarge p.j) (v : X 4) :
    fderiv ℝ p.T (p.d.B.y x) ((p.d.B.J x).mv v) = v 1 := by
  exact Frame.clock s.box (s.loft hx).mem
    ((s.smooth _ (s.disk hx)).differentiableAt (by simp)) _
    (eventually_of_mem (s.tests_near hx) fun z hz => (s.at_point z hz).clock) v

lemma actual (x) : Temporal (tensor p.d.B.g x) := by
  rw [s.metric]
  exact (s.chron x).eventually_temporal.self_of_nhds

lemma Llo (hx : x ∈ p.cut.enlarge p.j) : p.M⁻¹ ≤ p.d.B.L x 0 :=
  (inv_anti₀ (by price only [s.A]) (le_trans (le_max_left ..) s.budget_time)).trans
    (s.loft hx).low.L

-- L after pushforward is causal with a lower bound for norm; apply Temp.

lemma temporal (hx : x ∈ p.cut.enlarge p.j) : p.j⁻¹ ≤ p.d.B.L x 1 := by
  let v := (p.d.B.J x).mv (p.d.B.L x)
  have f := futureL s.box (s.loft hx).mem (s.actual _)
  rw [FutureAt, s.metric] at f
  have pos := s.temp _ (s.disk hx) v f
  rw [s.clock_deriv hx] at pos
  refine s.jlt.trans (le_trans ?_ pos)
  have n := norm_mv (p.d.B.J x).inv v
  rw [Mat.inv_mv_mv (s.box.det_J _ (s.loft hx).mem)] at n
  have m : p.M⁻¹ ≤ 4 * p.M * ‖v‖ := by
    apply ((s.Llo hx).trans (le_abs_self _)).trans
    apply ((norm_le_pi_norm ..).trans n).trans
    gcongr
    exact (s.loft hx).inv.trans s.l
  price +logs only [m, s.pos, H.pos]

lemma valid (ne : p.targets.Nonempty) : p.cut.Valid probes budget p.j := by
  refine ⟨s.box, s.size ne, fun _ hx => (s.loft hx).mem, fun _ => s.temporal, s.A, ?_,
    fun _ hx => (s.loft hx).low⟩
  apply le_trans _ (s.time.trans (Real.log_le_log H.pos s.hj))
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (show 0 ≤ p.d.A by price only [s.A]) _)
  change _ ≤ 4 + (p.τ p.b - p.τ p.a)
  rw [wid0, wid1, top]
  price only [s.kh, s.small, s.large]

lemma en (hx : x ∈ p.cut.rect) : x ∈ p.cut.enlarge p.j :=
  Cut.enlarge_rect hx (inv_nonneg.mpr s.jp.le)

-- With our chosen widths, each toll contributes ≤ h/6.

lemma room (i) :
    p.cut.u * p.cut.width 0 + p.cut.v * p.cut.width 1 + 2 * p.j⁻¹ ≤
    p.cut.width (screen i) / 4 := by
  have u : p.M ^ 16 * (2*p.k) ≤ p.h/6 := by unfold k h; price +logs only [gaps s.large]
  have w : p.cut.width 1 ≤ p.M :=
    s.width_top.trans ((le_max_right ..).trans s.budget_time)
  have v : p.M⁻¹ ^ 7 * p.cut.width 1 ≤ p.h/6 := by
    unfold h
    price +logs only [w, gaps s.large]
  rw [wid0, wids]
  change p.M ^ 16 * _ + p.M⁻¹ ^ 7 * _ + _ ≤ _
  price only [u, v, s.jgap, s.kh, s.hp]

lemma bridges : p.cut.Bridges p.j R.actual R.aux := by
  refine ⟨s.metric, s.aux, ?_, pow_nonneg s.pos.le _, pow_nonneg (inv_pos.mpr s.pos).le _, s.room⟩
  intro x hx v f
  have he := s.en hx
  have l := s.loft he
  have tol : Loft.tolerance ≤ p.M⁻¹ ^ 9 :=
    s.tol.trans (by unfold r; price +logs only [s.large])
  obtain ⟨a, b, c⟩ := cone s.box l.mem (s.actual _) s.large (l.frame.trans s.l) (s.Llo he)
    ((inv_pos.mpr s.jp).le.trans (s.temporal he)) (fun i => (l.screen i).trans tol) f
  exact ⟨a, b, c⟩

end Setup
end Data

/-! ### Fitting -/

variable [Epoch]

/-- Rough scale for macro corridors, with value `Loft.price`. -/
@[expose] public def J := H.power (Epoch.big 500_000) (Epoch.big_pos _)

/-- K-exponent for J. -/
@[expose, price_unfold] public def cost := Ep.a * Epoch.big 500_000

lemma price_mag : K.Mag cost J.val := Ep.H_mag.mp (H.pow_mag _)

lemma choose_M {L δ : ℋ ℝ} (l : K.Bd 0 L) (room : Room δ) :
    ∃ M : ℋ ℝ, K.Mag 0 M ∧ Ev (100 ≤ M ∧ L ≤ M ∧ Real.log H.val ≤ M ∧ M⁻¹ ≤ δ) := by
  refine ⟨100 + |L| + |Real.log H.val| + δ⁻¹, ?_, ?_⟩
  · dominance only [l, H.log_mag, room.1, room.2]
  evt [room.1] with pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> price only [pos]

public lemma tiny_inv : Tiny J.val⁻¹ :=
  Tiny.of_bd price_mag.inv.1 (neg_neg_of_pos (mul_pos Ep.a_pos (Epoch.big_pos _)))

variable [Ladder]

/-- Build a corridor for one sweep over a segment with good loft, when
there are targets near it. Seed covers all such targets.

Through clock cutoff z in a tube, require clock bounds and vacuum accuracy.
Require clearance H⁻¹ from cutoff for the targets. -/
public theorem fit (small : (budget : ℝ) ≤ Epoch.big 10_000)
    {R : Region} {l : ℋ Ruling} {target : (ℋ (X 4)) → Prop}
    {a b δ : ℋ ℝ} {T : ℋ (X 4 → ℝ)} {z : ℋ ℝ} {d : ℋ Loft}
    (room : Room δ) (ab : Ev (a ≤ b))
    (loft : Loft.Good probes budget R.actual R.aux l T a b d)
    (chron : Ev (Chron R.actual))
    (size : ∃ C, Ev (∀ y, temporalSize (tensor R.actual y) ≤ C))
    (before : ∀ y : ℋ (X 4), Hits l a b y → target y → Ev (T y ≤ z - H.val⁻¹))
    (ne : ∃ y : ℋ (X 4), Hits l a b y ∧ target y) :
    let D : ℋ (Set (X 4)) := clip T z (tube l a b δ)
    Ev (COn ⊤ T D) → Ev (∀ y ∈ D, Temp R.actual T H.val⁻¹ y) → Accurate R D →
    ∃ c : ℋ Cut, Armed R J cost c ∧ Ev (c.pts ⊆ D) ∧
      ∀ y : ℋ (X 4), Hits l a b y → target y → Ev (y ∈ c.seed J.val) := by
  intro D smooth temp vac
  obtain ⟨M, mag, big⟩ := choose_M loft.subpower room
  let p : ℋ Data := ⟨d, l, T, z, a, b, δ, M, J.val⟩
  have s : Ev (p.Setup R) := by
    let j : ℋ ℝ := H.val ^ Epoch.big 500_000
    have tol : Ev (Loft.tolerance ≤ M⁻¹^28) := by unfold Loft.tolerance; dominance only [mag]
    have mj : Ev (M ≤ j) := by unfold j; dominance only [mag]
    have hj : Ev (H.val ≤ j) := by unfold j; dominance only
    have gap : Ev (j⁻¹ ≤ M⁻¹^24 / 100) := by unfold j; dominance only [mag]
    have clip : Ev (5 * j⁻¹ ≤ H.val⁻¹) := by unfold j; dominance only
    have lt : Ev (j⁻¹ ≤ H.val⁻¹ / (4 * M^2)) := by unfold j; dominance only [mag]
    evt [loft.valid, ab, big, tol, mj, hj, gap, clip, lt, chron, smooth, temp] with
      v ab big tol mj hj gap clip lt chron smooth temp
    exact ⟨v, ab, big.1, big.2.1, big.2.2.1, big.2.2.2,
      tol, mj, hj, gap, clip, lt, chron, smooth, temp⟩
  -- Target resolution suffices since Hits means power-close.
  have cover (y : ℋ (X 4)) (hit : Hits l a b y) (goal : target y) : Ev (y ∈ p.targets) := by
    have r : Room p.r :=
      ⟨s.mono (fun s => s.rp), by change K.Lo 0 (M⁻¹^28); dominance only [mag]⟩
    have time := before y hit goal
    obtain ⟨t, ht, near⟩ := hit
    evt [ht, Tiny.dist near r, time] with ht dist time
    exact ⟨⟨t, ht, dist.le⟩, time⟩
  have br : Ev (p.cut.Bridges J.val R.actual R.aux) := s.mono (fun s => s.bridges)
  refine ⟨p.cut, ⟨by price only, price_mag, chron, size, br, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy, g⟩ := ne
    evt [s, cover y hy g] with s m
    exact s.valid ⟨y, m⟩
  · intro w
    evt [s, loft.coarse w] with s coarse
    exact fun x hx => coarse x (mem_of_mem_nhds (s.tests_near hx))
  -- Required accuracy is a power of J; Rough budget is a controlled constant.
  · have cmp : Ep.a * (-Epoch.big 800_000) < -(cost * budget) :=
      calc
        _ < -(cost * Epoch.big 10_000) := by price only
        _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left small (by price only))
    refine ⟨_, cmp, fun x hx => ?_⟩
    have h := vac (p.cut.B.y x) (by evt [s, hx]; exact s.disk hx)
    exact ⟨Ep.H_bd.mp h.1, Ep.H_bd.mp h.2⟩
  · evt [s]
    rintro y ⟨x, hx, rfl⟩
    exact s.disk (s.en hx)
  · intro y hy g
    evt [s, cover y hy g] with s m
    exact s.seed m

end Rails

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
