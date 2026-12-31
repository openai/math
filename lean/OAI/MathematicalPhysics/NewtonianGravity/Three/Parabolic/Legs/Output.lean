module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs.Match
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse

/-!
# Reading out an excursion

Flatten the two paths into a single sequence of marks. We can compute a
mark from the block-boundary knots using just a prefix of one block —
plus an account (sum of yaw and time over some blocks). This file
defines the tour, proves validity, and gives analytic bounds on the
outputs, as well as analytic estimates for inversion.

For convenience accounts accumulate yaw and *scaled* time, using a
fixed factor throughout the excursion (so we convert from local time
counters).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Metric Set OAI.MathematicalPhysics.NewtonianGravity.NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Time counters -/

abbrev Account := ℝ × ℝ

def tax (k : ℕ) : ℝ := dy k ^ (4 : ℕ)

theorem tax_pos (k : ℕ) : 0 < tax k := pow_pos (dy_pos _) _

theorem tax_antitone : Antitone tax :=
  fun _ _ h => pow_le_pow_left₀ (dy_pos _).le (dy_antitone h) _

theorem tax_inv (k : ℕ) : (tax k)⁻¹ = 16 ^ k := by
  rw [tax, ← inv_pow, dy_inv, pow_right_comm]
  norm_num

theorem one_le_budget (K : ℕ) : 1 ≤ (16 : ℝ) ^ K := one_le_pow₀ (by est)

/-- Convert from a local counter. -/
def retax (K k : ℕ) (a : Account) : Account :=
  (a.1, tax K / tax k * a.2)

/-- Convert to physical values. -/
def untax (K : ℕ) (a : Account) : Account :=
  (a.1, (tax K)⁻¹ * a.2)

theorem retax_zero (K k : ℕ) : retax K k 0 = 0 := by unfold retax; vector
theorem untax_zero (K : ℕ) : untax K 0 = 0 := by unfold untax; vector

theorem untax_tick (K k : ℕ) (a b : Account) (yaw time : ℝ) :
    untax K (a + retax K k (b + (yaw, tax k * time))) =
      untax K (a + retax K k b) + (yaw, time) := by
  unfold untax retax
  vector [tax_pos k, tax_pos K]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r M : ℝ} {x : E} {a : E → Account}

theorem retax_ab (hr : 0 < r) (ha : ABound r a x M) {k K : ℕ} (hk : k ≤ K) :
    ABound r (fun p => retax K k (a p)) x M :=
  (ha.fst.prodMk ((ABound.const _).mul ha.snd)).mono
    (max_le le_rfl (mul_le_of_le_one_left (ha.nonneg hr)
      (by est [tax_pos K, tax_pos k, tax_antitone hk])))

theorem untax_ab (hr : 0 < r) (ha : ABound r a x M) (K : ℕ) :
    ABound r (fun p => untax K (a p)) x (16 ^ K * M) :=
  (ha.fst.prodMk ((ABound.const _).mul ha.snd)).mono
    (max_le (le_mul_of_one_le_left (ha.nonneg hr) (one_le_budget K))
      (by rw [tax_inv, Real.norm_of_nonneg (zero_le_one.trans (one_le_budget _))]))

end

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

variable (d : Setup P Z)

/-! ## Reduced readout -/

def read (b : Bool) (k : ℕ) (x : P × Knot Z) : Reduced Z :=
  toReduced (d.engine.κ x.1) (d.engine.c x.1) b (dy k) x.2

theorem read_eq (b : Bool) (k : ℕ) (x : P × Knot Z) :
    d.read b k x =
      ((d.chart x).1, ((dy k)⁻¹) ^ 2 * (d.chart x).2.1,
       orient b (dy k) * (d.chart x).2.2) := by
  unfold read toReduced Data.chart
  rw [inv_pow, inv_mul_eq_div]
  cases b <;> simp [orient, mul_comm]

theorem read_ab (b : Bool) {k K : ℕ} (hk : k ≤ K) {x : P × Knot Z}
    (hx : x ∈ d.centers) :
    ABound (64 * d.r) (d.read b k) x (16 ^ K * d.M) := by
  have hr : ‖((dy k)⁻¹) ^ 2‖ ≤ (16 : ℝ) ^ K := by
    rw [Real.norm_of_nonneg (sq_nonneg _), dy_inv, pow_right_comm]
    exact (pow_le_pow_left₀ (by est) (show (2 : ℝ) ^ 2 ≤ 16 by est) _).trans
      (pow_le_pow_right₀ (by est) hk)
  have hv : ‖orient b (dy k)‖ ≤ (16 : ℝ) ^ K := by
    unfold orient
    split <;> est [dy_pos k, dy_le_one k, one_le_budget K]
  have ha := d.chart_ab x hx
  rw [funext (d.read_eq b k)]
  exact (ha.fst.prodMk (((ABound.const _).mul ha.snd.fst).prodMk
    ((ABound.const _).mul ha.snd.snd))).mono
      (max_le (le_mul_of_one_le_left d.Mpos.le (one_le_budget _))
        (max_le (mul_le_mul_of_nonneg_right hr d.Mpos.le)
          (mul_le_mul_of_nonneg_right hv d.Mpos.le)))

/-! ## Visiting a step and accounting -/

variable (l : Layout)

section

variable (b : Bool) (x : Inputs P Z)

def visit (j m : ℕ) : Aug Z :=
  d.run b (l.J b + j) m (d.node l b x j)

def cost (j m : ℕ) : Account :=
  retax l.K (l.J b + j) (d.visit l b x j m).2

def spent (j : ℕ) : Account :=
  ∑ i ∈ Finset.range j, d.cost l b x i (steps (l.J b + i))

/-- Initial value of the account in this leg. -/
def initial : Account :=
  d.spent l true x (l.len true) - d.spent l b x (l.len b)

/-- The account up to this visit. -/
def bill (j m : ℕ) : Account :=
  d.initial l b x + d.spent l b x j + d.cost l b x j m

def label (j m : ℕ) : Mark Z :=
  (d.read b (l.J b + j) (x.1, (d.visit l b x j m).1),
   untax l.K (d.bill l b x j m))

theorem spent_zero : d.spent l b x 0 = 0 := Finset.sum_range_zero _

theorem spent_succ (j : ℕ) :
    d.spent l b x (j + 1) = d.spent l b x j + d.cost l b x j (steps (l.J b + j)) :=
  Finset.sum_range_succ ..

theorem bill_zero (j : ℕ) :
    d.bill l b x j 0 = d.initial l b x + d.spent l b x j := by
  rw [bill, cost, visit, run_zero, retax_zero, add_zero]

theorem label_zero (j : ℕ) :
    d.label l b x j 0 =
      (d.read b (l.J b + j) (d.node l b x j),
       untax l.K (d.initial l b x + d.spent l b x j)) := by
  rw [label, bill_zero]
  rfl

theorem label_step (j m : ℕ) :
    (d.engine.step b).Follows x.1 (d.engine.κ x.1) (d.engine.c x.1)
      b (dy (l.J b + j)) (d.visit l b x j m).1
      (d.label l b x j m) (d.label l b x j (m + 1)) := by
  unfold label bill cost visit
  rw [run_succ]
  exact ⟨rfl, rfl, untax_tick ..⟩

end

/-! ## Flatten and join; the tour -/

def series (x : Inputs P Z) (b : Bool) : ℕ → Mark Z :=
  flat (l.J b) (d.label l b x)

def mark (i : ℕ) (x : Inputs P Z) : Mark Z :=
  l.join (d.series l x) i

def knot (i : ℕ) (x : Inputs P Z) : Knot Z :=
  let b := l.side i
  (flat (l.J b) (d.visit l b x) (l.offset i)).1

/-- Map to endpoint data. -/
def endMap (b : Bool) (x : Inputs P Z) : P × Knot Z :=
  (x.1, d.first l b x)

/-- Inverse, inside the domain. -/
def endInv (s₀ : Ports Z) (b : Bool) : P × Knot Z → Inputs P Z :=
  Function.invFunOn (d.endMap l b) (d.domain s₀)

def tour (s₀ : Ports Z) : Tour P Z where
  endpt := d.first l
  mark := d.mark l
  knot := d.knot l
  back b y := (d.endInv l s₀ b y).2

variable {d l} {s₀ : Ports Z} {x : Inputs P Z}

namespace OK

variable (h : d.OK l s₀ x)
include h

theorem boundary (b : Bool) (j : ℕ) (hj : j < l.len b) :
    d.label l b x j (steps (l.J b + j)) = d.label l b x (j + 1) 0 := by
  rw [label_zero, label, bill, spent_succ, add_assoc, ← Nat.add_assoc]
  have he : d.node l b x (j + 1) = (x.1, d.advance b (l.J b + j) (d.node l b x j)) :=
    Prod.ext rfl ((h.track b).step j hj)
  rw [he]
  exact Prod.ext
    (((h.track b).safe j hj).advance_reduced b ((h.high b).add j)).symm rfl

theorem series_step (b : Bool) {i} (hi : i < l.span b) :
    d.series l x b (i + 1) = d.label l b x (index (l.J b) i) (gap (l.J b) i + 1) :=
  flat_succ _ _ (h.boundary b) (hi.trans_eq (l.span_count b))

theorem terminal (b : Bool) :
    d.series l x b (l.span b) =
      (d.read b l.K (x.1, d.last l b x), untax l.K (d.spent l true x (l.len true))) := by
  rw [series, l.span_count, flat_count, label_zero, h.total_level, initial, sub_add_cancel]
  rfl

theorem join_eq : d.series l x true (l.span true) = d.series l x false (l.span false) := by
  rw [h.terminal, h.terminal]
  exact Prod.ext h.last_join rfl

theorem visit_good (b : Bool) {j m} (hj : j < l.len b) (hm : m ≤ steps (l.J b + j)) :
    Good d.c₀ d.z₀ d.δ (d.engine.c x.1) (d.visit l b x j m).1 :=
  ((h.track b).safe j hj).run_good b ((h.high b).add j) hm

end OK

/-! ### Reading any mark in a genuine block

For the step we know which leg and block to use. The mark may also be
the last one in a leg. To read a mark in a block, take the block of
the previous step (of this leg), or of step 0 for the initial mark. -/

def slot (J i : ℕ) := index J (i - 1)
def position (J i : ℕ) := gap J (i - 1) + (i - (i - 1))

theorem position_le (J i : ℕ) : position J i ≤ steps (J + slot J i) := by
  unfold position slot
  have := gap_lt J (i - 1)
  omega

theorem Fits.slot_lt (h : d.Fits l s₀) (b : Bool) {i} (hi : i ≤ l.span b) :
    slot (l.J b) i < l.len b := by
  have hp : 0 < l.span b := Layout.span_pos.mpr (Nat.sub_pos_iff_lt.mp (h.pos b))
  apply index_lt.mpr
  rw [← l.span_count]
  omega

theorem OK.series_eq (h : d.OK l s₀ x) (b : Bool) {i} (hi : i ≤ l.span b) :
    d.series l x b i = d.label l b x (slot (l.J b) i) (position (l.J b) i) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [slot, position, Nat.succ_sub_one, show i.succ - i = 1 by omega]
    exact h.series_step b hi

/-! ## Analytic bounds -/

namespace Fits

variable (h : d.Fits l s₀) (b : Bool)
include h

theorem level_le {j} (hj : j < l.len b) : l.J b + j ≤ l.K :=
  (Nat.add_le_add_left hj.le _).trans_eq (h.total_level b)

theorem visit_tube {j m} (hj : j < l.len b) (hm : m ≤ steps (l.J b + j)) :
    ∃ y ∈ d.band, Tube d.ρ (fun x => (x.1, (d.visit l b x j m).1))
      (d.p₀, s₀) (d.p₀, y) (17 * d.r) :=
  ⟨_, d.shift_mem (h.ref_mem b hj) hm,
   (d.run_pair_tube b ((h.high b).add j) (h.ref_mem b hj) hm).comp
     (h.node_tube b j) (by est [d.rpos])⟩

theorem cost_ab {j m} (hj : j < l.len b) (hm : m ≤ steps (l.J b + j)) :
    ABound d.ρ (fun x => d.cost l b x j m) (d.p₀, s₀) (d.fee (l.J b + j) * d.r) :=
  retax_ab d.ρpos
    ((h.node_tube b j).post (d.run_cost b ((h.high b).add j) (h.ref_mem b hj) hm)
      (by est [d.rpos])) (h.level_le b hj)

theorem spent_ab {j} (hj : j ≤ l.len b) :
    ABound d.ρ (fun x => d.spent l b x j) (d.p₀, s₀) (d.ρ / 128) :=
  (ABound.sum (fun _ hi => h.cost_ab b ((Finset.mem_range.mp hi).trans_le hj) le_rfl)).mono
    ((h.high b).sum_fee_mul j)

theorem bill_ab {j m} (hj : j < l.len b) (hm : m ≤ steps (l.J b + j)) :
    ABound d.ρ (fun x => d.bill l b x j m) (d.p₀, s₀) d.ρ :=
  ((((h.spent_ab true le_rfl).sub (h.spent_ab b le_rfl)).add (h.spent_ab b hj.le)).add
    (h.cost_ab b hj hm)).mono
      (by est [((h.high b).add j).fee_le, d.ρpos, d.rpos, d.r_lt])

theorem label_ab {j m} (hj : j < l.len b) (hm : m ≤ steps (l.J b + j)) :
    ABound d.ρ (fun x => d.label l b x j m) (d.p₀, s₀) (16 ^ l.K * d.M) := by
  obtain ⟨_, hy, ht⟩ := h.visit_tube b hj hm
  exact ((ht.post (d.read_ab b (h.level_le b hj) (d.band_center hy)) (by est [d.rpos])).prodMk
    (untax_ab d.ρpos (h.bill_ab b hj hm) _)).mono
      (max_le le_rfl (by est [one_le_budget l.K, d.ρ_lt, d.r_lt, d.big]))

theorem mark_ab (i : ℕ) : ABound d.ρ (d.mark l i) (d.p₀, s₀) (16 ^ l.K * d.M) :=
  (h.label_ab _ (h.slot_lt _ (l.frame_le i)) (position_le ..)).congr
    (fun _ hx => (h.ok hx).series_eq _ (l.frame_le i))

end Fits

theorem index_of_lt {l : Layout} {b i} (hi : i < l.span b) :
    index (l.J b) i < l.len b :=
  index_lt.mpr (hi.trans_eq (l.span_count b))

theorem Fits.knot_ab (h : d.Fits l s₀) {i} (hi : i < l.total) :
    ABound d.ρ (d.knot l i) (d.p₀, s₀) d.M := by
  obtain ⟨_, hy, ht⟩ := h.visit_tube _ (index_of_lt (Layout.offset_lt hi)) (gap_lt ..).le
  exact ht.snd.ab_total.mono (by est [d.knot_bound (d.band_center hy), d.small])

/-! ## The full validity properties -/

theorem OK.yaw (h : d.OK l s₀ x) (i : ℕ) : |(d.mark l i x).2.1| < d.δ := by
  rw [mark, Layout.join, h.series_eq _ (l.frame_le i)]
  have hb := h.bill_ab _ (h.slot_lt _ (l.frame_le i)) (position_le ..)
  exact (hb.fst.bound x h.mem).trans_lt (by est [d.inside, d.ρ_lt, d.rpos])

theorem OK.valid (h : d.OK l s₀ x) :
    (d.tour l s₀).Valid d.engine d.p₀ d.z₀ d.δ l x where
  clock := h.first_clock
  start := by
    dsimp only [tour, mark]
    rw [Layout.join_out h.join_eq (Nat.zero_le _), series, flat_zero,
      label_zero, initial, sub_self, spent_zero, zero_add, untax_zero]
    rfl
  finish := by
    dsimp only [tour, mark]
    rw [Layout.join_total, series, flat_zero, label_zero]
    rfl
  terminal := by
    dsimp only [tour, mark]
    rw [Layout.join_out h.join_eq le_rfl, h.terminal]
    exact h.last_z true
  endpt_good b := h.visit_good b (h.pos b) (Nat.zero_le _)
  step i hi := by
    obtain ⟨he₁, he₂⟩ := Layout.join_step h.join_eq hi
    have hj := index_of_lt (Layout.offset_lt hi)
    have hm := gap_lt (l.J (l.side i)) (l.offset i)
    dsimp only [tour, mark, knot, flat]
    rw [l.level_eq, he₁, he₂, h.series_step _ (Layout.offset_lt hi)]
    refine ⟨h.visit_good _ hj hm.le, ?_, d.label_step l _ _ _ _⟩
    have hg := h.visit_good _ hj hm
    rw [visit, run_next] at hg
    exact hg
  yaw i _ := h.yaw i

end Setup

/-!
## Backtracking estimates

Given parameter and either endpoint, the ports are determined; we get a real
antilipschitz estimate for the endpoint map. Since in equal dimensions,
we have a true analytic local inverse. Get a radius and bound for inversion
by the analytic estimate on the map itself and the real conditioning.
-/

open Filter

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Local estimates for the inverse on the image. -/
private theorem inverse {f : E → F} {a : E} {ρ M C δ : ℝ}
    (he : Module.finrank ℝ E = Module.finrank ℝ F)
    (hρ : 0 < ρ) (hC : 0 < C) (hδ : 0 < δ)
    (hf : ABound ρ f a M)
    (hl : ∀ x ∈ ball a ρ, ∀ y ∈ ball a ρ, dist x y ≤ C * dist (f x) (f y))
    (h₁ : 4 * C * δ ≤ ρ / 2)
    (h₂ : 64 * M * C ^ 2 * δ ≤ (ρ / 2) ^ 2) :
    let g := Function.invFunOn f (ball a ρ)
    LeftInvOn g f (ball a ρ) ∧
    ∀ x ∈ ball a (ρ / 2), ABound δ g (f x) (ρ + ‖a‖) ∧
      ∀ y ∈ ball (f x) δ, g y ∈ ball a ρ ∧ f (g y) = y := by
  intro g
  have hi : InjOn f (ball a ρ) := by
    intro x hx y hy h
    exact dist_le_zero.mp ((hl x hx y hy).trans_eq (by rw [h, dist_self, mul_zero]))
  have hg : LeftInvOn g f (ball a ρ) := hi.leftInvOn_invFunOn
  refine ⟨hg, ?_⟩
  intro x hx
  have hr := half_pos hρ
  have hx' : x ∈ ball a ρ := ball_subset_ball (half_le_self hρ.le) hx
  have hf' : ABound (ρ / 2) f x M := hf.move (by est [mem_ball.mp hx])
  obtain ⟨hd, hb⟩ := inverse_bound_of_hasFDerivAt
    (hf'.analyticAt hr).differentiableAt.hasFDerivAt he hC.le
    (Eventually.mono (isOpen_ball.mem_nhds hx') (fun y hy => hl y hy x hx'))
  let k := fun y => rootNear (fun z => f z - y) x
  obtain ⟨hk, heq⟩ := hf'.inverse hr hC hd hb hδ h₁ h₂
  have ht : Tube δ k (f x) x (ρ / 2) := hk.mono (by est [h₁, hρ])
  have hw (y) (hy : y ∈ ball (f x) δ) : k y ∈ ball a ρ :=
    (dist_triangle _ x _).trans_lt (by est [ht.bound hy, mem_ball.mp hx])
  have he (y) (hy : y ∈ ball (f x) δ) : g y = k y :=
    (congrArg g (heq y hy).1.symm).trans (hg (hw y hy))
  refine ⟨(ht.ab_total.congr he).mono ?_, ?_⟩
  · est [mem_ball.mp hx, norm_sub_norm_le x a]
  · intro y hy
    rw [he y hy]
    exact ⟨hw y hy, (heq y hy).1⟩

end

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {d : Setup P Z}

theorem Track.propagate {b J n} {p q x y} (hx : d.Track b J n p x)
    (hy : d.Track b J n q y) :
    dist (p, x n) (q, y n) ≤ 5 ^ n * dist (p, x 0) (q, y 0) ∧
    dist (p, x 0) (q, y 0) ≤ 10 ^ n * dist (p, x n) (q, y n) := by
  suffices ∀ i ≤ n, dist (p, x i) (q, y i) ≤ 5 ^ i * dist (p, x 0) (q, y 0) ∧
      dist (p, x 0) (q, y 0) ≤ 10 ^ i * dist (p, x i) (q, y i) from this n le_rfl
  intro i hi
  induction i with
  | zero => simp only [pow_zero, one_mul, le_refl, and_self]
  | succ i ih =>
    obtain ⟨hf, hb⟩ := ih (Nat.le_of_succ_le hi)
    rw [hx.step i hi, hy.step i hi]
    have hs := hx.safe i hi
    have hs' := hy.safe i hi
    have h := hx.high.add i
    constructor
    · rw [pow_succ', mul_assoc]
      exact (hs.forward b h hs').trans (mul_le_mul_of_nonneg_left hf (by est))
    · rw [pow_succ, mul_assoc]
      exact hb.trans (mul_le_mul_of_nonneg_left (hs.backward b h hs') (by positivity))

variable {l : Layout} {s₀ : Ports Z} {x y : Inputs P Z}

private def startDist (d : Setup P Z) (l : Layout) (b : Bool) (x y : Inputs P Z) :=
  dist (d.endMap l b x) (d.endMap l b y)

private def turnDist (d : Setup P Z) (l : Layout) (b : Bool) (x y : Inputs P Z) :=
  dist (x.1, d.last l b x) (y.1, d.last l b y)

namespace OK

variable (hx : d.OK l s₀ x) (hy : d.OK l s₀ y)
include hx hy

private theorem forward (b : Bool) : d.turnDist l b x y ≤ 5 ^ l.K * d.startDist l b x y :=
  ((hx.track b).propagate (hy.track b)).1.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by est) (Nat.sub_le ..)) dist_nonneg)

private theorem backward (b : Bool) : d.startDist l b x y ≤ 10 ^ l.K * d.turnDist l b x y :=
  ((hx.track b).propagate (hy.track b)).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by est) (Nat.sub_le ..)) dist_nonneg)

private theorem through (b : Bool) :
    d.turnDist l (!b) x y ≤ d.M / d.r * d.turnDist l b x y := by
  rw [turnDist, hx.reflected b, hy.reflected b, Prod.dist_eq]
  have hp : dist x.1 y.1 ≤ d.turnDist l b x y := le_max_left ..
  refine max_le (hp.trans (le_mul_of_one_le_left dist_nonneg ?_)) ?_
  · est [d.big, d.r_lt, d.rpos]
  · exact (d.mirror_ab.lip (by est [d.rpos]) (hx.tip_near b) (hy.tip_near b)).trans
      (mul_le_mul_of_nonneg_right (by est [d.rpos, d.Mpos]) dist_nonneg)

private theorem of_bounds (b : Bool) {r : ℝ}
    (hs : ∀ b', d.startDist l b' x y ≤ r) (ht : d.turnDist l b x y ≤ r) :
    dist x y ≤ r := by
  have ht' : dist (d.last l b x) (d.last l b y) ≤ r := (le_max_right ..).trans ht
  have hz : dist x.2.2 y.2.2 ≤ r := by
    rw [← hx.last_z b, ← hy.last_z b]
    exact (le_max_left ..).trans ((le_max_right ..).trans ht')
  have hc b' : dist (x.2.t b') (y.2.t b') ≤ r := by
    rw [← hx.first_clock, ← hy.first_clock]
    exact (le_max_left ..).trans ((le_max_right ..).trans (hs b'))
  exact max_le ((le_max_left ..).trans ht) (max_le (max_le (hc true) (hc false)) hz)

theorem anti (b : Bool) :
    dist x y ≤ ((d.M / d.r) * 50 ^ l.K) * dist (d.endMap l b x) (d.endMap l b y) := by
  have hM : 1 ≤ d.M / d.r := by est [d.big, d.r_lt, d.rpos]
  have h10 : 1 ≤ (10 : ℝ) ^ l.K := one_le_pow₀ (by est)
  calc
    _ ≤ 10 ^ l.K * (d.M / d.r * d.turnDist l b x y) := by
      have hb : d.turnDist l b x y ≤ d.M / d.r * d.turnDist l b x y :=
        le_mul_of_one_le_left dist_nonneg hM
      refine hx.of_bounds hy b ?_ (hb.trans (le_mul_of_one_le_left
        ((show 0 ≤ d.turnDist l b x y from dist_nonneg).trans hb) h10))
      intro b'
      refine (hx.backward hy b').trans
        (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h10))
      rcases (show b' = b ∨ b' = (!b) by cases b <;> cases b' <;> decide) with rfl | rfl
      · exact hb
      · exact hx.through hy b
    _ ≤ 10 ^ l.K * (d.M / d.r * (5 ^ l.K * d.startDist l b x y)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx.forward hy b) (zero_le_one.trans hM))
        (zero_le_one.trans h10)
    _ = _ := by rw [show (50 : ℝ) = 10 * 5 by est, mul_pow, startDist]; vector

end OK

/-! ### Final analytic bounds -/

private theorem eventual_budget (A c : ℝ) (hc : 0 ≤ c) (hc' : c < 4096)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ K in atTop, A * c ^ K * Tour.radius K ≤ b := by
  have ht : Tendsto (fun K : ℕ => A * (c / 4096) ^ K) atTop (𝓝 0) :=
    mul_zero A ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by est [hc]) (by est [hc'])).const_mul A
  filter_upwards [ht.eventually (ge_mem_nhds hb)] with K h
  change A * _ ≤ b at h
  rwa [div_pow, ← Tour.radius_inv, div_inv_eq_mul, ← mul_assoc] at h

omit [Coord P] [Coord Z] in
private theorem finrank_ports [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] :
    Module.finrank ℝ (Inputs P Z) = Module.finrank ℝ (P × Knot Z) := by
  simp only [Inputs, Ports, Knot, Module.finrank_prod]
  omega

private def costFactor (d : Setup P Z) (K : ℕ) : ℝ := d.M / d.r * 50 ^ K

private structure Large (d : Setup P Z) (K : ℕ) : Prop where
  mark : 16 ^ K * d.M ≤ (Tour.radius K)⁻¹
  first : 4 * d.costFactor K * Tour.radius K ≤ d.ρ / 2
  second : 64 * d.M * (d.costFactor K) ^ 2 * Tour.radius K ≤ (d.ρ / 2) ^ 2

private theorem eventually_large (d : Setup P Z) : ∀ᶠ K in atTop, d.Large K := by
  have hr := half_pos d.ρpos
  filter_upwards [
    eventual_budget d.M 16 (by est) (by est) zero_lt_one,
    eventual_budget (4 * (d.M / d.r)) 50 (by est) (by est) hr,
    eventual_budget (64 * d.M * (d.M / d.r) ^ 2) (50 ^ 2)
      (by est) (by est) (pow_pos hr 2)]
    with K hm h₁ h₂
  constructor
  · rwa [← one_div, le_div_iff₀ (Tour.radius_pos _), mul_comm _ d.M]
  · rwa [costFactor, ← mul_assoc 4]
  · rwa [costFactor, mul_pow, pow_right_comm 50, ← mul_assoc (64 * d.M)]

private theorem costFactor_pos (d : Setup P Z) (K : ℕ) : 0 < d.costFactor K :=
  mul_pos (div_pos d.Mpos d.rpos) (pow_pos (by est) _)

private theorem Fits.bounds (h : d.Fits l s₀) (hK : d.Large l.K) :
    (d.tour l s₀).Bounds (d.p₀, s₀) d.ρ (max d.M (d.ρ + ‖(d.p₀, s₀)‖)) l := by
  have := Coord.finiteDimensional P
  have := Coord.finiteDimensional Z
  have hi (b : Bool) := inverse (f := d.endMap l b) finrank_ports d.ρpos
    (d.costFactor_pos l.K) (Tour.radius_pos l.K) (h.first_ab b)
    (fun _ hx _ hy => (h.ok hx).anti (h.ok hy) b) hK.first hK.second
  refine ⟨fun b => (h.first_ab b).snd.mono (le_max_left ..),
    fun i _ => (h.mark_ab i).mono hK.mark,
    fun _ hj => (h.knot_ab hj).mono (le_max_left ..),
    fun _ hx b => congrArg Prod.snd ((hi b).1 hx), ?_⟩
  intro x hx b
  obtain ⟨ha, hg⟩ := (hi b).2 x hx
  refine ⟨ha.snd.mono (le_max_right ..), ?_⟩
  intro y hy
  obtain ⟨hy', he⟩ := hg y hy
  have he₁ := congrArg Prod.fst he.symm
  have he' : (y.1, (d.tour l s₀).back b y) = d.endInv l s₀ b y :=
    Prod.ext he₁ rfl
  rw [he']
  exact ⟨hy', congrArg Prod.snd he⟩

theorem Base.eventually_bounds {J} (h : d.Base J s₀) :
    ∃ M > 0, ∀ᶠ K in atTop, (d.tour ⟨J, K⟩ s₀).Bounds (d.p₀, s₀) d.ρ M ⟨J, K⟩ :=
  ⟨_, d.Mpos.trans_le (le_max_left ..),
   (h.eventually_fits.and d.eventually_large).mono (fun _ hk => hk.1.bounds hk.2)⟩

end Setup
end Legs
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
