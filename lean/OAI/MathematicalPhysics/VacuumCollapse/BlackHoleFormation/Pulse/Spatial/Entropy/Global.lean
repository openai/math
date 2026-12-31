module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Stokes
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Integrated estimate for a ledger

Turns the local energy-loss bound into global control, given the
pointwise hypotheses of `Ledger.Ready`.

The key bookkeeping for integration: use a pointwise budget with both
energy density and reserve density, discounting the latter so the budget
integrates to at most the energy (up to constants). The loss hypothesis
allows this budget times a price depending on slice scales. The damping and
these scale choices reduce us to Gronwall with an integrable coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

noncomputable section
open scoped SmoothBranching.RealArith

open AP (Q)
open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open MeasureTheory

/-! ## Scalar Gronwall estimate -/

section

open Real

/-- A singular coefficient with primitive bounded on our interval. -/
@[expose] public def omega (x : ℝ) := x ^ (-3/4 : ℝ)

def primitive (x : ℝ) := 4 * x ^ (1/4 : ℝ)

variable {w : Wing}

private theorem gronwall_aux {b : Box} {H : ℝ → ℝ} {x C : ℝ} (hb : b.Ok w)
    (hx : x ∈ b.depths w) (hc : 0 < C)
    (reg : ∀ y ∈ uIcc w.base x, 0 < H y ∧ DifferentiableAt ℝ H y)
    (slope : ∀ y ∈ uIcc w.base x, 0 < y →
      orientation w * deriv H y ≤ C * (omega y * H y)) :
    |H x| ≤ exp (C * primitive (7/5)) * |H w.base| := by
  let P y := orientation w * log (H y) - C * primitive y
  have depth y (hy : y ∈ uIcc w.base x) := hb.depth_mem (uIcc_subset_uIcc_left hx hy)
  have anti : AntitoneOn P (uIcc w.base x) := by
    have prim : Continuous primitive :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => .inr (by norm_num)))
    have d y hy := (reg y hy).2.hasDerivAt.log (reg y hy).1.ne'
    have pos y (hy : y ∈ interior (uIcc w.base x)) : 0 < y := by
      rw [uIcc, interior_Icc] at hy
      exact (le_min (depth _ left_mem_uIcc).1 (depth _ right_mem_uIcc).1).trans_lt hy.1
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun y hy => (((d y hy).continuousAt.const_mul _).sub
        (prim.continuousAt.const_mul _)).continuousWithinAt)
      (f' := fun y => orientation w * (deriv H y / H y) - C * omega y) ?_ ?_
    · intro y hy
      have q : HasDerivAt primitive (omega y) y := by
        refine ((Real.hasDerivAt_rpow_const (.inl (pos y hy).ne')).const_mul 4).congr_deriv ?_
        rw [← mul_assoc, omega]
        norm_num
      exact (((d y (interior_subset hy)).const_mul _).sub (q.const_mul _)).hasDerivWithinAt
    · intro y hy
      rw [sub_nonpos, ← mul_div_assoc, div_le_iff₀ (reg y (interior_subset hy)).1, mul_assoc]
      exact slope y (interior_subset hy) (pos y hy)
  have cost y hy : primitive y ∈ Icc 0 (primitive (7/5)) :=
    let ⟨a, b⟩ := depth y hy
    ⟨by unfold primitive; positivity,
      mul_le_mul_of_nonneg_left (rpow_le_rpow a b (by norm_num)) (by norm_num)⟩
  have r := cost _ right_mem_uIcc
  have l := cost _ left_mem_uIcc
  rw [← exp_log (abs_pos.mpr (reg _ right_mem_uIcc).1.ne'),
    ← exp_log (abs_pos.mpr (reg _ left_mem_uIcc).1.ne'),
    ← exp_add, exp_le_exp, log_abs, log_abs]
  cases w with
  | past =>
    have le := anti left_mem_uIcc right_mem_uIcc (hb.depth_mem hx).1
    simp only [P, orientation] at le
    rarith [le, hc * r.2, hc * l.1]
  | future =>
    rw [hb.future_depths] at hx
    have le := anti right_mem_uIcc left_mem_uIcc hx.2
    simp only [P, orientation] at le
    rarith [le, hc * l.2, hc * r.1]

/-- If log H can grow at most like ω up to constants, then H is controlled
by the initial value up to constants. -/
private theorem gronwall {b : Hy Box} {x : Hy ℝ} {H : Hy (ℝ → ℝ)}
    (hb : Ev (b.Ok w)) (hx : Ev (x ∈ b.depths w))
    (reg : ∀ y : Hy ℝ, Ev (y ∈ uIcc w.base x) → Ev (0 < H y ∧ DifferentiableAt ℝ H y))
    (slope : ∀ y : Hy ℝ, Ev (y ∈ uIcc w.base x) →
      Ev (0 < y) → Ev (0 ≤ orientation w * deriv H y) →
      orientation w * deriv H y ≲ omega y * H y) :
    H x ≲ H w.base := by
  have r : Ev (∀ y ∈ uIcc w.base x, 0 < H y ∧ DifferentiableAt ℝ H y) :=
    ev_forall.mpr fun y => ev_imp.mpr (reg y)
  obtain ⟨C, hc, le⟩ := uniformizeBound
    (fun y => y ∈ uIcc w.base x ∧ 0 < y ∧ 0 ≤ orientation w * deriv H y)
    (fun y => orientation w * deriv H y) (fun y => omega y * H y)
    (fun y hy => slope y hy.left hy.right.left hy.right.right)
  refine .of_at (exp (C * primitive (7/5))) ?_
  filter_upwards [hb, hx, r, le] with _ hb hx r le
  refine gronwall_aux hb hx hc r (fun y hy hp => ?_)
  have pos : 0 < omega y * H y := mul_pos (rpow_pos_of_pos hp _) (r y hy).1
  rcases le_total (orientation w * deriv H y) 0 with u | v
  · exact u.trans (mul_pos hc pos).le
  · rw [← abs_of_nonneg v, ← abs_of_pos pos]
    exact le y ⟨hy, hp, v⟩

end

@[expose] public section
open scoped SmoothBranching.Ultra.Grow

/-! ## Per-slice accounting -/

namespace Ledger

variable {w : Wing}

section
variable (l : Ledger w) (b : Box)

/-- Energy for bootstrap. -/
def energy (M x : ℝ) := slice w b x l.core + M^2

/-- Shifted flux. -/
def flux (M x : ℝ) := slice w b x (l.j .depth) + M^2

def stock (x : ℝ) := slice w b x l.reserve
def bill (x : ℝ) := slice w b x l.loss

/-- Regularity on one slice. Does not need smallness or coercivity. -/
structure Layer (M x : ℝ) : Prop where
  pos : 0 < M
  start : 0 ≤ b.lo
  box : b.Ok w
  depth : x ∈ b.depths w
  reg : ∀ z ∈ slab w b x, l.Regular (atLayer x z)

/-- Additionally assumes a good current. Used while the bootstrap holds. -/
structure Sound (M x : ℝ) : Prop extends Layer l b M x where
  ok : ∀ z ∈ slab w b x, l.OK (atLayer x z)
end

variable {l : Ledger w} {p : Pt} {b : Box} {x M : ℝ}

namespace Layer

variable (h : l.Layer b M x)
include h

theorem wide : b.lo ≤ b.right w x := (h.box.right_gt h.depth).le
theorem nonneg : 0 ≤ x := (h.box.depth_mem h.depth).1

theorem reserve : SumsTo w b x l.reserve (l.stock b x) :=
  .of_cont h.wide fun z hz => (h.reg z hz).reserve.continuousAt

theorem core : SumsTo w b x l.core (slice w b x l.core) :=
  .of_cont h.wide fun z hz => (h.reg z hz).cd.continuousAt

theorem cont : ContinuousAt (l.energy b M) x :=
  (slice_diff h.box h.depth (fun z hz => (h.reg z hz).cd)).continuousAt.add
    continuousAt_const

theorem stock_nonneg : 0 ≤ l.stock b x :=
  h.reserve.nonneg fun z hz => (h.reg z hz).nonneg

theorem core_nonneg : 0 ≤ slice w b x l.core :=
  h.core.nonneg fun z hz => (h.reg z hz).core_nonneg h.nonneg

theorem baseline : M^2 ≤ l.energy b M x :=
  le_add_of_nonneg_left h.core_nonneg

theorem stock_le : x * l.stock b x ≤ l.energy b M x :=
  ((h.reserve.mul _).le h.core (fun z hz => (h.reg z hz).le)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

end Layer

namespace Sound

variable (h : l.Sound b M x)
include h

theorem bill : SumsTo w b x l.loss (l.bill b x) :=
  .of_cont h.wide (fun z hz => (h.reg z hz).loss (h.ok z hz))

theorem compare :
    l.energy b M x ≤ 5 * l.flux b M x ∧ l.flux b M x ≤ 2 * l.energy b M x := by
  have depth : SumsTo w b x (l.j .depth) (slice w b x (l.j .depth)) :=
    .of_cont h.wide fun z hz => ((h.ok z hz).cd _).continuousAt
  rw [energy, flux]
  constructor
  · rarith [h.core.le (depth.mul 5) (fun z hz => (h.ok z hz).lo), sq_nonneg M]
  · rarith [depth.le (h.core.mul 2) (fun z hz => (h.ok z hz).hi), sq_nonneg M]

theorem diff : DifferentiableAt ℝ (l.flux b M) x :=
  (slice_diff h.box h.depth (fun z hz => (h.ok z hz).cd .depth)).add_const _

theorem edge (hx : 0 < x) {z : Tang} (hz : z ∈ slab w b x) :
    l.j .time (atLayer x z) ≤ 10 * x⁻¹ * l.j .depth (atLayer x z) := by
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc, mul_left_comm x (10 : ℝ), mul_inv_cancel₀ hx.ne', mul_one]
  have le : x * _ ≤ _ := (h.reg z hz).le
  rarith [le, (h.ok z hz).lo, (h.reg z hz).core_nonneg hx.le, (h.ok z hz).time * hx.le]

/-- Flux derivative with a damping term on the left. -/
theorem slope {I : ℝ} (hI : 0 ≤ I)
    (left : w = .past → ∀ q ∈ shell, l.reserve ((b.lo, x), q) ≤ I) :
    orientation w * deriv (l.flux b M) x + l.stock b x / 8 ≤
      l.bill b x + volume.real shell * I := by
  have le := l.j.deriv_le h.box h.depth (fun z hz => (h.ok z hz).cd)
    (fun z hz => (h.ok z hz).nonneg)
    (by rintro rfl z hz; exact h.edge (h.box.future_pos h.depth) hz) hI
    (fun e q hq => (h.ok (b.lo, q) ⟨left_mem_Icc.mpr h.wide, hq⟩).time.trans (left e q hq))
  have div := SumsTo.of_cont h.wide (fun z hz => (h.ok z hz).cd.continuous_div)
  have int := ((div.mul (orientation w)).add (h.reserve.mul 8⁻¹)).le h.bill
    (fun z _ => by rw [← div_eq_inv_mul]; exact le_max_left ..)
  unfold flux
  rw [deriv_add_const]
  rarith [le, int]

end Sound
end Ledger

/-! ## Slice scales and absorption -/

/-- Inverse square root of the weight (cost of the good part). -/
def height (w : Wing) (x : ℝ) := x ^ (-w.a / 2)

namespace Ledger

variable {w : Wing}
section
variable (l : Ledger w) (b : Box) (M x : ℝ)

/-- Extra cost for the bad component. -/
def badCost := √(1 + l.stock b x / l.energy b M x)

/-- Pointwise budget, to be used where p.x = x. -/
def budget (p : Pt) := l.core p + (l.badCost b M x ^ 2)⁻¹ * l.reserve p + M^2 * tail p

/-- Rate at which this budget may be incurred. Here ε is small. -/
def price (ε : ℝ) := height w x + (ε + (l.badCost b M x)⁻¹) * (l.badCost b M x)^2
end

theorem Regular.budget_nonneg {p : Pt} {l : Ledger w} (h : l.Regular p)
    (hx : 0 ≤ p.x) (b : Box) (M x : ℝ) : 0 ≤ l.budget b M x p :=
  add_nonneg (add_nonneg (h.core_nonneg hx)
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) h.nonneg))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

abbrev Slice (l : Hy (Ledger w)) (b : Hy Box) (M x : Hy ℝ) := Ev (l.Layer b M x)

namespace Slice

variable {l : Hy (Ledger w)} {b : Hy Box} {M x ε : Hy ℝ}
    (h : Slice l b M x)
include h

local notation "E" => l.energy b M x
local notation "S" => l.stock b x
local notation "K" => l.badCost b M x
local notation "H" => height w x

theorem baseline : M^2 ≲ E := .of_le (.of_forall (sq_nonneg _)) (h.mono Layer.baseline)
theorem pos : Ev (0 < E) := h.mono fun h => (pow_pos h.pos _).trans_le h.baseline
theorem stock_nonneg : Ev (0 ≤ S) := h.mono Layer.stock_nonneg
theorem x_nonneg : Ev (0 ≤ x) := h.mono Layer.nonneg

theorem x_bdd : x ≲ 1 :=
  (Bound.of_le h.x_nonneg (h.mono fun h => (h.box.depth_mem h.depth).2)).trans (.const _)

private theorem k_eq : Ev (0 < K) ∧ K^2 ≐ 1 + S/E := by
  unfold badCost
  ugrow [h.stock_nonneg, h.pos]

theorem k_pos : Ev (0 < K) := h.k_eq.1
theorem k_large : 1 ≲ K := by ugrow [h.k_eq, h.stock_nonneg, h.pos]

theorem k_le : x * K^2 ≲ 1 := by
  ugrow [h.k_eq, h.x_nonneg, h.stock_nonneg, h.pos, h.x_bdd, h.mono Layer.stock_le]

theorem xk : x * K ≲ 1 := by ugrow [h.k_le, h.k_large]

theorem weight_eq : Ev (0 < H) ∧ 1 ≲ H ∧ weight w x * H^2 ≐ 1 := by
  cases w with
  | past => simp only [height, weight, Wing.a]; ugrow [h.x_nonneg]
  | future =>
    have xp : Ev (0 < x) := h.mono fun h => h.box.future_pos h.depth
    simp only [height, weight, Wing.a]
    ugrow [xp, h.x_bdd]

theorem price_pos (he : Ev (0 < ε)) : Ev (0 < l.price b M x ε) := by
  unfold price
  ugrow [he, h.k_pos, h.weight_eq.1]

theorem tail_bound : slice w b x tail ≲ 1 :=
  (Bound.of_le
    (h.mono fun h => (sums_tail h.wide).nonneg fun _ _ => sq_nonneg _)
    (h.mono fun h => slice_tail_le h.start)).trans (.const _)

/-- The reserve portion was chosen to have the correct integral. -/
theorem budget :
    ∃ P : Hy ℝ, Ev (SumsTo w b x (l.budget b M x) P) ∧ P ≲ E := by
  refine ⟨_, h.mono fun r =>
    (r.core.add (r.reserve.mul _)).add ((sums_tail r.wide).mul _), Bound.add (.add ?_ ?_) ?_⟩
  · exact .of_le (h.mono Layer.core_nonneg)
      (.of_forall (le_add_of_nonneg_right (sq_nonneg _)))
  · ugrow [h.k_eq, h.pos, h.stock_nonneg]
  · ugrow [h.baseline, h.tail_bound]

/-- Absorb the reserve term of the bill. -/
theorem absorb {y left : Hy ℝ}
    (hx : Ev (0 < x)) (he : ε ≺ 1) (hy : Ev (0 ≤ y))
    (slope : Ev (y + S/8 ≤ l.bill b x + left)) (hl : left ≲ E)
    (bill : l.bill b x ≲ l.price b M x ε * E) :
    y ≲ omega x * E := by
  have hh : H ≲ omega x := by
    cases w <;> simp only [height, omega, Wing.a] <;> ugrow [hx, h.x_bdd]
  have kk : K ≲ omega x := by unfold omega; ugrow [hx, h.x_bdd, h.k_le]
  have large := h.k_large.trans kk
  -- bill ≲ ω E + |ε| S, since K² E ≈ E+S. Thus it's either affordable
  -- or absorbable into S.
  have dichotomy : l.bill b x ≲ omega x * E ∨ l.bill b x ≺ S := by
    unfold price at bill
    ugrow [bill, hh, kk, large, he, h.k_eq, h.pos]
  ugrow [dichotomy, h.stock_nonneg, hy, slope, hl, large]

end Slice
end Ledger

/-! ## The global estimate -/

namespace Ledger

/-- Pointwise information sufficient for the bootstrap.
The last hypothesis, controlling loss while the energy is under
the ceiling, calls for a bound with a price times a pointwise budget.
Since the price depends only on the slice and the budget integrates
to O(energy), this leads to absorption. -/
structure Ready (w : Wing) (b : Hy Box) (l : Hy (Ledger w)) (M ε : Hy ℝ) : Prop where
  box : Ev (b.Ok w ∧ 0 ≤ b.lo)
  range : Ev (0 < ε ∧ 0 < M)
  tiny : ε ≺ 1
  regular {p : Hy Pt} : Here w b p → Ev (l.Regular p)
  base {p : Hy Pt} : Here w b p → Ev (p.x = w.base) → l.core p ≲ M^2 * tail p
  left {p : Hy Pt} : w = .past → Here w b p → Ev (p.t = b.lo) → l.reserve p ≲ M^2
  live {p : Hy Pt} : Here w b p → Slice l b M p.x → Ev (l.energy b M p.x ≤ (M/ε)^2) →
    Ev (l.OK p) ∧ (Ev (0 < p.x) → l.loss p ≲ l.price b M p.x ε * l.budget b M p.x p)

variable {w : Wing} {b : Hy Box} {l : Hy (Ledger w)} {M ε x : Hy ℝ}

namespace Ready
open SmoothBranching

variable (h : Ready w b l M ε)
include h

theorem layer (hx : Ev (x ∈ b.depths w)) : Slice l b M x := by
  have reg : Ev (∀ z ∈ slab w b x, l.Regular (atLayer x z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      h.regular ((hx.and hz).mono fun r => slab_mem r.1 r.2)
  filter_upwards [h.range, h.box, hx, reg] with _ r hb hx reg
  exact ⟨r.2, hb.2, hb.1, hx, reg⟩

private theorem energy_base : l.energy b M w.base ≲ M^2 := by
  have hx : Ev (w.base ∈ b.depths w) := .of_forall left_mem_uIcc
  have lay := h.layer hx
  have cost : M^2 * slice w b w.base tail ≲ M^2 := by ugrow [lay.tail_bound]
  unfold energy
  refine Bound.add ((sums_bound (lay.mono Layer.core)
    (lay.mono fun r => (sums_tail r.wide).mul (M^2)) ?_).trans cost) .rfl
  exact fun z hz =>
    ⟨.of_forall (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      h.base (hz.mono (slab_mem left_mem_uIcc)) (.of_forall rfl)⟩

private theorem incoming (hs : Ev (l.Sound b M x)) :
    ∃ I : Hy ℝ, I ≲ M^2 ∧
      Ev (0 ≤ I ∧ (w = .past → ∀ q ∈ shell, l.reserve ((b.lo, x), q) ≤ I)) := by
  have cost (q : Hy Q) (hq : Ev (w = .past ∧ q ∈ shell)) :
      l.reserve ((b.lo, x), q) ≲ M^2 := by
    refine h.left (ev_const.mp hq.left) ?_ (.of_forall rfl)
    filter_upwards [hs, hq] with _ hs hq
    exact slab_mem hs.depth (z := (b.lo, q)) ⟨left_mem_Icc.mpr hs.wide, hq.2⟩
  obtain ⟨C, hc, le⟩ := uniformizeBound (fun q => w = .past ∧ q ∈ shell)
    (fun q => l.reserve ((b.lo, x), q)) (fun _ => M^2) cost
  refine ⟨C * |M^2|, Bound.rfl.abs.const_mul C, ?_⟩
  filter_upwards [le] with _ le
  exact ⟨mul_nonneg hc.le (abs_nonneg _),
    fun w q hq => (le_abs_self _).trans (le q ⟨w, hq⟩)⟩

private theorem sound (hx : Ev (x ∈ b.depths w ∧ l.energy b M x ≤ (M/ε)^2)) :
    Ev (l.Sound b M x) := by
  have lay := h.layer hx.left
  have ok : Ev (∀ z ∈ slab w b x, l.OK (atLayer x z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (h.live ((hx.left.and hz).mono fun r => slab_mem r.1 r.2) lay hx.right).1
  filter_upwards [lay, ok] with _ lay ok
  exact ⟨lay, ok⟩

private theorem slope (hx : Ev (x ∈ b.depths w ∧ l.energy b M x ≤ (M/ε)^2))
    (xp : Ev (0 < x)) (hy : Ev (0 ≤ orientation w * deriv (l.flux b M) x)) :
    orientation w * deriv (l.flux b M) x ≲ omega x * l.energy b M x := by
  have hs := h.sound hx
  have lay := h.layer hx.left
  obtain ⟨I, i_bound, i_ok⟩ := h.incoming hs
  have left : volume.real shell * I ≲ l.energy b M x :=
    (i_bound.const_mul _).trans lay.baseline
  refine lay.absorb xp h.tiny hy ?_ left ?_
  · filter_upwards [hs, i_ok] with _ hs hi
    exact hs.slope hi.1 hi.2
  · obtain ⟨P, sums, bound⟩ := lay.budget
    refine (sums_bound (hs.mono Sound.bill)
      (sums.mono fun s => s.mul (l.price b M x ε)) ?_).trans (.mul .rfl bound)
    intro z hz
    refine ⟨?_, (h.live ((hx.left.and hz).mono fun r => slab_mem r.1 r.2) lay hx.right).2 xp⟩
    filter_upwards [hz, lay, lay.price_pos h.range.left] with _ hz lay pos
    exact mul_nonneg pos.le ((lay.reg z hz).budget_nonneg lay.nonneg ..)

/-- The global energy bound. -/
theorem bound (hx : Ev (x ∈ b.depths w)) :
    l.energy b M x ≲ M^2 := by
  have cont : Ev (ContinuousOn (l.energy b M) (b.depths w)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (h.layer hx).mono fun s => s.cont.continuousWithinAt
  have high : M^2 ≺ (M/ε)^2 := by ugrow [h.tiny, h.range]
  refine Budget.bound_base.mp <| Billing.bootstrap cont (Budget.bound_base.mpr h.energy_base)
    (by ugrow [h.range]) (fun low => high (Budget.bound_base.mp low)) ?_ hx

  -- Remains to control the energy while it's under the ceiling.
  intro x hx safe
  have ok (y : Hy ℝ) (hy : Ev (y ∈ uIcc w.base x)) :
      Ev (y ∈ b.depths w ∧ l.energy b M y ≤ (M/ε)^2) := by
    filter_upwards [hx, safe, hy] with _ hx hs hy
    exact ⟨uIcc_subset_uIcc_left hx hy, hs y hy⟩
  have cmp (y : Hy ℝ) (hy : Ev (y ∈ uIcc w.base x)) :
      l.energy b M y ≐ l.flux b M y ∧ Ev (0 < l.flux b M y) := by
    have hs := h.sound (ok y hy)
    ugrow [hs.mono Sound.compare, (h.layer (ok y hy).left).pos]
  have bx := cmp x (.of_forall right_mem_uIcc)
  have ba := cmp w.base (.of_forall left_mem_uIcc)
  -- Thus we can propagate control via the (shifted) flux.
  exact Budget.bound_base.mpr <| bx.1.1.trans <| Bound.trans
    (gronwall h.box.left hx
      (fun y hy => (cmp y hy).2.and ((h.sound (ok y hy)).mono Sound.diff))
      (fun y hy p r => (h.slope (ok y hy) p r).trans (.mul .rfl (cmp y hy).1.1)))
    (ba.1.2.trans h.energy_base)

end Ready
end Ledger

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
