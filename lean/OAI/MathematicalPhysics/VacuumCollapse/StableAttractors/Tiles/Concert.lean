module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Rows

import Mathlib.Analysis.Normed.Module.Normalize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Path pricing of tile products

The product part of Outer.2. We take as black boxes the codec
construction, seam properties (`Sound`), and arbitrary-target
estimate on one short step (`Desk.Deals`).

* Weighted step: `Rows.layer` (layer cake as in the manuscript).
* Price the masses by future possibilities (`Game.weight`). This lets us
  handle the three-block variant with just scalar multiplicative estimates
  for **total bill**; see `diag`, `cross` and `step`.
* `product`: target energy by source energy, with the required growth
  price (and a discounted error, discount limited only by the accuracy
  in Deals). Iterate boundedly many steps for each fixed k, on a
  log-length window.
* `relay`: statement in power bounds.
* `sendBound`, `sendTail`: both product claims follow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

noncomputable section
open scoped Price
set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
## Weighted row estimate

Measure-theoretic substitute for the graph truncation in Outer.2:
upper bounds for propagation into *arbitrary sets* of cells, converted to
weighted inequalities by a layer-cake argument. We track additive errors,
small to arbitrary polynomial order, through this conversion.
-/

section

section
variable {I J : Type} {m : J → ℝ} {r : I → J → Prop} {n : I → ℝ} {ε : ℝ}

lemma Rows.layerFin (h : Rows m r n ε) (he : 0 ≤ ε) (s : Finset J)
    (w : J → ℝ) {p : I → ℝ} {P : ℝ} (hp : HasSum p P) (nn : ∀ i, 0 ≤ p i)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ j ∈ s, w j ∈ Set.Icc 0 B)
    (pay : ∀ j ∈ s, ∀ i, r i j → w j * n i ≤ p i) :
    ∑ j ∈ s, w j * m j ≤ P + B * ε := by
  classical
  induction s using Finset.strongInductionOn generalizing w p P B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rempty | hne
    · rw [rempty, Finset.sum_empty]
      exact add_nonneg (hasSum_le nn hasSum_zero hp) (mul_nonneg hB he)
    obtain ⟨a, ha, hlo⟩ := Finset.exists_min_image s w hne
    obtain ⟨ha0, haB⟩ := hw a ha

    obtain ⟨f, x, hf, hm, bound⟩ := h s
    -- Remove base layer of height w a; lower input payments by w a * f.
    have recu : ∑ j ∈ s, (w j - w a) * m j ≤ (P - w a * x) + (B-w a) * ε := by
      rw [← Finset.add_sum_erase _ _ ha, sub_self, zero_mul, zero_add]
      refine ih _ (Finset.erase_ssubset ha) (fun j => w j - w a)
        (hp.sub (hf.mul_left _)) ?_ (sub_nonneg.mpr haB) ?_ ?_
      · intro i
        apply sub_nonneg.mpr
        rcases lt_or_ge 0 (f i) with pos | neg
        · obtain ⟨j, hj, hr⟩ := (bound i).2 pos
          exact (mul_le_mul (hlo j hj) (bound i).1 pos.le (hw j hj).1).trans (pay j hj i hr)
        · exact (mul_nonpos_of_nonneg_of_nonpos ha0 neg).trans (nn i)
      · intro j hj
        have hj := Finset.mem_of_mem_erase hj
        exact ⟨sub_nonneg.mpr (hlo j hj), sub_le_sub_right (hw j hj).2 _⟩
      · intro j hj i hr
        have hj := Finset.mem_of_mem_erase hj
        rw [sub_mul]
        exact sub_le_sub (pay j hj i hr) (mul_le_mul_of_nonneg_left (bound i).1 ha0)
    have calc1 := mul_le_mul_of_nonneg_left hm ha0
    rw [mul_add] at calc1
    rw [sub_mul, sub_add_sub_comm] at recu
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at recu
    have last := add_le_add recu calc1
    rw [sub_add_cancel, sub_add_cancel] at last
    exact last

/-- Weighted inequality from arbitrary-rows inequalities. No measurable
structure is needed: do layer cake on a finite subset of output cells.
The weight times each possible offer on an edge must fit a payment at the
input endpoint. -/
lemma Rows.layer (h : Rows m r n ε) (he : 0 ≤ ε)
    {w : J → ℝ} {M : ℝ} (hm : HasSum (fun j => w j * m j) M)
    {p : I → ℝ} {P : ℝ} (hp : HasSum p P) (nn : ∀ i, 0 ≤ p i)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ j, w j ∈ Set.Icc 0 B)
    (pay : ∀ j i, r i j → w j * n i ≤ p i) :
    M ≤ P + B * ε :=
  le_of_tendsto' hm (fun s => h.layerFin he s w hp nn hB (fun j _ => hw j) (fun j _ => pay j))

end

/-!
## Dynamic prices for a chain of tile steps

Diagonal and frequency prices are suprema over possible future visits,
within our time cost horizon; we can also give an extra rebate off a
target set. Charging tile masses in the combined price permits ordinary
scalar iteration (no matrix truncation). The distinction between
the two kinds of prices matters: the frequency surcharge can be large,
but when passing to a different block we need not pay it anew.
-/

open Fourth.Ultra

/-- Power for maximum price (on norms, so half the power for masses). -/
@[expose] public def premium (l : Lane) (n : ℕ) := (n:ℝ) * (l.toll+1) + 1

/-- Required Deals accuracy exponent with off-target discount v^(-L). -/
@[expose] public def tolerance (l : Lane) (n : ℕ) (L : ℝ) := 10 + 2*premium l n + L

/-- Amid given future possibilities, the supremal increment in u plus a payoff. -/
def score (s : Set Node) (u pay : Node → ℝ) (x : Node) :=
  sSup ((fun y => u y + pay y) '' s) - u x

structure ScoreAt (s : Set Node) (u pay : Node → ℝ) (x : Node) (c : ℝ) : Prop where
  mem : x ∈ s
  cap : ∀ y ∈ s, u y - u x ≤ c
  neg : ∀ y, pay y ≤ 0

namespace ScoreAt

variable {s : Set Node} {u pay : Node → ℝ} {x : Node} {c : ℝ} (h : ScoreAt s u pay x c)
include h

lemma bdd : BddAbove ((fun y => u y + pay y) '' s) :=
  ⟨c + u x, by
    rintro _ ⟨y, hy, rfl⟩
    exact (add_le_of_nonpos_right (h.neg _)).trans (sub_le_iff_le_add.mp (h.cap y hy))⟩

lemma low : pay x ≤ score s u pay x := by
  rw [score, le_sub_iff_add_le, add_comm]
  exact le_csSup h.bdd ⟨x, h.mem, rfl⟩

lemma upper {b : ℝ} (hb : ∀ y ∈ s, pay y ≤ b) : score s u pay x ≤ c + b := by
  rw [score, sub_le_iff_le_add, add_right_comm]
  refine csSup_le ((Set.nonempty_of_mem h.mem).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact add_le_add (sub_le_iff_le_add.mp (h.cap y hy)) (hb y hy)

lemma hi : score s u pay x ≤ c := by
  simpa only [add_zero] using h.upper (fun _ _ => h.neg _)

lemma future {t y} (hy : ScoreAt t u pay y c) (sub : t ⊆ s) :
    score t u pay y + (u y - u x) ≤ score s u pay x := by
  rw [score, score, sub_add_sub_cancel]
  exact sub_le_sub_right (csSup_le_csSup h.bdd ((Set.nonempty_of_mem hy.mem).image _)
    (Set.image_mono sub)) _

end ScoreAt

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ℝ} {d : Desk ι v}

local notation "P[" x "]" => (v ^ (x : ℝ))
open Set

omit [DecidableEq ι] in
lemma mask_all {v} (x : Score ι v) : mask Set.univ x = x :=
  Only.fixed (fun _ t ht => (ht (Set.mem_univ t)).elim)

omit [DecidableEq ι] in
lemma sq_mask (x : Score ι v) (A) :
    ‖mask A x‖^2 = ∑ e, area A (Rapid.part e x) := by
  refine (Rapid.size_pi_sq (mask A x) 0).trans ?_
  simp only [part_mask]
  rfl

/-- Sufficient largeness for the pricing arithmetic. -/
structure Room (v : ℝ) (n : ℕ) (l : Lane) : Prop where
  log : 10 ≤ Real.log v
  count : 2 * (n:ℝ) ≤ v
  freq : 2 * (n:ℝ) * l.freq ≤ v
  rate : 4 * |2 * l.rate n| ≤ v

/-- Pricing window, target, and path estimates. -/
structure Game (d : Desk ι v) where
  lo : ℝ
  hi : ℝ
  target : Set (Index v)
  L : ℝ
  nn : 0 ≤ L
  l : Lane
  ready : d.Ready
  room : Room v d.n l
  caps : ∀ e x y, Reach v d.s e x y → lo ≤ x.1 → y.1 ≤ hi →
    (∀ b, d.F.pot e b y.1 y.2 - d.F.pot e b x.1 x.2 ≤
      l.diagonal * (y.1-x.1) + Real.log v) ∧
    lf y.2 - lf x.2 ≤ l.freq * (y.1-x.1) + (l.toll+1)*Real.log v

namespace Game

variable (g : Game d)

abbrev Ok (t : ℝ) := t ∈ Icc g.lo g.hi
abbrev rate := 2 * g.l.rate d.n
abbrev cap := 2 * premium g.l d.n
abbrev cost := tolerance g.l d.n g.L

def future (e : Bool) (x : Node) :=
  {y | Reach v d.s e x y ∧ y.1 ≤ g.hi}

open Classical in
def pay (x : Node) :=
  if x ∈ (fun j => (g.hi, spot j)) '' g.target then 0 else Real.log v * (-g.L)

def fr (x : Node) := 2 * d.n * (lf x.2 - g.l.freq * x.1)
def dg (e : Bool) (b : Block) (x : Node) :=
  2 * (d.F.pot e b x.1 x.2 - g.l.diagonal * x.1)

def frCap := 2 * d.n * ((g.l.toll+1) * Real.log v)

def sf (e : Bool) (x : Node) := score (g.future e x) g.fr g.pay x
def sd (e : Bool) (b : Block) (x : Node) :=
  score (g.future e x) (g.dg e b) (fun _ => 0) x

/-- Dynamic price. `fr` and `dg` are potentials for frequency and diagonal
log-growth (net of the lane rate); `sf`, `sd` their future scores. Use
frequency score also to incorporate a discount (payoff `pay`) off target;
hence extra savings anywhere that can't feed the target (`discount`).
Log price = `sf` + `sd`. -/
def weight (t : ℝ) (e : Bool) (b : Block) (i : Index v) :=
  Real.exp (g.sf e (t, spot i) + g.sd e b (t, spot i))

include g in
lemma large : Large v := g.ready.large

lemma rebate (x : Node) : g.pay x ∈ Icc (Real.log v * (-g.L)) 0 := by
  have : Real.log v * (-g.L) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg g.large.1.le) (neg_nonpos.mpr g.nn)
  unfold pay; split
  · exact ⟨this, le_rfl⟩
  · exact ⟨le_rfl, this⟩

variable {x : Node} {e : Bool} {b : Block} {i : Index v} {t u : ℝ}

lemma fr_ok (hx : g.Ok x.1) :
    ScoreAt (g.future e x) g.fr g.pay x g.frCap where
  mem := ⟨.refl, hx.2⟩
  cap y hy := by
    unfold fr frCap
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [(g.caps e x y hy.1 hx.1 hy.2).2]
  neg y := (g.rebate y).2

lemma dg_ok (hx : g.Ok x.1) :
    ScoreAt (g.future e x) (g.dg e b) (fun _ => 0) x (2 * Real.log v) where
  mem := ⟨.refl, hx.2⟩
  cap y hy := by
    unfold dg
    linarith only [(g.caps e x y hy.1 hx.1 hy.2).1 b]
  neg _ := le_rfl

lemma nonneg : 0 ≤ g.weight t e b i := (Real.exp_pos _).le

lemma low (ht : g.Ok t) : Real.exp (g.pay (t, spot i)) ≤ g.weight t e b i :=
  Real.exp_le_exp.mpr <| add_zero (g.pay (t, spot i)) ▸ add_le_add (g.fr_ok ht).low (g.dg_ok ht).low

lemma floor (ht : g.Ok t) : P[-g.L] ≤ g.weight t e b i := by
  rw [Real.rpow_def_of_pos g.large.pos]
  exact (Real.exp_le_exp.mpr (g.rebate _).1).trans (g.low ht)

lemma cap_eq : P[g.cap] = Real.exp (g.frCap + 2 * Real.log v) := by
  rw [Real.rpow_def_of_pos g.large.pos]
  congr 1
  unfold cap premium frCap
  ring

lemma bound (ht : g.Ok t) : g.weight t e b i ≤ P[g.cap] := by
  rw [g.cap_eq]
  exact Real.exp_le_exp.mpr (add_le_add (g.fr_ok ht).hi (g.dg_ok ht).hi)

lemma discount (ht : g.Ok t)
    (h : ∀ j ∈ g.target, ¬ Reach v d.s e (t, spot i) (g.hi, spot j)) :
    g.weight t e b i ≤ P[g.cap] * P[-g.L] := by
  rw [g.cap_eq, Real.rpow_def_of_pos g.large.pos, ← Real.exp_add, add_right_comm]
  refine Real.exp_le_exp.mpr (add_le_add ((g.fr_ok ht).upper ?_) (g.dg_ok ht).hi)
  intro y hy
  unfold pay
  split
  next hit =>
    obtain ⟨j, hj, rfl⟩ := hit
    exact (h j hj hy.1).elim
  exact le_rfl

/-! ## Price on an edge -/

def growth (t u : ℝ) := Real.exp (g.rate * (u-t) + P[-4])

section
variable {j : Index v} (edge : d.edge t u e i j) (ht : g.Ok t) (hu : g.Ok u)
include edge

lemma subset : g.future e (u, spot j) ⊆ g.future e (t, spot i) :=
  fun _ h => ⟨(Relation.ReflTransGen.single edge.2).trans h.1, h.2⟩

include g in
lemma edge_short : d.ShortAt t u i :=
  ⟨g.ready, edge.1, edge.2.flight.len⟩

include ht hu

lemma fr_step :
    g.sf e (u, spot j) + d.rise t u e i ≤ g.sf e (t, spot i)
      + 2 * d.n * g.l.freq * (u-t) + P[-10] := by
  have jump : lf (d.dest t u e i) - lf (spot j) ≤ P[-20] :=
    (le_abs_self _).trans ((le_max_right _ _).trans edge.2.near)
  have a : 2 * d.n * (lf (d.dest t u e i) - lf (spot j)) ≤ P[-10] := by
    price +logs only [jump, g.room.count, g.large.1]
  have b : g.sf e (u, spot j) + (g.fr (u, spot j) - g.fr (t, spot i)) ≤ g.sf e (t, spot i) :=
    (g.fr_ok ht).future (g.fr_ok hu) (g.subset edge)
  unfold Desk.rise
  simp only [fr] at b
  linarith only [a, b]

lemma dg_step :
    g.sd e b (u, spot j) + d.gain t u e b i ≤ g.sd e b (t, spot i)
      + 2 * g.l.diagonal * (u-t) + 2*P[-10] := by
  have a := (le_abs_self _).trans
    (g.ready.frame.jump e u _ (spot j) ((g.edge_short edge).legal e)
      edge.2.finish edge.2.near b)
  have c : g.sd e b (u, spot j) + (g.dg e b (u, spot j) - g.dg e b (t, spot i)) ≤
      g.sd e b (t, spot i) :=
    (g.dg_ok ht).future (g.dg_ok hu) (g.subset edge)
  unfold Desk.gain
  simp only [dg] at c
  linarith only [a, c]

/-- Paying the ray fare at output price costs at most the input price
times expected growth (with slack for jumping). -/
lemma diag :
    g.weight u e b j * d.fare t u e b i ≤ g.growth t u * g.weight t e b i := by
  unfold weight Desk.fare growth rate Lane.rate
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have slack : 3*P[-10] ≤ P[-4] := by price +logs only [g.large.1, g.large.num 3]
  linarith only [g.fr_step edge ht hu, g.dg_step (b := b) edge ht hu, slack]

/-- Even if the price cap is huge, the cross offer is cheap: diagonal
score is in a small range, and frequency score can rise only a little
in one step, by `fr_step` and the short-step bound on frequency change. -/
lemma cross {c : Block} :
    g.weight u e b j * P[-40] ≤ P[-4] * g.weight t e c i := by
  unfold weight
  simp only [Real.rpow_def_of_pos g.large.pos, ← Real.exp_add, Real.exp_le_exp]
  have s := g.edge_short edge
  have a : 2 * d.n * g.l.freq * (u-t) ≤ 2 := by
    refine (mul_le_mul g.room.freq s.dur.2 (sub_nonneg.mpr s.before) g.large.pos.le).trans ?_
    price only [g.large.pos]
  have p : P[-10] ≤ 1 := by price +logs only [g.large.1]
  have du : g.sd e b (u, spot j) ≤ 2 * Real.log v := (g.dg_ok hu).hi
  have dt : 0 ≤ g.sd e c (t, spot i) := (g.dg_ok ht).low
  linarith only [du, dt, g.fr_step edge ht hu, (abs_le.mp (s.growth e)).1, a, p, g.room.log]
end

/-! ## Bill: price-weighted mass -/

def charge (t : ℝ) (x : Score ι v) (e b i) :=
  g.weight t e b i * d.mass t x e b i

def amount (t : ℝ) (x : Score ι v) (e b) :=
  ∑' i, g.charge t x e b i

def bill (t : ℝ) (x : Score ι v) :=
  ∑ e, ∑ b, g.amount t x e b

lemma bill_smul (t : ℝ) (x : Score ι v) (c : ℝ) :
    g.bill t (c • x) = c^2 * g.bill t x := by
  unfold bill amount charge Desk.mass pixel
  simp only [Finset.mul_sum, ← tsum_mul_left, map_smul, qCast_smul]
  simp_rw [mul_left_comm (c^2)]

section

-- We have mass comparisons only on masked x.

variable {x : Score ι v} (ht : g.Ok t) (hx : d.Masked t x)
include hx

lemma charge_nn (e b i) : 0 ≤ g.charge t x e b i :=
  mul_nonneg g.nonneg (g.ready.nn hx ..)

include ht

lemma charge_sum (e b) : HasSum (g.charge t x e b) (g.amount t x e b) :=
  (Summable.of_nonneg_of_le (g.charge_nn hx e b)
    (fun i => mul_le_mul (g.bound ht) (g.ready.value hx e b i).2 (g.ready.nn hx ..)
      (Real.rpow_nonneg g.large.pos.le _))
    (((sum_amp _).summable.mul_left _).mul_left _)).hasSum

lemma block_sum (e) :
    HasSum (fun i => ∑ b, g.charge t x e b i) (∑ b, g.amount t x e b) :=
  hasSum_sum fun _ _ => g.charge_sum ht hx ..

lemma lower (A : Set (Index v)) {c : ℝ} (hc : 0 ≤ c)
    (on : ∀ e b i, i ∈ A → c ≤ g.weight t e b i) :
    c * ‖mask A x‖^2 ≤ P[300] * g.bill t x := by
  rw [sq_mask, bill, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ =>
    hasSum_le ?_ ((area_sum A _).mul_left _) ((g.block_sum ht hx e).mul_left _)
  intro i
  have p := Real.rpow_nonneg g.large.pos.le (300:ℝ)
  by_cases hi : i ∈ A
  · rw [Set.indicator_of_mem hi]
    refine (mul_le_mul_of_nonneg_left (g.ready.val_lower hx e i) hc).trans ?_
    rw [mul_left_comm c, Finset.mul_sum (a := c)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (on e b i hi) (g.ready.nn hx ..)) p
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact mul_nonneg p (Finset.sum_nonneg fun _ _ => g.charge_nn hx ..)

lemma upper (A : Set (Index v))
    (off : ∀ e i, i ∉ A → ∀ j ∈ g.target, ¬ Reach v d.s e (t, spot i) (g.hi, spot j)) :
    g.bill t x ≤ P[g.cap] * (P[300] * (‖mask A x‖^2 + P[-g.L] * ‖x‖^2)) := by
  have pos := g.large.pos
  have full : ‖x‖^2 = ∑ e, ‖Rapid.part e x‖^2 := Rapid.size_pi_sq x 0
  rw [sq_mask, full, bill]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => hasSum_le ?_ (g.block_sum ht hx e)
    ((((area_sum A _).add ((sum_amp _).mul_left _)).mul_left _).mul_left _)
  intro i
  have up (c : ℝ) (hc : 0 ≤ c) (w : ∀ b, g.weight t e b i ≤ c) :
      ∑ b, g.charge t x e b i ≤ c * (P[300] * amp2 (pixel (Rapid.part e x) i)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.ready.val_upper hx e i) hc)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (w b) (g.ready.nn hx ..)
  by_cases hi : i ∈ A
  · rw [Set.indicator_of_mem hi]
    refine (up _ (Real.rpow_nonneg pos.le _) (fun _ => g.bound ht)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (amp2_nn _))
  · rw [Set.indicator_of_notMem hi, zero_add, mul_left_comm P[300], ← mul_assoc]
    exact up _ (by positivity) (fun _ => g.discount ht (off e i hi))

end

/-! ## One-step bill

Weighted inequality on each block, then sum. In `step_unit` absorb
the additive error: bill controls full input energy thanks to price
floor v^(-L). Thus take Deals accuracy accounting for L and the price cap.
Finally use homogeneity to remove normalization.
-/

section
variable {x y : Score ι v} (ht : g.Ok t) (hu : g.Ok u)
  (hx : d.Masked t x) (hy : d.Masked u y)
  (move : d.Move t u x y g.cost)
include ht hu hx hy move

lemma amount_le (e b) :
    g.amount u y e b ≤ g.growth t u * g.amount t x e b +
      (P[-4] * (∑ c, g.amount t x e c) + P[g.cap] * P[-g.cost-5000]) := by
  have pos := g.large.pos
  rw [← add_assoc]
  apply (move e b).layer (by positivity) (g.charge_sum hu hy ..)
    (((g.charge_sum ht hx e b).mul_left _).add ((g.block_sum ht hx e).mul_left _))
    _ (by positivity) (fun _ => ⟨g.nonneg, g.bound hu⟩)
  · intro j i edge
    rw [Desk.offer, mul_add]
    refine add_le_add ?_ ?_
    · rw [charge, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (g.diag edge ht hu) (g.ready.nn hx ..)
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [charge, ← mul_assoc P[-4]]
      exact mul_le_mul_of_nonneg_right (g.cross edge ht hu) (g.ready.nn hx ..)
  · exact fun _ => add_nonneg (mul_nonneg (Real.exp_pos _).le (g.charge_nn hx ..))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => g.charge_nn hx ..))

lemma bill_le :
    g.bill u y ≤ (g.growth t u + 3 * P[-4]) * g.bill t x
      + 6 * (P[g.cap] * P[-g.cost-5000]) := by
  have sign (e : Bool) :
      ∑ b, g.amount u y e b ≤
        (g.growth t u + 3 * P[-4]) * ∑ b, g.amount t x e b
          + 3 * (P[g.cap] * P[-g.cost-5000]) := by
    have row := g.amount_le ht hu hx hy move
    have card : Fintype.card Block = 3 := Fintype.card_fin _
    refine (Finset.sum_le_sum (fun b _ => row e b)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, card, nsmul_eq_mul, Nat.cast_ofNat,
      mul_add 3, ← mul_assoc, ← add_assoc, ← add_mul]
  refine (Finset.sum_le_sum (fun e _ => sign e)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_assoc 2, show (2 : ℝ) * 3 = 6 by norm_num]
  rfl

end

lemma exponential_step {δ a : ℝ} (big : Large v) (ha : 4*|a| ≤ v)
    (hl : 1/v ≤ δ) (hu : δ ≤ 2/v) :
    Real.exp (a*δ + P[-4]) + 3 * P[-4] + 6 * P[-4] ≤ Real.exp ((a+1/v)*δ) := by
  let u := a*δ + P[-4]
  have lo : 1/2 ≤ Real.exp u := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold u
    price only [big.1, ha, hl, hu]
  have slack : u + 18 * P[-4] ≤ (a+1/v)*δ := by
    unfold u
    have : 19 * P[-4] ≤ (1/v)*δ := by price +logs only [big.1, big.num 19, hl]
    linarith only [this]
  change Real.exp u + _ + _ ≤ _
  apply le_trans _ (Real.exp_le_exp.mpr slack)
  rw [Real.exp_add u]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
  price only [lo, big.1]

variable {x y : Score ι v}

def factor (t u : ℝ) := Real.exp ((g.rate+1/v)*(u-t))

lemma step_unit (ht : g.Ok t) (hu : g.Ok u) (dur : u-t ∈ Icc (1/v) (2/v))
    (hx : d.Masked t x) (hy : d.Masked u y)
    (move : d.Move t u x y g.cost) (unit : ‖x‖ = 1) :
    g.bill u y ≤ g.factor t u * g.bill t x := by
  have low := g.lower ht hx univ (Real.rpow_nonneg g.large.pos.le _) (fun _ _ _ _ => g.floor ht)
  rw [mask_all, unit, one_pow, mul_one] at low
  have err : P[g.cap] * P[-g.cost-5000] ≤ P[-4] * g.bill t x := by
    unfold cap cost tolerance
    price +logs only [low, g.large.1]
  refine (g.bill_le ht hu hx hy move).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (by norm_num))).trans ?_
  rw [← mul_assoc 6, ← add_mul]
  exact mul_le_mul_of_nonneg_right (exponential_step g.large g.room.rate dur.1 dur.2)
    (by price only [low, g.large.1])

variable {r : Radio ι v} {times : Set ℝ} {G : Medium ι}

lemma step (deals : d.Deals r times G g.cost)
    (ht : g.Ok t) (hu : g.Ok u) (dur : u-t ∈ Icc (1/v) (2/v))
    (sub : Icc t u ⊆ times) (hx : d.Masked t x) :
    g.bill u (r.step d.n d.s G t u x) ≤ g.factor t u * g.bill t x := by
  rw [← NormedSpace.norm_smul_normalize x, map_smul, bill_smul, bill_smul,
    mul_left_comm (g.factor t u)]
  by_cases p : x = 0
  · simp [p]
  have hy : d.Masked t (NormedSpace.normalize x) := hx.smul _
  have unit := NormedSpace.norm_normalize p
  exact mul_le_mul_of_nonneg_left (g.step_unit ht hu dur hy (r.sent _ _ _ _)
    (deals t u dur sub _ hy unit) unit) (sq_nonneg _)

end Game

/-! ## Product estimate -/

open Fourth

namespace Radio
omit [DecidableEq ι]

variable {v : ℝ} (r : Radio ι v) (n : ℕ) (s : Setup ι) (G : Medium ι)
  (τ : ℕ → ℝ) (p : Datum ι) (i : ℕ)

def input : ℕ → Datum ι
  | 0 => p
  | j+1 => if i ≤ j then U G (τ j) (τ (j+1)) ((r.codec n s).send G τ i j p)
    else p

/-- Score sequence for the retained product (`Codec.send`). -/
def tape (j : ℕ) := r.send n s (τ j) (r.input n s G τ p i j)

lemma start : r.tape n s G τ p i i = r.send n s (τ i) p := by
  cases i
  · rfl
  · simp [tape, input]

lemma only (j) : Only (keep v s (τ j)) (r.tape n s G τ p i j) :=
  r.sent n s _ _

lemma link (j) :
    (r.codec n s).send G τ i j p = r.tune n s (τ j) (r.tape n s G τ p i j) := by
  rw [tape, ← codec_R]
  cases j
  · exact rfl
  simp only [Codec.send, input]
  split <;> rfl

lemma next_eq {j} (h : i ≤ j) :
    r.tape n s G τ p i (j+1) =
      r.step n s G (τ j) (τ (j+1)) (r.tape n s G τ p i j) := by
  rw [tape, input, ite_eq_left h, r.link]
  rfl

end Radio

lemma ordered {τ : ℕ → ℝ} {v : ℝ} {i j} (g : Ultra.Grid v τ i j) (hv : 0 ≤ v)
    (m) (hi : i ≤ m) (hj : m ≤ j) :
    τ m ∈ Set.Icc (τ i) (τ j) := by
  have mono : MonotoneOn τ (Icc i j) :=
    monotoneOn_of_le_succ ordConnected_Icc (fun a _ lo hi =>
      sub_nonneg.mp ((div_nonneg zero_le_one hv).trans (g.step a lo.1 hi.2).1))
  exact mono.mapsTo_Icc ⟨hi, hj⟩

def feeds (v' : ℝ) (s' : Setup ι) (a b : ℝ) (A B : Set (Index v')) :=
  ∀ e p q, Reach v' s' e (a, (mesh v').phase p) (b, (mesh v').phase q) →
    q ∈ B → p ∈ A

/-- Energy on target B by energy on sources A (plus discounted general
error). A must include all tiles able to feed B by any hopping path. -/
lemma product {r : Radio ι v} {times : Set ℝ} {G : Medium ι}
    {τ : ℕ → ℝ} {i j} (grid : Ultra.Grid v τ i j)
    (valid : Icc (τ i) (τ j) ⊆ times)
    {l : Lane} {sharp : Bool} {W ε L : ℝ}
    (ready : d.Ready) (room : Room v d.n l)
    (rules : Rules v d.s d.F l sharp W ε)
    (len : τ j - τ i ≤ W * Real.log v)
    (deals : d.Deals r times G (tolerance l d.n L)) (hn : 0 ≤ L)
    {A B : Set (Index v)} (feeds : feeds v d.s (τ i) (τ j) A B)
    (p : Datum ι) :
    let x := r.send d.n d.s (τ i) p
    ‖mask B (r.tape d.n d.s G τ p i j)‖^2 ≤
      P[300] * (Real.exp ((2*l.rate d.n + 1/v)*(τ j-τ i)) *
        (P[2*premium l d.n] * (P[300] * (‖mask A x‖^2 + P[-L] * ‖x‖^2)))) := by
  intro x
  let g : Game d := {
    lo := τ i
    hi := τ j
    target := B
    l := l
    L := L
    nn := hn
    ready := ready
    room := room
    caps e a b path lo hi := by
      obtain ⟨p, q, _⟩ := rules e a b path ((sub_le_sub hi lo).trans len)
      exact ⟨p, q⟩
  }
  have pos := ready.large.pos
  have ord := ordered grid pos.le
  -- Iterate bill control.
  have run (a : ℕ) (ia : i ≤ a) (aj : a ≤ j) :
      g.bill (τ a) (r.tape d.n d.s G τ p i a) ≤
        g.factor (τ i) (τ a) * g.bill (τ i) x := by
    induction a, ia using Nat.le_induction with
    | base =>
      rw [Radio.start, Game.factor, sub_self, mul_zero, Real.exp_zero, one_mul]
    | succ a ia ih =>
      have aj' := (Nat.le_succ a).trans aj
      have ok := ord a ia aj'
      have ok' := ord (a+1) (Nat.le_succ_of_le ia) aj
      rw [Radio.next_eq _ _ _ _ _ _ _ ia]
      refine (g.step deals ok ok' (grid.step a ia aj)
        (Subset.trans (Icc_subset_Icc ok.1 ok'.2) valid) (r.only d.n d.s G τ p i _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih aj') (Real.exp_pos _).le).trans_eq ?_
      unfold Game.factor
      rw [← mul_assoc, ← Real.exp_add, ← mul_add, sub_add_sub_cancel]
  -- Compare at the endpoints: bill controls target mass at j;
  -- at i, we get a discount off A by hypothesis on sources.
  have ej := ord j grid.order le_rfl
  rw [← one_mul (‖_‖^2)]
  refine (g.lower ej (r.only d.n d.s G τ p i _) B zero_le_one ?_).trans ?_
  · intro e b i hi
    refine le_trans ?_ (g.low ej)
    unfold Game.pay
    rw [ite_eq_left, Real.exp_zero]
    exact ⟨i, hi, rfl⟩
  · refine mul_le_mul_of_nonneg_left ((run j grid.order le_rfl).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (g.upper (ord i le_rfl grid.order) (r.sent _ _ _ _) A
      (fun e a ha b hb path => ha (feeds e a b path hb))) (Real.exp_pos _).le

end

/-!
## Retained products

Apply the product theorem on a log-length window. For power bounds
we can also assign a power q to the overall lane exponential.
-/

open Fourth Fourth.Ultra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

public structure WindowRules (k : Scale) (n : ℕ) (s : ℋ (Setup ι)) (F : ℋ (Frame ι))
    (l : Lane) (sharp : Bool) (W : ℝ) : Prop where
  ready : Ev ((Desk.mk n s F).Ready (v := k.val))
  rules (ε : ℝ) : 0 < ε → Ev (Rules k.val s F l sharp W ε)

structure Span (k : Scale) (W : ℝ) (times : ℋ (Set ℝ))
    (τ : ℋ (ℕ → ℝ)) (i j : ℋ ℕ) : Prop where
  grid : Ev (Ultra.Grid k.val τ i j)
  length : Ev (τ j - τ i ≤ W * Real.log k.val)
  valid : Ev (Set.Icc (τ i) (τ j) ⊆ times)

variable {k : Scale} {s : ℋ (Setup ι)} {F : ℋ (Frame ι)}
  {l : Lane} {sharp : Bool} {n : ℕ} {W : ℝ}
  {r : ℋ (Radio ι k.val)} {times : ℋ (Set ℝ)} {G : ℋ (Medium ι)}
  {τ : ℋ (ℕ → ℝ)} {i j : ℋ ℕ}

lemma Span.ordered (h : Span k W times τ i j) :
    Ev (0 ≤ τ j - τ i) :=
  h.grid.mono (fun g => sub_nonneg.mpr (Tiles.ordered g k.pos.le j g.order le_rfl).1)

lemma Span.factor (h : Span k W times τ i j) :
    k.Bd 1 (Real.exp ((τ j - τ i) / k.val)) := by
  apply Scale.Bd.of_le
  evt [h.length, k.large W] with len w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one,
    ← Real.le_log_iff_exp_le k.pos, div_le_iff₀ k.pos, mul_comm]
  exact len.trans (mul_le_mul_of_nonneg_right w (Real.log_nonneg k.one_lt.le))

lemma Span.rate (h : Span k W times τ i j) (a : ℝ) :
    ∃ q, k.Mag q (Real.exp (a * (τ j - τ i))) := by
  have bounds : Ev
      (k.val ^ (-(|a| * W)) ≤ ‖Real.exp (a*(τ j-τ i))‖ ∧
        ‖Real.exp (a*(τ j-τ i))‖ ≤ k.val ^ (|a| * W)) := by
    evt [h.length, h.ordered] with len o
    rw [Real.rpow_def_of_pos k.pos, Real.rpow_def_of_pos k.pos,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, Real.exp_le_exp]
    price only [len, o]
  exact (Scale.Bd.of_le (bounds.mono fun p => p.2)).modt.mag
    (Scale.Lo.of_ge (bounds.mono fun p => p.1)).not_negl

lemma Span.cost (h : Span k W times τ i j)
    {q} (hq : k.Mag q (Real.exp (l.rate n * (τ j - τ i)))) :
    k.Bd (2*q+1)
      (Real.exp ((2*l.rate n + 1/k.val)*(τ j - τ i))) := by
  rw [two_mul]
  apply ((hq.bd.mul hq.bd).mul h.factor).congr
  apply Ev.all
  intro
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma of_sq {E : ℋ (Type)} [∀ [Cur], Norm E] {x : ℋ E} {a : ℝ}
    (h : k.Bd (2*a) (‖x‖ ^ 2)) : k.Bd a x := by
  intro b hb
  evt [h _ (by price only [hb] : 2*a < 2*b)] with m
  have m' := (le_abs_self _).trans m
  rw [mul_comm, Real.rpow_mul k.pos.le, Real.rpow_two] at m'
  exact le_of_sq_le_sq m' (Real.rpow_nonneg k.pos.le _)

lemma room (k : Scale) (n : ℕ) (l : Lane) : Ev (Room k.val n l) := by
  evt [k.large (Real.exp 10), k.large (2*n), k.large (2*n*l.freq),
    k.large (4 * |2 * l.rate n|)] with g c f r
  exact ⟨(Real.le_log_iff_exp_le k.pos).mpr g, c, f, r⟩

variable {L : ℝ} {A B : ℋ (Set (Index k.val))}

/-- If the input score has power bound b on the source tiles,
and its global bound fits this after discount, output score on target
tiles has power bound b + lane exponential power + premium + 301. -/
lemma relay (h : WindowRules k n s F l sharp W)
    (span : Span k W times τ i j)
    (cost : Ev ((Desk.mk n s F).Deals r times G (tolerance l n L))) (hn : 0 ≤ L)
    (feeds : Ev (feeds k.val s (τ i) (τ j) A B)) {p : ℋ (Datum ι)}
    {q} (hq : k.Mag q (Real.exp (l.rate n * (τ j - τ i))))
    {a b : ℝ} (le : 2*a-L ≤ 2*b)
    (hx : k.Bd a (r.send n s (τ i) p)) (ha : k.Bd b (mask A (r.send n s (τ i) p))) :
    k.Bd (b + q + premium l n + 301) (mask B (r.tape n s G τ p i j)) := by
  have src_cost := ha.norm.pow 2
  have err := (k.pow_mag (-L)).bd.mul (hx.norm.pow 2)
  have seed := src_cost.add (err.mono (by push_cast; price only [le]))
  have pad := (k.pow_mag 300).bd
  have right := pad.mul ((span.cost hq).mul
    ((k.pow_mag (2*premium l n)).bd.mul (pad.mul seed)))
  refine of_sq (bd_nn (right.mono (by push_cast; price only)) ?_)
  evt [span.grid, span.valid, h.ready, room k n l, h.rules 1 zero_lt_one, span.length,
    cost, feeds] with grid valid ready room rules len cost feeds
  exact ⟨sq_nonneg _, product grid valid ready room rules len cost hn feeds p⟩

lemma relay_full (h : WindowRules k n s F l sharp W)
    (span : Span k W times τ i j)
    (cost : Ev ((Desk.mk n s F).Deals r times G (tolerance l n 0)))
    {p : ℋ (Datum ι)}
    {q} (hq : k.Mag q (Real.exp (l.rate n * (τ j - τ i))))
    {a} (hx : k.Bd a (r.send n s (τ i) p)) :
    k.Bd (a + q + premium l n + 301) (r.tape n s G τ p i j) := by
  apply Scale.Bd.congr _ (Ev.all (mask_all _))
  apply relay (A := Set.univ) h span cost le_rfl
    (Ev.all (fun _ _ _ _ _ => Set.mem_univ _)) hq (by price only) hx
  simpa only [mask_all]

/-- Finite-error tile-price rules give the overall growth bound. -/
public theorem sendBound (hn : 0 < n) (hs : Sound k n s r)
    (h : WindowRules k n s F l sharp W)
    (cost : Ev ((Desk.mk n s F).Deals r times G (tolerance l n 0)))
    {C} (big : 20000000 < C) :
    SendBound k n l times G C W (r.codec n s) := by
  constructor
  intro τ i j grid len hi p
  apply normalize
  intro z unit
  have span : Span k W times τ i j := ⟨grid, len, hi⟩
  obtain ⟨q, hq⟩ := span.rate (l.rate n)
  apply Scale.Bd.dom_of_lo _ (((k.pow_mag _).mul hq).lo)
  have em := (hs.emit (τ i)).bd (cast_bd hn unit)
  simp only [← Radio.send_eq] at em
  have t := relay_full h span cost hq em
  apply bd_of_cast hn
  simp only [Radio.link, Radio.view_tune]
  exact ((hs.receive (τ j)).bd t).mono (by
    unfold premium Lane.cost; price only [big])

open Torus

lemma feeds_sharp (h : WindowRules k n s F l true W)
    (span : Span k W times τ i j)
    {x y : ℝ} (hx : 10000000 ≤ x) (hy : x < y) :
    Ev (feeds k.val s (τ i) (τ j) (freqSet k.val x) (freqSet k.val y)) := by
  obtain ⟨z, lz, uz⟩ := exists_between hy
  evt [h.rules (z-x) (sub_pos.mpr lz), span.length,
    freq_of_tile (k := k) (hx.trans lz.le) uz] with rules len hi
  intro e p q path target
  let a := Ray.freq ((mesh k.val).phase p)
  let b := Ray.freq ((mesh k.val).phase q)
  have u : Real.log b - Real.log a ≤ (z-x) * Real.log k.val :=
    (rules e _ _ path len).2.2 rfl
  have lb : k.val ^ z ≤ b := hi q target
  have lb' := Real.log_le_log (Real.rpow_pos_of_pos k.pos _) lb
  rw [Real.log_rpow k.pos] at lb'

  have log : 0 < Real.log a := by price only [lb', u, hx, Real.log_pos k.one_lt]
  have pa : 0 < a := zero_lt_one.trans ((Real.log_pos_iff (len_nonneg _)).mp log)
  have qa : k.val ^ x ≤ a := by
    rw [Real.rpow_def_of_pos k.pos, ← Real.le_log_iff_exp_le pa]
    price only [lb', u]
  exact qa.trans (len_le_brR (max 1 (base k.val)) _)

/-- With sharp frequency control on paths (`feeds_sharp`),
a cap persists with small enlargement, modulo negligible error:
on any target above the cap the source is already negligible,
and we can pick any discount. -/
lemma relay_tail (h : WindowRules k n s F l true W)
    (span : Span k W times τ i j)
    (pr : ∀ L : ℝ, 0 ≤ L → Ev ((Desk.mk n s F).Deals r times G (tolerance l n L)))
    {p : ℋ (Datum ι)} {x y : ℝ} (hx : 10000000 ≤ x) (hy : x < y)
    (hp : FreqCap k x (r.send n s (τ i) p)) :
    ∃ u : ℋ (Score ι k.val), Blur k (r.tape n s G τ p i j) u ∧ FreqCap k y u := by
  obtain ⟨z, lz, uz⟩ := exists_between hy
  obtain ⟨q, hq⟩ := span.rate (l.rate n)
  obtain ⟨a, ha⟩ := hp.modt
  have lo := ((mask_fee (freqSet k.val z)).cap hp).negl
    (Ev.all (mask_freq_lower _)) lz
  have hi : k.Negl (mask (freqSet k.val y) (r.tape n s G τ p i j)) := by
    intro d
    let b := d-q-premium l n-301
    have cost := pr (max 0 (2*a-2*b)) (le_max_left ..)
    exact (relay h span cost (le_max_left ..)
      (feeds_sharp h span (hx.trans lz.le) uz)
      hq (by price only) ha (lo b)).mono (by unfold b; price only)
  have cost := pr 0 le_rfl
  have mod := (relay_full h span cost hq ha).modt
  refine ⟨_, ?_, FreqCap.upper ((mask_fee _).modt mod) (Ev.all (mask_freq_upper _))⟩
  apply hi.congr
  apply Ev.all
  intro
  change _ = r.tape n s G τ p i j - mask (freqSet k.val y)ᶜ (r.tape n s G τ p i j)
  rw [mask_compl, sub_sub_cancel]

/-- Arbitrarily accurate prices and sharp path rules give the tail theorem. -/
public theorem sendTail (hn : 0 < n) (hs : Sound k n s r)
    (h : WindowRules k n s F l true W)
    (pr : ∀ L : ℝ, 0 ≤ L → Ev ((Desk.mk n s F).Deals r times G (tolerance l n L)))
    {C} (big : 20000000 < C) :
    SendTail k n times G C W (r.codec n s) := by
  constructor
  intro τ i j grid len hi p x b hx hb y hy
  have le : 10000000 ≤ x := by price only [big, hx]
  obtain ⟨z, lz, uz⟩ := exists_between hy
  have em := (hs.emit (τ i)).cap (cast_cap hn le hb)
  simp only [← Radio.send_eq] at em
  have span : Span k W times τ i j := ⟨grid, len, hi⟩
  obtain ⟨u, bu, cu⟩ := relay_tail h span pr le lz em
  refine high_of_cap hn ?_ ((hs.receive (τ j)).cap cu) uz
  simp only [Radio.link, Radio.view_tune]
  exact (hs.receive (τ j)).close bu

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
