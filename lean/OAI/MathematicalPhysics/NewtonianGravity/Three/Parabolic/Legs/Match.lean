module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs.Block
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Single-leg solution with mixed data, and matching two legs

We also prove convergence at parabolic seams.

## Part 1: A finite leg with mixed boundary conditions

Give the starting clock, the angular record at one end (take your pick),
and the terminal energy. Then the model describes an explicit path
(the `lane`). We solve for the deviations of the actual path from the lane.
The Green kernel for these boundary conditions has bounded coefficients.
Hence the summable error allowances over the dyadic levels give small
deviations, even on a fixed complex tube (`mix` and estimates).

Here and below paths are indexed 0 to n in positive leg direction,
with each knot at the **start** of its level, J+j. Values past n
are irrelevant.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Metric Set OAI.MathematicalPhysics.NewtonianGravity.NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section

/-! ### Boundary data and model paths -/

variable {P Z : Type}

/-- Mixed boundary data: clock at left, angular record at left (if L)
or right (otherwise), energy at right. -/
def edge (L : Bool) (x y : Knot Z) : Knot Z :=
  (x.1, if L then x.2.1 else y.2.1, y.2.2)

theorem edge_add [Add Z] (L : Bool) (x y z w : Knot Z) :
    edge L (x + y) (z + w) = edge L x z + edge L y w := by cases L <;> rfl

def wt (j : ℕ) : ℝ := (1 / 8 : ℝ) ^ j

def we (n j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (n - j)

theorem wt_pos (j) : 0 < wt j := pow_pos (by est) _

theorem we_pos (n j) : 0 < we n j := pow_pos (by est) _

theorem wt_zero : wt 0 = 1 := pow_zero _

theorem we_self (n) : we n n = 1 := by rw [we, Nat.sub_self, pow_zero]

theorem wt_le (j) : wt j ≤ 1 := pow_le_one₀ (by est) (by est)

theorem we_le (n j) : we n j ≤ 1 := pow_le_one₀ (by est) (by est)

theorem wt_succ (j) : wt (j + 1) = 1 / 8 * wt j := pow_succ' _ _

theorem we_succ {n j} (hj : j < n) : we n (j + 1) = 4 * we n j := by
  unfold we
  rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
  est

/-- Model path with mixed data q. -/
def lane (n j : ℕ) (q : Knot Z) : Knot Z :=
  (1 + wt j * (q.1 - 1), q.2.1, we n j * q.2.2)

theorem lane_edge (L : Bool) (n : ℕ) (q : Knot Z) :
    edge L (lane n 0 q) (lane n n q) = q := by
  simp only [edge, lane, wt_zero, we_self, one_mul, add_sub_cancel, ite_self]

section

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem lane_succ {n j} (hj : j < n) (q : Knot Z) :
    lane n (j + 1) q = slope Z (lane n j q + (7, 0, 0)) := by
  rw [slope, diagonal_apply, lane, lane, wt_succ, we_succ hj]
  vector

/-- The corresponding Green operator for the linear part. -/
def mixed (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Bool) : Green (Knot Z) :=
  (Green.left ℝ (1 / 8) (by est)).prod
    ((Green.scalar Z L 1 (by cases L <;> simp [Green.stableDir])).prod
     (Green.right ℝ 4 (by est)))

theorem mixed_base (L : Bool) (n j) (q : Knot Z) :
    (mixed Z L).base n j q = (wt j * q.1, q.2.1, we n j * q.2.2) := by
  change (wt j * q.1, Green.Scalar.b L 1 n j • q.2.1, (4 : ℝ)⁻¹ ^ (n - j) * q.2.2) = _
  rw [we, one_div, show Green.Scalar.b L 1 n j = 1 by simp [Green.Scalar.b], one_smul]

theorem lane_sub (n j : ℕ) (x y : Knot Z) :
    lane n j x - lane n j y = (mixed Z false).base n j (x - y) := by
  rw [lane, lane, mixed_base]
  vector

theorem lane_lip (n j : ℕ) (x y : Knot Z) :
    dist (lane n j x) (lane n j y) ≤ dist x y := by
  rw [dist_eq_norm, lane_sub, dist_eq_norm]
  exact (mixed Z false).norm_base_le ..

theorem Tube.lanes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Knot Z} {x : E} {q : Knot Z} {r s : ℝ}
    (hf : Tube r f x q s) (hs : 0 ≤ s) (n j : ℕ) :
    Tube r (fun p => lane n j (f p)) x (lane n j q) s :=
  ((hf.ab.clm ((mixed Z false).base n j)).congr (fun _ _ => lane_sub ..)).mono
    (mul_le_of_le_one_left hs ((mixed Z false).base_le n j))

end

namespace Setup

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

variable (d : Setup P Z)

theorem lane_mem {t} (ht : t ∈ Icc (1 / 8) 1) {n j} (hj : j < n) :
    lane n j (d.anchor t) ∈ d.core := by
  have ht' : 1 + wt j * (t - 1) ∈ Icc (1 / 8) 1 :=
    ⟨by est [ht.1, wt_pos j, wt_le j], by est [ht.2, wt_pos j]⟩
  have he : we n j * d.e₀ ∈ Icc (d.e₀ / 4) 0 :=
    ⟨by est [d.e₀_neg, we_le n (j + 1), we_succ hj], by est [d.e₀_neg, we_pos n j]⟩
  exact ⟨⟨⟨ht'.1, ht'.2.trans (by est)⟩, rfl, he⟩, ht'.2⟩

/-! ### Actual paths -/

variable (b : Bool) (J n : ℕ)

/-- A path following the blocks (at a given parameter). -/
structure Track (p : P) (x : ℕ → Knot Z) : Prop where
  high : d.High J
  safe : ∀ j, j < n → d.Safe (p, x j)
  step : ∀ j, j < n → x (j + 1) = d.advance b (J + j) (p, x j)

/-- Forcing for the deviations path. -/
def forcing (q : P × Knot Z) (j : ℕ) (u : Knot Z) : Knot Z :=
  d.residual b (J + j) (q.1, lane n j q.2 + u)

/-- Deviations from the model. -/
def dev (L : Bool) (q : P × Knot Z) : ℕ → Knot Z :=
  (mixed Z L).solve n 0 (d.forcing b J n q)

/-- The path with given mixed inputs. -/
def mix (L : Bool) (q : P × Knot Z) (j : ℕ) : Knot Z :=
  lane n j q.2 + d.dev b J n L q j

variable {J n} {t : ℝ}

/-- An admissible starting level and center clock. -/
structure Target (J : ℕ) (t : ℝ) : Prop where
  high : d.High J
  mem : t ∈ Icc (1 / 8) 1

variable {d}

namespace Target

variable (h : d.Target J t)
include h

theorem forcing_ab {j} (hj : j < n) :
    ABound (2 * d.r) (fun z => d.forcing b J n z.1 j z.2)
      ((d.p₀, d.anchor t), 0) (d.fee (J + j) * d.r) := by
  have hr : 0 ≤ 2 * d.r := by est [d.rpos]
  have hz := Tube.id ((d.p₀, d.anchor t), (0 : Knot Z)) (2 * d.r)
  have hy := (hz.fst.snd.lanes hr n j).add_ab hz.snd.ab_of_zero
  have hp := hz.fst.fst.mono (le_add_of_nonneg_right hr)
  have hb := d.residual_ab b (h.high.add j) (d.lane_mem h.mem hj)
  exact (hp.prodMk hy).post hb (by est [d.rpos])

private theorem solve (n : ℕ) (L : Bool) :
    (∀ j, ABound (2 * d.r) (fun q => d.dev b J n L q j)
      (d.p₀, d.anchor t) (d.ρ / 128)) ∧
    ∀ q ∈ ball (d.p₀, d.anchor t) (2 * d.r),
      (mixed Z L).Solves n 0
        (fun j => d.forcing b J n q j (d.dev b J n L q j)) (d.dev b J n L q) := by
  have := Coord.finiteDimensional Z
  have hr : 0 < 2 * d.r := by est [d.rpos]
  have hs := (zero_add _).trans_le (h.high.sum_fee_mul n)
  obtain ⟨hab, hsol⟩ := (mixed Z L).solve_spec hr
    (f := d.forcing b J n) ABound.zero (fun _ hj => h.forcing_ab b hj)
    (hs.trans_lt (by est [d.ρ_lt, d.rpos]))
  exact ⟨fun j => (hab j).mono hs, hsol⟩

theorem dev_ab (n : ℕ) (L : Bool) (j : ℕ) :
    ABound (2 * d.r) (fun q => d.dev b J n L q j)
      (d.p₀, d.anchor t) (d.ρ / 128) :=
  (h.solve b n L).1 j

theorem dev_solves (n : ℕ) (L : Bool) {q : P × Knot Z}
    (hq : q ∈ ball (d.p₀, d.anchor t) (2 * d.r)) :
    (mixed Z L).Solves n 0
      (fun j => d.forcing b J n q j (d.dev b J n L q j)) (d.dev b J n L q) :=
  (h.solve b n L).2 q hq

/-- Analytic tracking of the model. -/
theorem mix_tube (n : ℕ) (L : Bool) (j : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2 * d.r) :
    Tube r (fun q => d.mix b J n L q j)
      (d.p₀, d.anchor t) (lane n j (d.anchor t)) (r + d.ρ / 128) :=
  ((Tube.id _ _).snd.lanes hr n j).add_ab ((h.dev_ab b n L j).shrink hr')

theorem clock_tube (hn : d.Long n) (L : Bool) :
    Tube (2 * d.r) (fun q => (d.mix b J n L q n).1)
      (d.p₀, d.anchor t) 1 (d.ρ / 16) := by
  have hx := (Tube.id (d.p₀, d.anchor t) (2 * d.r)).snd.fst
  have hx' : ABound (2 * d.r) (fun q => q.2.1 - 1) (d.p₀, d.anchor t) 2 :=
    ((hx.ab.add (ABound.const (t - 1))).congr
      (fun _ _ => (sub_add_sub_cancel _ t 1).symm)).mono
        (by est [h.mem.1, h.mem.2, d.small])
  refine ((((ABound.const (wt n)).mul hx').add (h.dev_ab b n L n).fst).congr ?_).mono ?_
  · intro _ _
    simp only [mix, lane, Prod.fst_add, add_assoc, add_sub_cancel_left]
  · est [wt_pos n, show wt n ≤ d.ρ / 128 from hn]

variable {q : P × Knot Z}

omit h in
/-- Real tracking, for a forcing input. -/
theorem close {r s : ℝ} (hq : dist q (d.p₀, d.anchor t) ≤ r)
    {u : Knot Z} (hu : ‖u‖ ≤ s) (n j : ℕ) :
    dist (q.1, lane n j q.2 + u) (d.p₀, lane n j (d.anchor t)) ≤ r + s := by
  have hp : dist q.1 d.p₀ ≤ r := (le_max_left ..).trans hq
  have hk : dist q.2 (d.anchor t) ≤ r := (le_max_right ..).trans hq
  rw [Prod.dist_eq]
  refine max_le (hp.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hu))) ?_
  rw [dist_eq_norm, add_sub_right_comm]
  exact norm_add_le_of_le ((dist_eq_norm ..).symm.trans_le ((lane_lip n j ..).trans hk)) hu

theorem mix_close (n : ℕ) (L : Bool) (hq : q ∈ ball (d.p₀, d.anchor t) (2 * d.r))
    {r : ℝ} (hd : dist q (d.p₀, d.anchor t) ≤ r) (j : ℕ) :
    dist (q.1, d.mix b J n L q j) (d.p₀, lane n j (d.anchor t)) ≤ r + d.ρ / 128 :=
  close hd ((h.dev_ab b n L j).bound q hq) n j

theorem mix_edge (n : ℕ) (L : Bool) (hq : q ∈ ball (d.p₀, d.anchor t) (2 * d.r)) :
    edge L (d.mix b J n L q 0) (d.mix b J n L q n) = q.2 := by
  have he : edge L _ _ = 0 := (h.dev_solves b n L hq).2
  rw [mix, mix, edge_add, lane_edge, he, add_zero]

theorem mix_track (n : ℕ) (L : Bool) (hq : q ∈ ball (d.p₀, d.anchor t) (2 * d.r)) :
    d.Track b J n q.1 (d.mix b J n L q) := by
  refine ⟨h.high, ?_, ?_⟩
  · intro j hj
    exact ⟨_, d.lane_mem h.mem hj, (h.mix_close b n L hq (mem_ball.mp hq).le j).trans
      (by est [d.rpos, d.ρ_lt])⟩
  · intro j hj
    have hs : d.dev b J n L q (j + 1) =
        slope Z (d.dev b J n L q j) + d.residual b (J + j) (q.1, d.mix b J n L q j) :=
      (h.dev_solves b n L hq).1 j hj
    rw [mix, lane_succ hj, hs, ← add_assoc, ← map_add, advance_eq, add_right_comm (lane ..)]
    rfl

end Target
end Setup

end

/-!
## Part 2: Matching the two legs

Now solve for both legs together. Prescribe the two starting
clocks and a common terminal angular record (these data are the
"ports"). It remains to choose a common terminal energy so
that one final knot reflects to the other at that energy:
the clock of turnaround must be the average of the two final
clocks. This becomes a particularly simple fixed point since
both clocks stay close to 1 over a whole energy range (the
clocks are the stable coordinate of the block map).

This file defines the resulting paths and proves their tracking
properties with analytic estimates.
-/

/-- Parameters and ports. -/
abbrev Inputs (P Z : Type) := P × Ports Z

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable (d : Setup P Z)

/-! ### Conditions -/

/-- Admissible starting levels and center. -/
structure Base (J : Bool → ℕ) (s₀ : Ports Z) : Prop where
  high : ∀ b, d.High (J b)
  clocks : s₀.IsCenter
  record : s₀.2 = d.z₀

/-- ... with long legs. -/
structure Fits (l : Layout) (s₀ : Ports Z) : Prop extends d.Base l.J s₀ where
  long : ∀ b, d.Long (l.len b)

/-- Input ball. -/
def domain (s₀ : Ports Z) : Set (Inputs P Z) := ball (d.p₀, s₀) d.ρ

/-- Along with an input. -/
structure OK (l : Layout) (s₀ : Ports Z) (x : Inputs P Z) : Prop extends d.Fits l s₀ where
  mem : x ∈ d.domain s₀

variable {d} {J : Bool → ℕ} {l : Layout} {s₀ : Ports Z} {x : Inputs P Z}

theorem Base.target (h : d.Base J s₀) (b : Bool) : d.Target (J b) (s₀.t b) :=
  ⟨h.high b, h.clocks b⟩

open Filter

theorem tendsto_len (J : Bool → ℕ) (b : Bool) :
    Tendsto (fun K => Layout.len ⟨J, K⟩ b) atTop atTop :=
  tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (n + J b)).mono (fun _ h => Nat.le_sub_of_add_le h)

theorem Base.eventually_fits (h : d.Base J s₀) :
    ∀ᶠ K in atTop, d.Fits ⟨J, K⟩ s₀ :=
  (eventually_all.mpr fun b => (tendsto_len J b).eventually d.eventually_long).mono
    (fun _ hk => ⟨h, hk⟩)

namespace Fits

variable (h : d.Fits l s₀)
include h

theorem pos (b : Bool) : 0 < l.len b := (h.long b).pos

theorem total_level (b : Bool) : l.J b + l.len b = l.K :=
  Nat.add_sub_of_le (Nat.sub_pos_iff_lt.mp (h.pos b)).le

theorem ok (hx : x ∈ d.domain s₀) : d.OK l s₀ x := ⟨h, hx⟩

end Fits

/-! ### Scalar fixed point -/

variable (d l)

/-- Leg boundary data given turnaround clock 1 + the last input. -/
def trial (b : Bool) (w : Inputs P Z × ℝ) : P × Knot Z :=
  (w.1.1, w.1.2.t b, w.1.2.2, d.energy (w.1.1, w.2))

/-- Terminal clock offset from 1. -/
def offsetTrial (b : Bool) (w : Inputs P Z × ℝ) : ℝ :=
  (d.mix b (l.J b) (l.len b) false (d.trial b w) (l.len b)).1 - 1

/-- Fixed-point map. -/
def mean (w : Inputs P Z × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d.offsetTrial l true w + d.offsetTrial l false w)

/-- Offset for turnaround. -/
def offset (x : Inputs P Z) : ℝ :=
  rootNear (fun a => a - d.mean l (x, a)) 0

variable {d l}

namespace Fits

variable (h : d.Fits l s₀)
include h

theorem trial_tube (b : Bool) :
    Tube (3 * d.ρ / 2) (d.trial b) ((d.p₀, s₀), 0) (d.p₀, d.anchor (s₀.t b)) (3 * d.r / 256) := by
  have hw := Tube.id ((d.p₀, s₀), (0 : ℝ)) (3 * d.ρ / 2)
  have he := (d.energy_tube.comp (hw.fst.fst.prodMk hw.snd) (by est [d.ρpos])).mono
    (show d.r / 128 ≤ 3 * d.r / 256 by est [d.rpos])
  have hx := hw.fst.mono (show 3 * d.ρ / 2 ≤ 3 * d.r / 256 by est [d.ρsmall])
  rw [Data.anchor, ← h.record]
  cases b
  · exact hx.fst.prodMk (hx.snd.fst.snd.prodMk (hx.snd.snd.prodMk he))
  · exact hx.fst.prodMk (hx.snd.fst.fst.prodMk (hx.snd.snd.prodMk he))

theorem offsetTrial_ab (b : Bool) :
    ABound (3 * d.ρ / 2) (d.offsetTrial l b) ((d.p₀, s₀), 0) (d.ρ / 16) :=
  (h.trial_tube b).post ((h.target b).clock_tube b (h.long b) false).ab
    (by est [d.rpos])

theorem mean_ab :
    ABound (3 * d.ρ / 2) (d.mean l) ((d.p₀, s₀), 0) (d.ρ / 16) :=
  ((ABound.const _).mul ((h.offsetTrial_ab true).add (h.offsetTrial_ab false))).mono
    (by est)

theorem offset_spec :
    ABound d.ρ (d.offset l) (d.p₀, s₀) (d.ρ / 16) ∧
    ∀ x ∈ d.domain s₀, d.offset l x = d.mean l (x, d.offset l x) := by
  have hb := h.mean_ab.shrink (show d.ρ ≤ _ by est [d.ρpos])
  obtain ⟨hb, he⟩ := hb.fixed d.ρpos (by est [d.ρpos])
  exact ⟨hb, fun x hx => (he x hx).1⟩

end Fits

/-! ### Matched paths -/

variable (d l)

def input (b : Bool) (x : Inputs P Z) : P × Knot Z :=
  d.trial b (x, d.offset l x)

/-- Knots of a matched path, at the block boundaries. -/
def path (b : Bool) (x : Inputs P Z) : ℕ → Knot Z :=
  d.mix b (l.J b) (l.len b) false (d.input l b x)

/-- With parameter (i.e. block input). -/
def node (b : Bool) (x : Inputs P Z) (j : ℕ) : P × Knot Z :=
  (x.1, d.path l b x j)

def first (b : Bool) (x : Inputs P Z) : Knot Z :=
  d.path l b x 0

def last (b : Bool) (x : Inputs P Z) : Knot Z :=
  d.path l b x (l.len b)

/-- Nominal lane center. -/
def refKnot (s₀ : Ports Z) (b : Bool) (j : ℕ) : Knot Z :=
  lane (l.len b) j (d.anchor (s₀.t b))

variable {d l}

namespace Fits

variable (h : d.Fits l s₀)
include h

theorem ref_mem (b : Bool) {j} (hj : j < l.len b) :
    d.refKnot l s₀ b j ∈ d.core :=
  d.lane_mem (h.clocks b) hj

theorem input_tube (b : Bool) :
    Tube d.ρ (d.input l b) (d.p₀, s₀) (d.p₀, d.anchor (s₀.t b)) (3 * d.r / 256) :=
  (h.trial_tube b).comp
    ((Tube.id _ _).prodMk (Tube.of_ab (h.offset_spec.1.mono (by est [d.ρpos]))))
    (by est [d.ρpos])

/-- Uniform tracking of the model, on the whole mixed-input tube. -/
theorem node_tube (b : Bool) (j : ℕ) :
    Tube d.ρ (fun x => d.node l b x j) (d.p₀, s₀) (d.p₀, d.refKnot l s₀ b j) (d.r / 32) := by
  have hp := ((h.target b).mix_tube b (l.len b) false j
    (show 0 ≤ d.r / 64 by est [d.rpos]) (by est [d.rpos])).comp
      (h.input_tube b) (by est [d.rpos])
  exact ((Tube.id _ _).fst.mono (by est [d.ρsmall, d.rpos])).prodMk
    (hp.mono (by est [d.ρsmall, d.rpos]))

theorem tip_tube (b : Bool) :
    Tube d.ρ (fun x => (x.1, d.last l b x)) (d.p₀, s₀) (d.p₀, d.tip) (d.r / 32) := by
  have hf := ((h.target b).clock_tube b (h.long b) false).comp
    (h.input_tube b) (by est [d.rpos])
  have hg := h.node_tube b (l.len b)
  have he : (d.refKnot l s₀ b (l.len b)).2 = d.tip.2 := by
    rw [refKnot, lane, we_self, one_mul]
    rfl
  have hk := hg.snd.snd
  dsimp only at hk
  rw [he] at hk
  exact hg.fst.prodMk ((hf.mono (by est [d.ρsmall, d.rpos])).prodMk hk)

theorem first_ab (b : Bool) :
    ABound d.ρ (fun x => (x.1, d.first l b x)) (d.p₀, s₀) d.M :=
  (h.node_tube b 0).ab_total.mono (by
    est [d.bound _ (d.band_center (h.ref_mem b (h.pos b)).1), d.small])

end Fits

namespace OK

variable (h : d.OK l s₀ x)
include h

theorem offset_eq : d.offset l x = d.mean l (x, d.offset l x) :=
  h.offset_spec.2 x h.mem

theorem offset_le : ‖d.offset l x‖ ≤ d.ρ / 16 :=
  h.offset_spec.1.bound x h.mem

theorem input_mem (b : Bool) : d.input l b x ∈ ball (d.p₀, d.anchor (s₀.t b)) (2 * d.r) :=
  ((h.input_tube b).bound h.mem).trans_lt (by est [d.rpos])

theorem track (b : Bool) :
    d.Track b (l.J b) (l.len b) x.1 (d.path l b x) :=
  (h.target b).mix_track b _ false (h.input_mem b)

theorem edge_eq (b : Bool) :
    edge false (d.first l b x) (d.last l b x) =
      (x.2.t b, x.2.2, d.energy (x.1, d.offset l x)) :=
  (h.target b).mix_edge b _ false (h.input_mem b)

theorem first_clock (b : Bool) :
    (d.first l b x).1 = x.2.t b :=
  congrArg Prod.fst (h.edge_eq b)

theorem last_z (b : Bool) :
    (d.last l b x).2.1 = x.2.2 :=
  congrArg (fun q => q.2.1) (h.edge_eq b)

theorem last_energy (b : Bool) :
    (d.last l b x).2.2 = d.energy (x.1, d.offset l x) :=
  congrArg (fun q => q.2.2) (h.edge_eq b)

theorem tip_near (b : Bool) :
    dist (x.1, d.last l b x) (d.p₀, d.tip) ≤ d.r / 32 :=
  (h.tip_tube b).bound h.mem

theorem tip_mem (b : Bool) :
    (x.1, d.last l b x) ∈ ball (d.p₀, d.tip) (64 * d.r) :=
  (h.tip_near b).trans_lt (by est [d.rpos])

theorem last_regular (b : Bool) :
    Regular (d.engine.c x.1) (d.last l b x).1 (d.last l b x).2.2 :=
  (d.regular (x.1, d.last l b x)
    (ball_subset_thickening d.tip_center _ (h.tip_mem b))).1

/-! ### Reflection across the turn -/

theorem turn_pos : 0 < 1 + d.offset l x := by est [h.offset_le, d.ρ_lt, d.small]

theorem last_neg (b : Bool) : (d.last l b x).2.2 < 0 :=
  (h.last_energy b).trans_lt (turnEnergy_neg (h.last_regular b).pos h.turn_pos)

theorem reflected (b : Bool) : d.last l (!b) x = d.mirror (x.1, d.last l b x) := by
  have ht : clock (d.engine.c x.1) 0 (d.last l b x).2.2 = 1 + d.offset l x := by
    rw [h.last_energy]
    exact clock_turnEnergy (h.last_regular b).pos h.turn_pos
  have he : d.offset l x =
      (1 / 2 : ℝ) * (((d.last l true x).1 - 1) + ((d.last l false x).1 - 1)) :=
    h.offset_eq
  simp only [Data.mirror, turn, ht]
  refine Prod.ext ?_ (Prod.ext ((h.last_z _).trans (h.last_z b).symm)
    ((h.last_energy _).trans (h.last_energy b).symm))
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> est [he]

theorem last_join :
    toReduced (d.engine.κ x.1) (d.engine.c x.1) true (dy l.K) (d.last l true x) =
      toReduced (d.engine.κ x.1) (d.engine.c x.1) false (dy l.K) (d.last l false x) := by
  have he := h.reflected false
  rw [Bool.not_false] at he
  rw [he]
  exact toReduced_turn (h.last_regular false) (h.last_neg false) _ false _

end OK
end Setup

/-!
## Part 3: Convergence at a parabolic seam

At the near end of a leg, let a knot be given with the parabolic seam
condition, subject to buffers. It generates an infinite leg. Yes, there
is an expanding direction (energy); this is kept under control by
the condition on the trajectory.

Now vary the turnaround level K in our matched construction, fixing
ports from this seam. Compare the infinite and finite paths over
their common levels, using the stability estimate with the same
mixed Green kernel as before. They have the same initial clock. At the
terminal level:

* The angular records agree in the limit (seam condition).
* The energy difference, which has only a boundedness guarantee here,
  is suppressed geometrically by the kernel.

Hence a vanishing difference at the start. In particular, if seams are
given on both sides with common limiting angular record, the starting
points of our matched excursion converge on each side.
-/

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable (d : Setup P Z)

/-! ### Infinite leg -/

def tail (b : Bool) (J : ℕ) (a : Knot Z) : ℕ → Knot Z
  | 0 => a
  | j + 1 => d.advance b (J + j) (d.p₀, tail b J a j)

def tol : ℝ := d.r ^ 2 / 16

theorem tol_pos : 0 < d.tol := div_pos (pow_pos d.rpos _) (by est)

/-- Seam hypotheses, collected. -/
structure Start (b : Bool) (J : ℕ) (a : Knot Z) (z : Z)
    (I : ℕ → Reduced Z → Prop) : Prop extends Seam d.engine d.p₀ d.z₀ d.δ d.tol b J a z I where
  high : d.High J
  near : ∃ t ∈ Icc (1 / 8) 1, a ∈ ball (t, d.z₀, 0) d.ρ

private def Near (x : Knot Z) (R : ℝ) : Prop :=
  ∃ t ∈ Icc (1 / 8) 1, dist x (t, d.z₀, 0) ≤ R

private theorem seam_core {t} (ht : t ∈ Icc (1 / 8) 1) :
    (t, d.z₀, 0) ∈ d.core :=
  ⟨⟨⟨ht.1, ht.2.trans (by est)⟩, rfl, show d.e₀ / 4 ≤ 0 by est [d.e₀_neg], le_rfl⟩, ht.2⟩

variable {d} {b : Bool} {J : ℕ} {a : Knot Z} {z : Z} {I : ℕ → Reduced Z → Prop}

private theorem Near.safe {x : Knot Z} {R : ℝ} (h : d.Near x R) (hR : R ≤ 8 * d.r) :
    d.Safe (d.p₀, x) := by
  obtain ⟨t, ht, hd⟩ := h
  exact ⟨_, d.seam_core ht, (max_le ((dist_self _).trans_le (dist_nonneg.trans hd)) hd).trans hR⟩

private theorem Near.step {x : Knot Z} {R : ℝ} (h : d.Near x R)
    {k : ℕ} (hk : d.High k) (hR : R ≤ 8 * d.r)
    (he : ‖(d.advance b k (d.p₀, x)).2.2‖ ≤ R + d.fee k * d.r) :
    d.Near (d.advance b k (d.p₀, x)) (R + d.fee k * d.r) := by
  have hf := (h.safe hR).residual_le b hk
  obtain ⟨t, ht, hd⟩ := h
  refine ⟨1 / 8 * (t + 7), ⟨by est [ht.1], by est [ht.2]⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right]
  refine max_le ?_ (max_le ?_ he)
  · have hdx : dist x.1 t ≤ R := (le_max_left ..).trans hd
    have hfx := (norm_fst_le _).trans hf
    simp only [advance_eq, slope, diagonal_apply, Prod.fst_add]
    est [hdx, hfx]
  · simp only [advance_eq, slope, diagonal_apply, Prod.snd_add, Prod.fst_add, add_zero, one_smul]
    rw [dist_eq_norm, add_sub_right_comm]
    have hdx : dist x.2.1 d.z₀ ≤ R :=
      (le_max_left ..).trans ((le_max_right ..).trans hd)
    exact norm_add_le_of_le ((dist_eq_norm ..).symm.trans_le hdx)
      ((norm_fst_le _).trans ((norm_snd_le _).trans hf))

namespace Start

variable (h : d.Start b J a z I)
include h

/-- Within a block, propagate the seam invariant. -/
private theorem run {k : ℕ} (hk : J ≤ k) {x : Knot Z} (hx : d.Safe (d.p₀, x)) {n}
    (hi : I n (toReduced (d.engine.κ d.p₀) d.c₀ b (dy k) x))
    {m} (hm : m ≤ steps k) :
    I (n + m) (toReduced (d.engine.κ d.p₀) d.c₀ b (dy k)
      (d.run b k m (d.p₀, x)).1) := by
  have hv := h.high.mono hk
  induction m with
  | zero => exact hi
  | succ m ih =>
    have hg := hx.run_good b hv hm
    have hm' := Nat.le_of_succ_le hm
    rw [d.run_next] at hg ⊢
    exact h.step k hk _ (hx.run_good b hv hm') hg (n + m) (ih hm')

/-- Energy bound at the seam controls the expanding direction. -/
private theorem thru {k : ℕ} (hk : J ≤ k) {x : Knot Z} (hx : d.Safe (d.p₀, x)) {n}
    (hi : I n (toReduced (d.engine.κ d.p₀) d.c₀ b (dy k) x)) :
    I (n + steps k) (toReduced (d.engine.κ d.p₀) d.c₀ b (dy (k + 1))
      (d.advance b k (d.p₀, x))) ∧
    ‖(d.advance b k (d.p₀, x)).2.2‖ ≤ d.r / 4 := by
  have hv := h.high.mono hk
  have hs := h.run hk hx hi le_rfl
  constructor
  · exact (hx.advance_reduced b hv).symm ▸ hs
  · let y := (d.run b k (steps k) (d.p₀, x)).1
    obtain ⟨_, hy, hd⟩ := hx.run_near b hv le_rfl
    obtain ⟨hg, hr⟩ := d.regular (d.p₀, y)
      (ball_subset_thickening (d.band_center hy) _
        (mem_ball.mpr (hd.trans_lt (by est [d.rpos]))))
    have he := h.energy _ _ hs
    change Regular d.c₀ y.1 y.2.2 at hg
    rw [hg.energy_eq (dy_pos k)] at he
    change d.r < radius (d.engine.κ d.p₀) d.c₀ y.1 y.2.2 at hr
    change |radius (d.engine.κ d.p₀) d.c₀ y.1 y.2.2 * y.2.2| ≤ d.r ^ 2 / 16 at he
    show ‖(2 : ℝ) ^ 2 * y.2.2‖ ≤ d.r / 4
    est [he, hr, d.rpos]

open Finset

theorem spec (j : ℕ) :
    I (count J j) (toReduced (d.engine.κ d.p₀) d.c₀ b (dy (J + j)) (d.tail b J a j)) ∧
    d.Safe (d.p₀, d.tail b J a j) := by
  let R j := d.r / 4 + ∑ i ∈ range j, d.fee (J + i) * d.r
  have hr j : R j ≤ 8 * d.r :=
    (add_le_add le_rfl (h.high.sum_fee_mul j)).trans (by est [d.rpos, d.ρ_lt])
  suffices I (count J j) (toReduced (d.engine.κ d.p₀) d.c₀ b (dy (J + j)) (d.tail b J a j)) ∧
      d.Near (d.tail b J a j) (R j) from ⟨this.1, this.2.safe (hr j)⟩
  have hq j : d.r / 4 ≤ R j :=
    le_add_of_nonneg_right (sum_nonneg (fun _ _ => mul_nonneg (d.fee_pos _).le d.rpos.le))
  induction j with
  | zero =>
    rw [count_zero, Nat.add_zero, tail]
    obtain ⟨t, ht, hd⟩ := h.near
    exact ⟨h.start, t, ht,
      (mem_ball.mp hd).le.trans ((by est [d.rpos, d.ρsmall] : d.ρ ≤ d.r / 4).trans (hq 0))⟩
  | succ j ih =>
    rw [tail, count_succ, ← Nat.add_assoc]
    obtain ⟨hi, he⟩ := h.thru (Nat.le_add_right ..) (ih.2.safe (hr j)) ih.1
    have hR : R (j + 1) = R j + d.fee (J + j) * d.r := by
      simp only [R, sum_range_succ, add_assoc]
    rw [hR]
    exact ⟨hi, ih.2.step (h.high.add j) (hr j) ((he.trans (hq (j + 1))).trans_eq hR)⟩

theorem track (n : ℕ) : d.Track b J n d.p₀ (d.tail b J a) :=
  ⟨h.high, fun i _ => (h.spec i).2, fun _ _ => by rw [tail]⟩

open Filter

theorem tends : Tendsto (fun j => (d.tail b J a j).2.1) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(count_strictMono J).tendsto_atTop.eventually (h.lim ε hε)] with i hi
  exact hi _ (h.spec i).1

theorem bound (j : ℕ) : ‖d.tail b J a j‖ ≤ d.M := by
  obtain ⟨y, hy, hd⟩ := (h.spec j).2
  have hd' : dist (d.tail b J a j) y ≤ 8 * d.r := (le_max_right ..).trans hd
  est [d.knot_bound (d.band_center hy.1), hd', d.small, norm_sub_norm_le (d.tail b J a j) y]

end Start

/-! ### Comparison -/

open Finset

/-- Terminal-energy weights are even more localized than the decay of
the block fees. -/
private theorem sum_weighted (d : Setup P Z) (J n : ℕ) :
    ∑ i ∈ range n, d.fee (J + i) * we n i ≤ d.fee (J + n) := by
  induction n with
  | zero => exact (sum_range_zero _).trans_le (d.fee_pos _).le
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc, d.fee_add _ 1]
    have he : ∑ i ∈ range n, d.fee (J + i) * we (n + 1) i =
        (∑ i ∈ range n, d.fee (J + i) * we n i) * (1 / 4) := by
      rw [sum_mul]
      refine sum_congr rfl (fun i hi => ?_)
      have hi' := mem_range.mp hi
      rw [we, we, show (n + 1) - i = (n - i) + 1 by omega, pow_succ, mul_assoc]
    rw [he, show we (n + 1) n = 1 / 4 by rw [we, Nat.add_sub_cancel_left, pow_one],
      show dy 1 = 1 / 2 by rw [dy, pow_one]]
    est [ih]

/-- Stability with same initial clock. A fixed bound C on the terminal-energy
mismatch suffices. -/
private theorem Track.compare {p n x y} (hx : d.Track b J n p x)
    (hy : d.Track b J n p y) (ht : (x 0).1 = (y 0).1)
    {C : ℝ} (hC : dist (x n).2.2 (y n).2.2 ≤ C) :
    dist (x 0) (y 0) ≤ 2 * dist (x n).2.1 (y n).2.1 +
      (we n 0 + 2 * d.fee (J + n)) * C := by
  let w j := x j - y j
  let z := dist (x n).2.1 (y n).2.1
  let f i := d.residual b (J + i) (p, x i) - d.residual b (J + i) (p, y i)
  have hp := dist_nonneg.trans hC
  have hw : (mixed Z false).Solves n (edge false (w 0) (w n)) f w := by
    refine ⟨fun i hi => ?_, rfl⟩
    dsimp only [w]
    rw [hx.step i hi, hy.step i hi, d.advance_sub]
    rfl
  have hf i (hi : i < n) : ‖f i‖ ≤ d.fee (J + i) * ‖w i‖ := by
    have hl := (hx.safe i hi).residual_lip b (hx.high.add i) (hy.safe i hi)
    rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hl
    exact hl
  have hs : ∑ i ∈ range n, d.fee (J + i) ≤ 1 / 2 :=
    (hx.high.sum_fee n).trans (by est [d.ρ_lt, d.r_lt])
  have hb j : ‖(mixed Z false).base n j (edge false (w 0) (w n))‖ ≤ z + we n j * C := by
    have hz : z ≤ z + we n j * C :=
      le_add_of_nonneg_right (mul_nonneg (we_pos _ _).le hp)
    have he : (w 0).1 = 0 := sub_eq_zero.mpr ht
    rw [mixed_base]
    change ‖(wt j * (w 0).1, (w n).2.1, we n j * (w n).2.2)‖ ≤ _
    rw [he, mul_zero, Prod.norm_def, Prod.norm_def, norm_zero, norm_mul,
      Real.norm_of_nonneg (we_pos _ _).le]
    refine max_le (dist_nonneg.trans hz) (max_le ((dist_eq_norm ..).symm.trans_le hz) ?_)
    exact (mul_le_mul_of_nonneg_left ((dist_eq_norm ..).symm.trans_le hC) (we_pos _ _).le).trans
      (le_add_of_nonneg_left dist_nonneg)
  rw [dist_eq_norm]
  refine ((mixed Z false).stable hw (fun _ _ => (d.fee_pos _).le) hs hf (fun _ _ => hb _)
    0 (Nat.zero_le _)).trans ?_
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  change _ ≤ 2 * z + _
  est [hs, d.sum_weighted J n, hp, show 0 ≤ z from dist_nonneg]

open Filter

variable {l : Layout} {s₀ s : Ports Z}

private def modulus (d : Setup P Z) (b : Bool) (J : ℕ) (a : Knot Z) (z : Z) (n : ℕ) : ℝ :=
  2 * dist z (d.tail b J a n).2.1 + (we n 0 + 2 * d.fee (J + n)) * (d.M + d.M)

private theorem Start.tendsto_modulus (hs : d.Start b J a z I) :
    Tendsto (d.modulus b J a z) atTop (𝓝 0) := by
  have he : Tendsto (fun n => we n 0) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by est) (by est)
  have hf : Tendsto (fun n => d.fee (J + n)) atTop (𝓝 0) :=
    d.tendsto_fee.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n J) tendsto_id)
  unfold modulus
  simpa only [dist_self, mul_zero, zero_mul, add_zero] using
    (((tendsto_const_nhds (x := z)).dist hs.tends).const_mul (2 : ℝ)).add
      ((he.add (hf.const_mul 2)).mul_const (d.M + d.M))

private theorem OK.end_dist (h : d.OK l s₀ (d.p₀, s))
    (hs : d.Start b (l.J b) a s.2 I) (ha : a.1 = s.t b) :
    dist (d.first l b (d.p₀, s)) a ≤ d.modulus b (l.J b) a s.2 (l.len b) := by
  have hl := (h.tip_tube b).snd.ab_total.bound _ h.mem
  have hl' : ‖d.last l b (d.p₀, s)‖ ≤ d.M :=
    hl.trans (by dsimp; est [d.knot_bound d.tip_center, d.small])
  have he : dist (d.last l b (d.p₀, s)).2.2
      (d.tail b (l.J b) a (l.len b)).2.2 ≤ d.M + d.M :=
    (le_max_right ..).trans ((le_max_right ..).trans
      ((dist_le_norm_add_norm ..).trans (add_le_add hl' (hs.bound _))))
  have hcomp := (h.track b).compare (hs.track _) ((h.first_clock b).trans ha.symm) he
  have hz := h.last_z b
  unfold last at hz
  rw [hz] at hcomp
  exact hcomp

theorem Base.converges {J} (h : d.Base J s₀) (hs : s ∈ ball s₀ d.ρ)
    (hi : Seam d.engine d.p₀ d.z₀ d.δ d.tol b (J b) a s.2 I)
    (ht : a.1 = s.t b)
    (ha : a ∈ ball (s₀.t b, d.z₀, 0) d.ρ) :
    Tendsto (fun K => d.first ⟨J, K⟩ b (d.p₀, s)) atTop (𝓝 a) := by
  have hx : (d.p₀, s) ∈ d.domain s₀ :=
    max_lt ((dist_self _).trans_lt d.ρpos) hs
  have he : d.Start b (J b) a s.2 I := ⟨hi, h.high b, _, h.clocks b, ha⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (h.eventually_fits.mono (fun _ hk => (hk.ok hx).end_dist he ht))
    (he.tendsto_modulus.comp (tendsto_len J b))

end Setup
end Legs
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
