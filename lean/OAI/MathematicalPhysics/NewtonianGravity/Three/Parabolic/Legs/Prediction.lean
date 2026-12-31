module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs.Output
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAlgIterate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits

/-!
# Prediction through both legs

NC despite ill-conditioning. Use the small analytic-iterate algorithm
within a block. Between blocks, solve by Newton in the preconditioned
coordinates, again using analytic bounds.

## Part 1: Systems suitable for parallel Newton

* The mixed paths are already computed by a stable Green contraction.
* Matching is also a well-conditioned fixed point.
* To propagate a **full** endpoint along a leg — including the expanding
  coordinate — use a weighted preconditioner. Compute first a dummy
  mixed path. It uses all available coordinates at the given end except
  for the expanding coordinate in the direction of travel (so, the
  energy if given the left end). The missing mixed datum at the
  other end is filled by a fixed rough hint. Now measure the difference
  of the two paths divided by the weight, namely the expanding factor
  normalized to be 1 at the destination. This new system is stable
  for **both** the mixed and the fully one-sided boundary conditions!
  Using the former, we show that the normalized difference is
  uniformly small. Using the latter, we can compute that difference
  in parallel with boundary input just at the given end.

Here we prepare the estimates and the preconditioned systems independently
of the computational proofs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Metric Set OAI.MathematicalPhysics.NewtonianGravity.NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ### The two well-conditioned fixed points -/

lemma fixed_head
    {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r s M : ℝ} {x y : E} {z : F} {f : E × F → G}
    (hf : ABound s f (y, z) M) (hx : dist x y ≤ r) (hr : r < s) :
    ABound r (fun u => f (x, u)) z M := by
  have h : Tube r (fun _ => x) z y r :=
    (ABound.const _).mono ((dist_eq_norm ..).symm.trans_le hx)
  exact (h.prodMk (Tube.id z r)).post hf hr

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {d : Setup P Z} {J n : ℕ} {t : ℝ} {q : P × Knot Z}

lemma Target.dev_small (h : d.Target J t) (b : Bool) (n : ℕ) (L : Bool)
    (hq : dist q (d.p₀, d.anchor t) ≤ d.r) :
    (mixed Z L).Small d.r n 0 (d.forcing b J n q) (d.dev b J n L q) := by
  have hr : d.r < 2 * d.r := by est [d.rpos]
  have hq' : q ∈ ball (d.p₀, d.anchor t) (2 * d.r) := hq.trans_lt hr
  refine ⟨h.dev_solves b n L hq', fun j _ =>
    ((h.dev_ab b n L j).bound q hq').trans_lt (by est [d.rpos, d.ρ_lt]),
    _, ?_, fun _ hi => fixed_head (h.forcing_ab b hi) hq hr⟩
  rw [norm_zero, zero_add]
  exact (h.high.sum_fee_mul n).trans (by est [d.rpos, d.ρ_lt])

lemma Target.forcing_safe (h : d.Target J t)
    (hq : dist q (d.p₀, d.anchor t) ≤ d.r) {i} (hi : i < n)
    {v : Knot Z} (hv : ‖v‖ < d.r) :
    d.Safe (q.1, lane n i q.2 + v) :=
  ⟨_, d.lane_mem h.mem hi, (Target.close hq hv.le n i).trans (by est [d.rpos])⟩

namespace OK

variable {l : Layout} {s₀ : Ports Z} {x : Inputs P Z}
    (h : d.OK l s₀ x)
include h

lemma offset_small :
    ABound d.ρ (fun u => d.mean l (x, u)) 0 (d.ρ / 4) ∧
    ‖d.offset l x‖ < d.ρ ∧
    d.offset l x = d.mean l (x, d.offset l x) :=
  ⟨(fixed_head h.mean_ab (mem_ball.mp h.mem).le (by est [d.ρpos])).mono (by est [d.ρpos]),
   h.offset_le.trans_lt (by est [d.ρpos]), h.offset_eq⟩

lemma trial_close (b : Bool) {u : ℝ} (hu : ‖u‖ < d.ρ) :
    dist (d.trial b (x, u)) (d.p₀, d.anchor (s₀.t b)) ≤ d.r :=
  ((h.trial_tube b).bound
    (mem_ball.mpr ((max_lt (mem_ball.mp h.mem)
      ((dist_zero_right u).trans_lt hu)).trans (by est [d.ρpos])))).trans
        (by est [d.rpos])

lemma energy_mem {u : ℝ} (hu : ‖u‖ < d.ρ) : (x.1, u) ∈ ball (d.p₀, 0) (2 * d.ρ) :=
  (max_lt ((le_max_left ..).trans_lt h.mem) ((dist_zero_right u).trans_lt hu)).trans
    (by est [d.ρpos])

end OK
end Setup

/-! ### Preconditioning in either direction -/

/-- Index of the given end. L = true means left. -/
def focus (L : Bool) (n : ℕ) := if L then 0 else n

lemma focus_le (L : Bool) (n : ℕ) : focus L n ≤ n := by
  cases L
  · exact le_rfl
  · exact Nat.zero_le _

def weight (L : Bool) (n j : ℕ) : ℝ := if L then we n j else wt j

def ratio (L : Bool) : ℝ := if L then 1 / 4 else 8

lemma weight_pos (L : Bool) (n j : ℕ) : 0 < weight L n j := by
  cases L
  · exact wt_pos _
  · exact we_pos ..

lemma weight_le (L : Bool) (n j : ℕ) : weight L n j ≤ 1 := by
  cases L
  · exact wt_le _
  · exact we_le ..

lemma weight_ratio (L : Bool) {n j} (hj : j < n) :
    weight L n j = ratio L * weight L n (j + 1) := by
  cases L
  · show wt j = 8 * wt (j + 1)
    est [wt_succ j]
  · show we n j = 1 / 4 * we n (j + 1)
    est [we_succ hj]

lemma weight_step (L : Bool) {n j} (hj : j < n) :
    weight L n j ≤ 8 * weight L n (j + 1) :=
  (weight_ratio L hj).trans_le
    (mul_le_mul_of_nonneg_right (by unfold ratio; split <;> est) (weight_pos ..).le)

/-- Green kernel in the new variables. If oneSided, take all boundary
data at the given end. Otherwise keep the mixed conditions (with the
angular data at the given end). -/
def shifted (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L oneSided : Bool) : Green (Knot Z) :=
  (Green.scalar ℝ (!oneSided || L) (ratio L * (1 / 8)) (by
    cases L <;> cases oneSided <;> dsimp [Green.stableDir, ratio] <;> est)).prod
  ((Green.scalar Z L (ratio L) (by
    cases L <;> dsimp [Green.stableDir, ratio] <;> est)).prod
   (Green.scalar ℝ (oneSided && L) (ratio L * 4) (by
    cases L <;> cases oneSided <;> dsimp [Green.stableDir, ratio] <;> est)))

variable {P Z : Type}

section
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma shifted_apply (L m : Bool) (x : Knot Z) :
    (shifted Z L m).A x = ratio L • slope Z x := by
  change diagonal Z (ratio L * (1 / 8)) (ratio L) (ratio L * 4) x = _
  rw [slope, diagonal_apply, diagonal_apply]
  vector

lemma shifted_mixed (L : Bool) (x y : Knot Z) :
    (shifted Z L false).edge x y = edge L x y := by cases L <;> rfl

lemma shifted_one (L : Bool) (n : ℕ) (u : ℕ → Knot Z) :
    (shifted Z L true).edge (u 0) (u n) = u (focus L n) := by cases L <;> rfl

/-- Weight-normalized difference. -/
def delta (L : Bool) (n : ℕ) (x y : ℕ → Knot Z) (j : ℕ) :=
  (weight L n j)⁻¹ • (x j - y j)

lemma weight_delta (L : Bool) (n : ℕ) (x y : ℕ → Knot Z) (j : ℕ) :
    weight L n j • delta L n x y j = x j - y j :=
  smul_inv_smul₀ (weight_pos ..).ne' _

lemma via_delta (L : Bool) (n : ℕ) (x y : ℕ → Knot Z) (j : ℕ) :
    x j = y j + weight L n j • delta L n x y j := by
  rw [weight_delta, add_sub_cancel]

end

namespace Setup

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

variable (d : Setup P Z)

/-- Forcing in the normalized difference equation, given the reference
solution y (only the same-index y is used). -/
def shiftedForce (b : Bool) (J n : ℕ) (p : P) (L : Bool)
    (y : ℕ → Knot Z) (i : ℕ) (v : Knot Z) : Knot Z :=
  (weight L n (i + 1))⁻¹ •
    (d.residual b (J + i) (p, y i + weight L n i • v) - d.residual b (J + i) (p, y i))

variable {d} {b : Bool} {J n : ℕ} {p : P} {x y : ℕ → Knot Z}

namespace Track

variable (hx : d.Track b J n p x) (hy : d.Track b J n p y)
include hx hy

lemma delta_step (L m : Bool) {i} (hi : i < n) :
    delta L n x y (i + 1) = (shifted Z L m).A (delta L n x y i) +
      d.shiftedForce b J n p L y i (delta L n x y i) := by
  rw [shiftedForce, ← via_delta, shifted_apply, delta,
    hx.step i hi, hy.step i hi, d.advance_sub, smul_add]
  dsimp only
  rw [← weight_delta L n, map_smul, smul_smul, weight_ratio L hi]
  rw [mul_comm (ratio L), inv_mul_cancel_left₀ (weight_pos ..).ne']

lemma force_lip (L : Bool) {i} (hi : i < n) :
    ‖d.shiftedForce b J n p L y i (delta L n x y i)‖ ≤
      8 * d.fee (J + i) * ‖delta L n x y i‖ := by
  have hl := (hx.safe i hi).residual_lip b (hx.high.add i) (hy.safe i hi)
  have hw := weight_pos L n (i + 1)
  rw [shiftedForce, ← via_delta, norm_smul, norm_inv, Real.norm_of_nonneg hw.le,
    inv_mul_le_iff₀ hw, ← dist_eq_norm]
  refine hl.trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
    ← weight_delta L n, norm_smul, Real.norm_of_nonneg (weight_pos ..).le]
  est [weight_step L hi, d.fee_pos (J + i)]

omit hx in
lemma force_ab (L : Bool) {i} (hi : i < n) :
    ABound d.r (d.shiftedForce b J n p L y i) 0 (2 * d.fee (J + i) * d.r) := by
  have hw := weight_pos L n i
  obtain ⟨_, hc, hd⟩ := hy.safe i hi
  have hr := d.residual_ab b (hy.high.add i) hc
  have hr' : ABound (8 * d.r) (d.residual b (J + i)) (p, y i) _ :=
    hr.move ((add_le_add_left hd _).trans (by est))
  have hv := hr'.variation (show weight L n i * d.r ≤ _ by est [weight_le L n i, d.rpos])
  let z := fun v => (p, y i + weight L n i • v)
  have hz : z 0 = (p, y i) := by simp only [z, smul_zero, add_zero]
  have hpos := mul_pos hw d.rpos
  have ht : Tube d.r z 0 (z 0) (weight L n i * d.r) := by
    rw [hz]
    have hp : Tube d.r (fun _ => p) (0 : Knot Z) p (weight L n i * d.r) :=
      (ABound.zero.mono hpos.le).congr (fun _ _ => sub_self _)
    have hid := (Tube.id (0 : Knot Z) d.r).ab_of_zero
    have hc' := (ABound.const (weight L n i) (r := d.r) (x := (0 : Knot Z))).mono
      (Real.norm_of_nonneg hw.le).le
    exact hp.prodMk ((hc'.smul hid).congr (fun _ _ => add_sub_cancel_left ..))
  have ha := ABound.comp (by rw [hz]; exact hv) ht.ab hpos
  have hw' := weight_pos L n (i + 1)
  refine ((ABound.const _).smul ha).mono ?_
  rw [norm_inv, Real.norm_of_nonneg hw'.le, inv_mul_le_iff₀ hw']
  est [weight_step L hi, d.rpos, d.fee_pos (J + i)]

/-- If the *mixed* data for δ are small, then the *one-sided*
problem is also a uniformly tiny Green problem. -/
lemma delta_small (L : Bool)
    (he : ‖edge L (delta L n x y 0) (delta L n x y n)‖ ≤ d.r / 16) :
    (shifted Z L true).Small d.r n (delta L n x y (focus L n))
      (d.shiftedForce b J n p L y) (delta L n x y) := by
  have hs := hx.high.sum_fee n
  have hb j (hj : j ≤ n) : ‖delta L n x y j‖ ≤ d.r / 8 := by
    have hh := (shifted Z L false).stable_le
      ⟨fun _ hi => hx.delta_step hy L false hi, shifted_mixed ..⟩
      (fun _ _ => mul_nonneg (by est) (d.fee_pos _).le)
      (by rw [← Finset.mul_sum]; est [hs, d.ρ_lt, d.r_lt])
      (fun _ hi => hx.force_lip hy L hi) hj
    exact hh.trans (by est [he])
  refine ⟨⟨fun _ hi => hx.delta_step hy L true hi, shifted_one ..⟩,
    fun j hj => (hb j hj).trans_lt (by est [d.rpos]), _, ?_, fun _ hi => hy.force_ab L hi⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  est [hs, d.ρ_lt, d.r_lt, d.rpos, hb _ (focus_le L n)]

end Track
end Setup

/-! ### Getting the reference solution -/

/-- Boundary datum for the missing coordinate. -/
def missing (L : Bool) (q : Knot Z) := if L then q.2.2 else q.1

/-- Complete the mixed data by a rough hint for this datum. -/
def patch (L : Bool) (q : Knot Z) (hint : ℝ) : Knot Z :=
  if L then (q.1, q.2.1, hint) else (hint, q.2)

lemma patch_edge (L : Bool) (n : ℕ) (x : ℕ → Knot Z) (hint : ℝ) :
    patch L (x (focus L n)) hint = patch L (edge L (x 0) (x n)) hint := by cases L <;> rfl

lemma patch_close [PseudoMetricSpace Z] (L : Bool) {q q₀ : Knot Z} {r hint : ℝ}
    (hq : dist q q₀ ≤ r) (hv : dist hint (missing L q₀) ≤ r) :
    dist (patch L q hint) q₀ ≤ r := by
  have ht : dist q.1 q₀.1 ≤ r := (le_max_left ..).trans hq
  have hz : dist q.2 q₀.2 ≤ r := (le_max_right ..).trans hq
  cases L
  · exact max_le hv hz
  · exact max_le ht (max_le ((le_max_left ..).trans hz) hv)

lemma edge_lip [PseudoMetricSpace Z] (L : Bool) {x x' y y' : Knot Z} {r : ℝ}
    (hx : dist x x' ≤ r) (hy : dist y y' ≤ r) :
    dist (edge L x y) (edge L x' y') ≤ r := by
  have hz : dist (if L then x.2.1 else y.2.1) (if L then x'.2.1 else y'.2.1) ≤ r := by
    split
    · exact (le_max_left ..).trans ((le_max_right ..).trans hx)
    · exact (le_max_left ..).trans ((le_max_right ..).trans hy)
  exact max_le ((le_max_left ..).trans hx)
    (max_le hz ((le_max_right ..).trans ((le_max_right ..).trans hy)))

lemma delta_patch [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : Bool} {n : ℕ} {x y : ℕ → Knot Z} {hint : ℝ}
    (h : edge L (y 0) (y n) = patch L (edge L (x 0) (x n)) hint) :
    edge L (delta L n x y 0) (delta L n x y n) =
      edge L (x 0) (x n) - edge L (y 0) (y n) := by
  cases L <;>
    simp only [delta, edge, patch, weight, Bool.false_eq_true, ↓reduceIte,
      wt_zero, we_self, inv_one, one_smul] at h ⊢ <;>
    vector [h]

namespace Setup

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

/-- Data to which we will apply one-sided preconditioning. -/
structure Side (d : Setup P Z) (b : Bool) (J n : ℕ) (t : ℝ) (L : Bool)
    (p : P) (x : ℕ → Knot Z) : Prop extends d.Track b J n p x where
  mem : t ∈ Icc (1 / 8) 1
  close : dist (p, edge L (x 0) (x n)) (d.p₀, d.anchor t) ≤ d.r / 32

variable {d : Setup P Z} {b : Bool} {J n : ℕ} {p : P} {x : ℕ → Knot Z} {L : Bool} {t : ℝ}

/-- Mixed-path inputs used in evaluating the shifted forcing are safe. -/
lemma Target.shift_safe (h : d.Target J t) (b : Bool) (L : Bool) {q : P × Knot Z}
    (hq : dist q (d.p₀, d.anchor t) ≤ d.r)
    {i} (hi : i < n) {v : Knot Z} (hv : ‖v‖ < d.r) :
    d.Safe (q.1, d.mix b J n L q i) ∧
    d.Safe (q.1, d.mix b J n L q i + weight L n i • v) := by
  have hq' : q ∈ ball (d.p₀, d.anchor t) (2 * d.r) := hq.trans_lt (by est [d.rpos])
  refine ⟨(h.mix_track b n L hq').safe i hi, _, d.lane_mem h.mem hi, ?_⟩
  have hd := h.mix_close b n L hq' hq i
  have he : dist (q.1, d.mix b J n L q i + weight L n i • v) (q.1, d.mix b J n L q i) ≤ d.r := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (weight_pos ..).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le ..)).trans hv.le
  exact (dist_triangle ..).trans ((add_le_add he hd).trans (by est [d.ρ_lt, d.rpos]))

namespace Side

variable (h : d.Side b J n t L p x)
include h

lemma target : d.Target J t := ⟨h.high, h.mem⟩

variable {v : ℝ} (hv : dist v (missing L (d.anchor t)) ≤ d.r / 32)
include hv

lemma hint_close :
    dist (p, patch L (x (focus L n)) v) (d.p₀, d.anchor t) ≤ d.r / 32 := by
  rw [patch_edge]
  exact max_le ((le_max_left ..).trans h.close)
    (patch_close L ((le_max_right ..).trans h.close) hv)

lemma input_close :
    dist (p, patch L (x (focus L n)) v) (d.p₀, d.anchor t) ≤ d.r :=
  (h.hint_close hv).trans (by est [d.rpos])

lemma delta_small :
    let q := (p, patch L (x (focus L n)) v)
    let y := d.mix b J n L q
    (shifted Z L true).Small d.r n (delta L n x y (focus L n))
      (d.shiftedForce b J n p L y) (delta L n x y) := by
  intro q y
  have hq : q ∈ ball (d.p₀, d.anchor t) (2 * d.r) :=
    (h.input_close hv).trans_lt (by est [d.rpos])
  have hy : d.Track b J n p y := h.target.mix_track b n L hq
  have he : edge L (y 0) (y n) = q.2 := h.target.mix_edge b n L hq
  apply h.toTrack.delta_small hy
  rw [delta_patch (he.trans (patch_edge ..)), he, ← dist_eq_norm]
  refine (dist_triangle_right _ _ (d.anchor t)).trans ?_
  exact (add_le_add ((le_max_right ..).trans h.close)
    ((le_max_right ..).trans (h.hint_close hv))).trans (by est)

end Side

/-- Either direction in either leg of the matched path. -/
lemma OK.side {l : Layout} {s₀ : Ports Z} {a : Inputs P Z}
    (h : d.OK l s₀ a) (b L : Bool) :
    d.Side b (l.J b) (l.len b) (s₀.t b) L a.1 (d.path l b a) := by
  refine ⟨h.track b, h.clocks b, ?_⟩
  rw [← lane_edge L (l.len b) (d.anchor (s₀.t b))]
  exact max_le ((h.node_tube b 0).fst.bound h.mem)
    (edge_lip L ((h.node_tube b 0).snd.bound h.mem)
      ((h.node_tube b (l.len b)).snd.bound h.mem))

end Setup
end Legs
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

/-! ## Part 2: Parallel solutions -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs

open OAI.MathematicalPhysics.NewtonianGravity.NC Filter Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {α : Type} {C : Ctx α}

@[local nc] lemma poly_sub {i j : α → ℕ} (hi : C.Poly i) :
    C.Poly (fun a => i a - j a) :=
  hi.mono (.of_forall fun _ => Nat.sub_le ..)

/-! ### Parallel Green solver -/

namespace Green

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

/-- Linear response computable at polynomial indices. -/
def Fast (g : Green E) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃i j : α → ℕ⦄ ⦃v : α → E⦄,
  Runs .nc C i → C.Poly i →
  Runs .nc C j → C.Poly j →
  RunsR .nc C v →
  RunsR .nc C (fun a => g.base (i a) (j a) (v a)) ∧
  RunsR .nc C (fun a => g.pulse (i a) (j a) (v a))

lemma Fast.prod {g : Green E} {h : Green F} (hg : g.Fast) (hh : h.Fast) :
    (g.prod h).Fast := by
  intro _ _ _ _ _ hi si hj sj hv
  obtain ⟨hb, hp⟩ := hg hi si hj sj hv.fst
  obtain ⟨hb', hp'⟩ := hh hi si hj sj hv.snd
  exact ⟨hb.pair hb', hp.pair hp'⟩

lemma fast_scalar {l : Bool} {r : ℝ} {hr : stableDir l r}
    (h : NCConst r) :
    (scalar E l r hr).Fast := by
  intro α C i j v hi si hj sj hv
  have hb : RunsR .nc C (fun a => Scalar.b l r (i a) (j a)) := by
    unfold Scalar.b
    nc
  have hp : RunsR .nc C (fun a => Scalar.p l r (i a) (j a)) := by
    unfold Scalar.p
    nc
  exact ⟨hb.smul hv, hp.smul hv⟩

variable {g : Green E} {n i : α → ℕ}

lemma runs_read (hn : Runs .nc C n) (sn : C.Poly n) {u : ∀ a, Segment E (n a)}
    (hu : RunsV .nc C u) (hi : Runs .nc C i) :
    RunsR .nc C (fun a => read (u a) (i a)) :=
  hu.applyFin hn.succ sn.succ (fun a => ⟨min (i a) (n a), Nat.lt_succ_of_le (min_le_right ..)⟩)
    (hi.minNat hn) (.const E)

lemma Fast.response (hg : g.Fast) (hn : Runs .nc C n) (sn : C.Poly n)
    {c : α → E} {f : α → ℕ → E} (hc : RunsR .nc C c) (hf : EachR .nc C n f) :
    RunsV .nc C (fun a => segment (n a) (g.response (n a) (c a) (f a))) := by
  refine RunsV.piFin hn.succ sn.succ ?_ (.const E)
  intro β D p e j hj
  have sj := (e.poly sn).mono (.of_forall fun b => Nat.le_of_lt_succ (j b).isLt)
  refine (hg (hn.lift e) (e.poly sn) hj sj (hc.lift e)).1.add
    (RunsR.sum_range (hn.lift e) (e.poly sn) ?_)
  intro _ _ _ d i hi hin
  have si := ((e.trans d).poly sn).mono (hin.mono fun _ => Nat.le_of_lt)
  exact (hg (hj.lift d) (d.poly sj) hi si (hf (e.trans d) hi hin)).2

/-- Solve with polynomially many indices and an NC nonlinear forcing term. -/
lemma Fast.solve (hg : g.Fast) {r : ℝ} (hr : 0 < r)
    (hn : Runs .nc C n) (sn : C.Poly n) {c : α → E} {f : α → ℕ → E → E} {x : α → ℕ → E}
    (hx : ∀ᶠ a in C.l, g.Small r (n a) (c a) (f a) (x a))
    (hc : RunsR .nc C c)
    (hf : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {j : β → ℕ} {u : β → E},
      Runs .nc D j → (∀ᶠ b in D.l, j b < n (p b)) →
      RunsR .nc D u → (∀ᶠ b in D.l, ‖u b‖ < r) →
        RunsR .nc D (fun b => f (p b) (j b) (u b)))
    (hi : Runs .nc C i) (hin : ∀ᶠ a in C.l, i a ≤ n a) :
    RunsR .nc C (fun a => x a (i a)) := by
  suffices h : RunsV .nc C (fun a => segment (n a) (x a)) from
    (runs_read hn sn h hi).congr (hin.mono fun _ => read_segment _)
  refine RunsV.fixed_analytic_zero ((GoodDim.const E).piFin hn.succ sn.succ) (.const hr)
    (.const r) ?_ (hx.mono fun _ h => h.fixed hr)
  intro _ _ _ e u hu hur
  unfold update
  refine hg.response (hn.lift e) (e.poly sn) (hc.lift e) ?_
  intro _ _ _ d j hj hjn
  exact hf (e.trans d) hj hjn
    (runs_read (hn.lift (e.trans d)) ((e.trans d).poly sn) (hu.lift d) hj)
    ((d.tendsto.eventually hur).mono fun _ h =>
      (norm_read_le ..).trans_lt (mem_ball_zero_iff.mp h))

end Green

namespace Setup

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {d : Setup P Z}

/-! ### Single block -/

/-- Within a block, the repeated displacement is analytically small
(in local units), permitting extrapolation through exponential counts. -/
lemma run_runs (b : Bool) {k m : α → ℕ} {x : α → P × Knot Z}
    (hk : Runs .nc C k) (sk : C.Poly k) (hm : Runs .nc C m) (hx : RunsR .nc C x)
    (h : ∀ᶠ a in C.l, d.High (k a) ∧ d.Safe (x a) ∧ m a ≤ steps (k a)) :
    RunsR .nc C (fun a => d.run b (k a) (m a) (x a)) := by
  refine RunsR.iterate_analytic_path (f := fun a => d.tick b (k a) (x a).1) d.rpos hm
    (hx.snd.pair .zero) ?_ (fun a => 2 * dy (k a) ^ 3) (2 * 7) ?_
  · intro β D p e y hy hyr
    have hd := (runsR_dy hk sk).lift e
    have hv := (d.report_nc b).runsR ((hx.fst.lift e).pair (hd.pair hy.fst)) (by
      filter_upwards [e.tendsto.eventually h, hyr] with a ha hya
      obtain ⟨i, hi, hi'⟩ := hya
      exact d.tick_base b ha.1 ha.2.1 (hi.le.trans ha.2.2) hi')
    exact hv.fst.pair (hy.snd.add (hv.snd.fst.pair ((hd.pow _).mul hv.snd.snd)))
  · filter_upwards [h] with a ha
    refine ⟨fun i hi => d.tick_ab b ha.1 ha.2.1 (hi.le.trans ha.2.2), ?_⟩
    rw [mul_left_comm, ← steps_dy_cube (k a)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ha.2.2) (pow_nonneg (dy_pos _).le _)) zero_le_two

lemma slope_runs {y : α → Knot Z} (hy : RunsR .nc C y) :
    RunsR .nc C (fun a => slope Z (y a)) := by
  simp only [slope, diagonal_apply]
  nc

lemma residual_runs (b : Bool) {k : α → ℕ} {x : α → P × Knot Z}
    (hk : Runs .nc C k) (sk : C.Poly k) (hx : RunsR .nc C x)
    (h : ∀ᶠ a in C.l, d.High (k a) ∧ d.Safe (x a)) :
    RunsR .nc C (fun a => d.residual b (k a) (x a)) := by
  simp only [residual, error, shift_steps, Prod.fst_sub]
  have hr := run_runs b hk sk (runs_steps hk sk) hx (d := d)
    (h.mono fun _ ha => ⟨ha.1, ha.2, le_rfl⟩)
  exact slope_runs (hr.fst.sub (hx.snd.add (by nc)))

/-! ### Through a leg -/

section

variable {n j : α → ℕ}

lemma lane_runs (hn : Runs .nc C n) (sn : C.Poly n)
    (hj : Runs .nc C j) (sj : C.Poly j)
    {y : α → Knot Z} (hy : RunsR .nc C y) :
    RunsR .nc C (fun a => lane (n a) (j a) (y a)) := by
  unfold lane wt we
  nc

lemma mixed_fast (L : Bool) : (mixed Z L).Fast := by
  unfold mixed Green.left Green.right
  refine Green.Fast.prod (Green.fast_scalar ?_)
    (Green.Fast.prod (Green.fast_scalar ?_) (Green.fast_scalar ?_))
  all_goals nc

/-- Allowed inputs to the well-conditioned mixed solve. -/
def Allowed (d : Setup P Z) (J : ℕ) (q : P × Knot Z) :=
  ∃ t, d.Target J t ∧ dist q (d.p₀, d.anchor t) ≤ d.r

lemma mix_runs {J : ℕ} (b L : Bool)
    (hn : Runs .nc C n) (sn : C.Poly n)
    {q : α → P × Knot Z} (hq : RunsR .nc C q)
    (ha : ∀ᶠ a in C.l, d.Allowed J (q a))
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a ≤ n a) :
    RunsR .nc C (fun a => d.mix b J (n a) L (q a) (j a)) := by
  refine (lane_runs hn sn hj (sn.mono hjn) hq.snd).add
    ((mixed_fast L).solve d.rpos hn sn
      (x := fun a => d.dev b J (n a) L (q a))
      (ha.mono (by rintro a ⟨t, ht, he⟩; exact ht.dev_small b _ L he)) .zero ?_ hj hjn)
  intro _ _ _ e i u hi hin hu hur
  have si := (e.poly sn).mono (hin.mono fun _ => Nat.le_of_lt)
  refine residual_runs b ((Runs.const J).add hi) (by nc)
    ((hq.fst.lift e).pair ((lane_runs (hn.lift e) (e.poly sn) hi si (hq.snd.lift e)).add hu))
    ?_
  filter_upwards [e.tendsto.eventually ha, hin, hur] with a ha hi hu
  obtain ⟨t, ht, he⟩ := ha
  exact ⟨ht.high.add _, ht.forcing_safe he hi hu⟩

/-! #### One-sided propagation -/

lemma weight_runs (L : Bool) (hn : Runs .nc C n) (sn : C.Poly n)
    (hj : Runs .nc C j) (sj : C.Poly j) :
    RunsR .nc C (fun a => weight L (n a) (j a)) ∧
    RunsR .nc C (fun a => (weight L (n a) (j a))⁻¹) := by
  simp only [weight, we, wt, apply_ite Inv.inv, ← inv_pow]
  constructor <;> nc

lemma shifted_fast (L : Bool) : (shifted Z L true).Fast := by
  have hr : NCConst (ratio L) := by cases L <;> simp [ratio] <;> nc
  unfold shifted
  refine Green.Fast.prod (Green.fast_scalar ?_)
    (Green.Fast.prod (Green.fast_scalar hr) (Green.fast_scalar ?_))
  all_goals nc

lemma shiftedForce_runs {J : ℕ} (b L : Bool)
    (hn : Runs .nc C n) (sn : C.Poly n)
    {q : α → P × Knot Z} (hq : RunsR .nc C q)
    (ha : ∀ᶠ a in C.l, d.Allowed J (q a))
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a < n a)
    {v : α → Knot Z} (hv : RunsR .nc C v) (hvr : ∀ᶠ a in C.l, ‖v a‖ < d.r) :
    RunsR .nc C (fun a => d.shiftedForce b J (n a) (q a).1 L
      (d.mix b J (n a) L (q a)) (j a) (v a)) := by
  have hle := hjn.mono fun _ => Nat.le_of_lt
  have sj := sn.mono hle
  have hy := mix_runs b L hn sn hq ha hj hle
  have hz := hy.add ((weight_runs L hn sn hj sj).1.smul hv)
  have hk := (Runs.const J).add hj
  have sk : C.Poly (fun a => J + j a) := by nc
  have ok := ha.and (hjn.and hvr) |>.mono (by
    rintro a ⟨⟨t, ht, he⟩, hi, hu⟩
    exact And.intro (ht.high.add (j a)) (ht.shift_safe b L he hi hu))
  exact (weight_runs L hn sn hj.succ sj.succ).2.smul
    ((residual_runs b hk sk (hq.fst.pair hz) (ok.mono fun _ h => ⟨h.1, h.2.2⟩)).sub
      (residual_runs b hk sk (hq.fst.pair hy) (ok.mono fun _ h => ⟨h.1, h.2.1⟩)))

/-- Given one end, compute the path in either direction by first using
a dummy mixed solution, then predicting the preconditioned difference. -/
lemma propagate {J : ℕ} {b L : Bool} {t : ℝ} {p : α → P} {x : α → ℕ → Knot Z}
    (hn : Runs .nc C n) (sn : C.Poly n)
    (hs : ∀ᶠ a in C.l, d.Side b J (n a) t L (p a) (x a))
    (hp : RunsR .nc C p)
    (hx : RunsR .nc C (fun a => x a (focus L (n a))))
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a ≤ n a) :
    RunsR .nc C (fun a => x a (j a)) := by
  -- Dummy mixed inputs, using a fixed NC hint for the missing coordinate.
  obtain ⟨v, (hv : NCConst _), hv'⟩ := (dense_ncConst ℝ).exists_dist_lt
    (missing L (d.anchor t)) (div_pos d.rpos (by norm_num : (0 : ℝ) < 32))
  rw [dist_comm] at hv'
  let q a := (p a, patch L (x a (focus L (n a))) v)
  have hq : RunsR .nc C q := by unfold q patch; nc
  have ha : ∀ᶠ a in C.l, d.Allowed J (q a) :=
    hs.mono fun _ h => ⟨t, h.target, h.input_close hv'.le⟩
  let y a := d.mix b J (n a) L (q a)
  let u a := delta L (n a) (x a) (y a)
  -- The preconditioned difference at the given end is computable.
  have hc : RunsR .nc C (fun a => u a (focus L (n a))) := by
    have hf : Runs .nc C (fun a => focus L (n a)) := by unfold focus; nc
    have hle : ∀ᶠ a in C.l, focus L (n a) ≤ n a := .of_forall fun _ => focus_le ..
    exact (weight_runs L hn sn hf (sn.mono hle)).2.smul
      (hx.sub (mix_runs b L hn sn hq ha hf hle))
  have hu : RunsR .nc C (fun a => u a (j a)) := by
    refine (shifted_fast L).solve d.rpos hn sn (hs.mono fun _ h => h.delta_small hv'.le)
      hc ?_ hj hjn
    intro _ _ _ e _ _ hi hin hv hvr
    exact shiftedForce_runs b L (hn.lift e) (e.poly sn) (hq.lift e)
      (e.tendsto.eventually ha) hi hin hv hvr
  have hy := mix_runs b L hn sn hq ha hj hjn
  exact (hy.add ((weight_runs L hn sn hj (sn.mono hjn)).1.smul hu)).congr
    (.of_forall fun _ => (via_delta ..).symm)

end

/-! ### Matched solution -/

structure Job (d : Setup P Z) (C : Ctx α) (J : Bool → ℕ) (K : α → ℕ)
    (s₀ : Ports Z) (x : α → Inputs P Z) : Prop where
  runs : Runs .nc C K
  poly : C.Poly K
  ok : ∀ᶠ a in C.l, d.OK ⟨J, K a⟩ s₀ (x a)

namespace Job

open Layout

variable {J : Bool → ℕ} {K : α → ℕ} {s₀ : Ports Z} {x : α → Inputs P Z}
variable (h : d.Job C J K s₀ x)
include h

lemma lift {β : Type} {D : Ctx β} {p} (e : Ext C D p) :
    d.Job D J (fun b => K (p b)) s₀ (fun b => x (p b)) :=
  ⟨h.runs.lift e, e.poly h.poly, e.tendsto.eventually h.ok⟩

lemma len_runs (b : Bool) : Runs .nc C (fun a => len ⟨J, K a⟩ b) :=
  h.runs.sub (Runs.const _)

lemma len_poly (b : Bool) : C.Poly (fun a => len ⟨J, K a⟩ b) :=
  poly_sub h.poly

section Trial

variable (hx : RunsR .nc C x)
include hx

lemma trial_mix (b : Bool) {u : α → ℝ}
    (hu : RunsR .nc C u) (hur : ∀ᶠ a in C.l, ‖u a‖ < d.ρ)
    {j : α → ℕ} (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a ≤ len ⟨J, K a⟩ b) :
    RunsR .nc C (fun a => d.mix b (J b) (len ⟨J, K a⟩ b) false
      (d.trial b (x a, u a)) (j a)) := by
  refine mix_runs b false (h.len_runs b) (h.len_poly b) ?_ ?_ hj hjn
  · have he := d.energy_nc.runsR (hx.fst.pair hu)
      ((h.ok.and hur).mono fun _ ha => ha.1.energy_mem ha.2)
    unfold trial Ports.t
    nc
  · filter_upwards [h.ok, hur] with a ha hu
    exact ⟨_, ha.target b, ha.trial_close b hu⟩

lemma mean_runs {u : α → ℝ} (hu : RunsR .nc C u)
    (hur : ∀ᶠ a in C.l, ‖u a‖ < d.ρ) :
    RunsR .nc C (fun a => d.mean ⟨J, K a⟩ (x a, u a)) := by
  have hot (b) : RunsR .nc C (fun a => d.offsetTrial ⟨J, K a⟩ b (x a, u a)) :=
    (h.trial_mix hx b hu hur (h.len_runs b) (.of_forall fun _ => le_rfl)).fst.sub (by nc)
  exact RunsR.mul (by nc) ((hot true).add (hot false))

lemma offset_runs : RunsR .nc C (fun a => d.offset ⟨J, K a⟩ (x a)) := by
  refine RunsV.fixed_analytic_zero (.const ℝ) (.const d.ρpos) (.const d.ρ) ?_
    (h.ok.mono fun _ ha => ha.offset_small)
  intro _ _ _ e _ hu hur
  exact (h.lift e).mean_runs (hx.lift e) hu (hur.mono fun _ => mem_ball_zero_iff.mp)

lemma node_runs (b : Bool) {j : α → ℕ}
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a ≤ len ⟨J, K a⟩ b) :
    RunsR .nc C (fun a => d.node ⟨J, K a⟩ b (x a) (j a)) :=
  hx.fst.pair (h.trial_mix hx b (h.offset_runs hx)
    (h.ok.mono fun _ ha => ha.offset_small.2.1) hj hjn)

end Trial

/-- Recover both clocks and the angular record from one endpoint. -/
lemma first_iff (b : Bool) :
    RunsR .nc C x ↔ RunsR .nc C (fun a => ((x a).1, d.first ⟨J, K a⟩ b (x a))) := by
  refine ⟨fun hx => h.node_runs hx b (Runs.const 0) (.of_forall fun _ => Nat.zero_le _), ?_⟩
  intro hy
  have hz : RunsR .nc C (fun a => d.last ⟨J, K a⟩ b (x a)) :=
    propagate (h.len_runs b) (h.len_poly b) (h.ok.mono fun _ ha => ha.side b true)
      hy.fst hy.snd (h.len_runs b) (.of_forall fun _ => le_rfl)
  have hz' : RunsR .nc C (fun a => d.last ⟨J, K a⟩ (!b) (x a)) :=
    (d.mirror_nc.runsR (hy.fst.pair hz) (h.ok.mono fun _ ha => ha.tip_mem b)).congr
      (h.ok.mono fun _ ha => (ha.reflected b).symm)
  have hy' : RunsR .nc C (fun a => d.first ⟨J, K a⟩ (!b) (x a)) :=
    propagate (h.len_runs (!b)) (h.len_poly (!b)) (h.ok.mono fun _ ha => ha.side (!b) false)
      hy.fst hz' (Runs.const 0) (.of_forall fun _ => Nat.zero_le _)
  have ht := hy.snd.fst.congr (h.ok.mono fun _ ha => ha.first_clock b)
  have ht' := hy'.fst.congr (h.ok.mono fun _ ha => ha.first_clock (!b))
  have hr := hz.snd.fst.congr (h.ok.mono fun _ ha => ha.last_z b)
  cases b
  · exact hy.fst.pair ((ht'.pair ht).pair hr)
  · exact hy.fst.pair ((ht.pair ht').pair hr)

/-! ### Readout -/

omit h in
lemma read_runs (b : Bool) {k : α → ℕ}
    (hk : Runs .nc C k) (sk : C.Poly k) {y : α → P × Knot Z}
    (hy : RunsR .nc C y)
    (hym : ∀ᶠ a in C.l, y a ∈ thickening (64 * d.r) d.centers) :
    RunsR .nc C (fun a => d.read b (k a) (y a)) := by
  have chart := d.chart_nc.runsR hy hym
  simp only [read_eq, dy_inv, orient]
  nc [runsR_dy hk sk]

lemma retax_runs {k : α → ℕ} {y : α → Account}
    (hk : Runs .nc C k) (sk : C.Poly k) (hy : RunsR .nc C y) :
    RunsR .nc C (fun a => retax (K a) (k a) (y a)) := by
  simp only [retax, div_eq_mul_inv, tax_inv]
  unfold tax
  nc [runsR_dy h.runs h.poly]

lemma untax_runs {y : α → Account} (hy : RunsR .nc C y) :
    RunsR .nc C (fun a => untax (K a) (y a)) := by
  simp only [untax, tax_inv]
  nc [h.runs, h.poly]

lemma level_poly (b : Bool) {j : α → ℕ} (hjn : ∀ᶠ a in C.l, j a < len ⟨J, K a⟩ b) :
    C.Poly (fun a => J b + j a) :=
  h.poly.mono ((h.ok.and hjn).mono fun _ ha => ha.1.level_le b ha.2)

variable (hx : RunsR .nc C x)
include hx

lemma visit_runs (b : Bool) {j m : α → ℕ}
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a < len ⟨J, K a⟩ b)
    (hm : Runs .nc C m) (hms : ∀ᶠ a in C.l, m a ≤ steps (J b + j a)) :
    RunsR .nc C (fun a => d.visit ⟨J, K a⟩ b (x a) (j a) (m a)) ∧
    RunsR .nc C (fun a => d.cost ⟨J, K a⟩ b (x a) (j a) (m a)) ∧
    RunsR .nc C (fun a => (d.label ⟨J, K a⟩ b (x a) (j a) (m a)).1) := by
  have hk := (Runs.const (J b)).add hj
  have sk := h.level_poly b hjn
  have hv := run_runs (d := d) b hk sk hm (h.node_runs hx b hj (hjn.mono fun _ => Nat.le_of_lt))
    (by
      filter_upwards [h.ok, hjn, hms] with a ha hj hm
      exact ⟨(ha.high b).add _, (ha.track b).safe _ hj, hm⟩)
  refine ⟨hv, h.retax_runs hk sk hv.snd, read_runs b hk sk (hx.fst.pair hv.fst) ?_⟩
  filter_upwards [h.ok, hjn, hms] with a ha hj hm
  obtain ⟨_, hy, ht⟩ := ha.visit_tube b hj hm
  exact ball_subset_thickening (d.band_center hy) _
    ((ht.bound ha.mem).trans_lt (mul_lt_mul_of_pos_right (by norm_num) d.rpos))

lemma spent_runs (b : Bool) {j : α → ℕ}
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a ≤ len ⟨J, K a⟩ b) :
    RunsR .nc C (fun a => d.spent ⟨J, K a⟩ b (x a) (j a)) := by
  refine RunsR.sum_range hj ((h.len_poly b).mono hjn) ?_
  intro _ _ _ e i hi hij
  have hin := (hij.and (e.tendsto.eventually hjn)).mono fun _ ha => ha.1.trans_le ha.2
  exact ((h.lift e).visit_runs (hx.lift e) b hi hin
    (runs_steps ((Runs.const (J b)).add hi) ((h.lift e).level_poly b hin))
    (.of_forall fun _ => le_rfl)).2.1

lemma label_runs (b : Bool) {j m : α → ℕ}
    (hj : Runs .nc C j) (hjn : ∀ᶠ a in C.l, j a < len ⟨J, K a⟩ b)
    (hm : Runs .nc C m) (hms : ∀ᶠ a in C.l, m a ≤ steps (J b + j a)) :
    RunsR .nc C (fun a => d.label ⟨J, K a⟩ b (x a) (j a) (m a)) := by
  obtain ⟨_, hc, hr⟩ := h.visit_runs hx b hj hjn hm hms
  have ht (b) := h.spent_runs hx b (h.len_runs b) (.of_forall fun _ => le_rfl)
  have hs := h.spent_runs hx b hj (hjn.mono fun _ => Nat.le_of_lt)
  exact hr.pair (h.untax_runs ((((ht true).sub (ht b)).add hs).add hc))

variable {i : α → ℕ}

lemma series_runs (b : Bool) (hi : Runs .nc C i)
    (his : ∀ᶠ a in C.l, i a ≤ span ⟨J, K a⟩ b) :
    RunsR .nc C (fun a => d.series ⟨J, K a⟩ (x a) b (i a)) := by
  have hp := hi.sub (Runs.const 1)
  exact (h.label_runs hx b (runs_index (J b) hp)
    ((h.ok.and his).mono fun _ ha => ha.1.slot_lt b ha.2)
    ((runs_gap (J b) hp).add (hi.sub hp)) (.of_forall fun _ => position_le ..)).congr
      ((h.ok.and his).mono fun _ ha => (ha.1.series_eq b ha.2).symm)

omit h hx in
lemma dispatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (f : Bool → α → E) {b : α → Bool} (hb : Runs .nc C b)
    (hf : ∀ {D}, Ext C D (fun a => a) → ∀ s, (∀ᶠ a in D.l, b a = s) → RunsR .nc D (f s)) :
    RunsR .nc C (fun a => f (b a) a) :=
  RunsR.finite_cases hb fun s => (hf (.on C _) s C.mem_on).congr
    (C.mem_on.mono fun a (ha : b a = s) => congrArg (f · a) ha.symm)

lemma mark_runs (hi : Runs .nc C i) :
    RunsR .nc C (fun a => d.mark ⟨J, K a⟩ (i a) (x a)) := by
  refine dispatch (fun b a => d.series ⟨J, K a⟩ (x a) b (frame ⟨J, K a⟩ (i a)))
    (runs_side J h.runs h.poly hi) ?_
  intro _ e b hb
  exact (h.lift e).series_runs (hx.lift e) b ((runs_frame J h.runs h.poly hi).lift e)
    (hb.mono fun _ he => he ▸ frame_le _ _)

lemma flat_runs (b : Bool) (hi : Runs .nc C i)
    (his : ∀ᶠ a in C.l, i a < span ⟨J, K a⟩ b) :
    RunsR .nc C (fun a => flat (J b) (d.visit ⟨J, K a⟩ b (x a)) (i a)) :=
  (h.visit_runs hx b (runs_index (J b) hi) (his.mono fun _ => index_of_lt)
    (runs_gap _ hi) (.of_forall fun _ => (gap_lt ..).le)).1

lemma knot_runs (hi : Runs .nc C i)
    (hit : ∀ᶠ a in C.l, i a < total ⟨J, K a⟩) :
    RunsR .nc C (fun a => d.knot ⟨J, K a⟩ (i a) (x a)) := by
  refine dispatch (fun b a =>
      (flat (J b) (d.visit ⟨J, K a⟩ b (x a)) (Layout.offset ⟨J, K a⟩ (i a))).1)
    (runs_side J h.runs h.poly hi) ?_
  intro _ e b hb
  have ho := (runs_offset J h.runs h.poly hi).lift e
  refine ((h.lift e).flat_runs (hx.lift e) b ho ?_).fst
  filter_upwards [hb, e.tendsto.eventually hit] with a he ht
  exact he ▸ offset_lt ht

end Job

/-- Parallel evaluation and inversion on a valid family of jobs. -/
public theorem Base.runs {J : Bool → ℕ} {s₀ : Ports Z} (h : d.Base J s₀)
    (C : Ctx α) (K : α → ℕ) (x : α → Inputs P Z)
    (hK : Runs .nc C K) (sK : C.Poly K) (tK : Tendsto K C.l atTop)
    (hx : ∀ᶠ a in C.l, x a ∈ d.domain s₀) :
    Tour.RunsAt C (fun a => ⟨J, K a⟩) (fun a => d.tour ⟨J, K a⟩ s₀) x :=
  have job : d.Job C J K s₀ x :=
    ⟨hK, sK, ((tK.eventually h.eventually_fits).and hx).mono fun _ ha => ha.1.ok ha.2⟩
  ⟨job.first_iff, fun hx _ hi _ => job.mark_runs hx hi, fun hx _ => job.knot_runs hx⟩

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs
