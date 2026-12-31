module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Graded estimates (size and freezing gain)

* On replacing spatial derivatives by their fast parts, the full
  equations reduce to the simpler "frozen" polynomial expressions
  used in the iteration.
* In the full equations, graded estimates (`LayerSplice.Est.Bill`) for
  the pull and push series. Summability in an ordinary nonarchimedean
  norm comes from a *flat* grade system built out of a base gauge
  equivalent to this norm (`Cell.HasEstimates`).
* Keeping track of freezing gain (`R` below), also in graded
  gauges, we get bounds for the actual (`result`) and frozen
  equations and for their difference.
-/

open OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis.AsymptoticField

noncomputable section

@[expose] public section

namespace GaugeSpace

/-! ## The frozen equations -/

open Matrix

namespace DifferentialLayer.Cell

variable {A : Type} [CommRing A] [Algebra ℚ A] {c : Cell A}

theorem slow.rat_smul {f} (hf : c.slow f) (q : ℚ) : c.slow (q • f) :=
  (map_rat_smul ..).trans (congrArg _ hf)

theorem Laws.slow_pc (l : c.Laws) (h n f) : c.slow (c.pc h n f) := by
  induction n generalizing f with
  | zero => rw [pc]; exact l.slow_avg _
  | succ n ih =>
    rw [pc]
    exact ((slow_sum fun _ _ => l.slow_d _ (ih _)).rat_smul _).neg

namespace Laws

variable (l : c.Laws)
include l

theorem frozen_pc (h f n) (hn : n ≠ 0) : c.frozen.pc h n f = 0 := by
  have e (n i y) : c.frozen.d i (c.frozen.pc h n y) = 0 :=
    l.b_zero _ (l.frozen.slow_pc ..)
  obtain _ | n := n
  · exact (hn rfl).elim
  simp only [pc, e, Finset.sum_const_zero, smul_zero, neg_zero]

theorem frozen_tc (h) {f} (hs : c.slow f) (n) (hn : n ≠ 0) :
    c.frozen.tc h n f = 0 := by
  obtain _ | n := n
  · exact (hn rfl).elim
  exact tc_constant _ (fun i => l.b_zero i hs) h n

variable [TopologicalSpace A]

theorem frozen_push (h) : c.frozen.push h = c.avg := by
  funext f
  rw [push, tsum_eq_single 0 (l.frozen_pc h f), pc]
  rfl

theorem frozen_converges (h) : c.frozen.Converges h where
  tc _ hs := (hasSum_single 0 (l.frozen_tc _ hs)).summable
  bridge _ hs := (hasSum_single 0 (fun n hn => by rw [l.frozen_tc h hs n hn, smul_zero])).summable
  pc f := (hasSum_single 0 (l.frozen_pc h f)).summable

theorem frozen_pull_avg (M : Mat3 A) (h) :
    (M.map c.avg).map (c.frozen.pull h) = M.map c.avg :=
  Matrix.ext fun i j => c.frozen.pull_constant (fun _ => l.b_avg _ (M i j)) h

theorem frozen_bridge_avg (M : Mat3 A) (h) :
    (M.map c.avg).map (c.frozen.bridge h) = M.map c.avg := by
  ext i j
  rw [map_apply, map_apply, bridge, tsum_eq_single 0]
  · simp [tc]
  · intro n hn; rw [l.frozen_tc h (l.slow_avg _) n hn, smul_zero]

theorem frozen_atQ (F v) : c.frozen.atQ F v = (c.parent F).1 :=
  l.frozen_pull_avg F.1 _

theorem frozen_rateQ (F v) : c.frozen.rateQ F v = (c.parent F).2 := by
  have e (h k) :
      (F.1.map c.avg).map (c.frozen.pull h ∘ c.b k) = 0 := by
    ext i j
    rw [map_apply, map_apply, Function.comp_apply, l.b_avg, pull_zero]
    rfl
  change (F.2.map c.avg).map (c.frozen.pull (c.h v)) +
      ∑ k, v k • (F.1.map c.avg).map (c.frozen.pull (c.h v) ∘ c.b k) = F.2.map c.avg
  simp only [l.frozen_pull_avg, e, smul_zero, Finset.sum_const_zero, add_zero]

theorem frozen_child : c.frozen.child = c.fChild := by
  funext F v; rw [child, l.frozen_atQ, l.frozen_rateQ]; rfl

theorem frozen_slip : c.frozen.slip = c.fSlip := by
  funext F v; rw [slip, l.frozen_atQ]; rfl

theorem frozen_stress : c.frozen.stress = c.fStress := by
  funext F S v; rw [stress, l.frozen_push, l.frozen_slip]; rfl

theorem frozen_displ : c.frozen.displ = c.fDispl := by
  funext F v
  simp only [displ, l.frozen_slip]
  rw [show c.frozen.parent F = (F.1.map c.avg, F.2.map c.avg) from rfl]
  dsimp only
  rw [l.frozen_bridge_avg, l.frozen_bridge_avg]
  rfl

omit [TopologicalSpace A] [Algebra ℚ A] in
private theorem jacobian_avg_b (M : Mat3 A) (h) :
    jacobian c.b ((M.map c.avg) *ᵥ h) = M.map c.avg * jacobian c.b h :=
  jacobian_const_matrix (fun i j k => l.b_avg k (M i j)) h

omit [TopologicalSpace A] l in
private theorem half_sub_eq (x y : Vec A) :
    (1 / 2 : ℚ) • (x - y) = x - (1 / 2 : ℚ) • (x + y) := by
  rw [eq_sub_iff_add_eq, ← smul_add, sub_add_add_cancel, smul_add, ← add_smul]
  norm_num

theorem frozen_inc (F v) :
    c.frozen.inc F v = c.fc (gram (c.parent F)) (beta (c.parent F)) v := by
  simp only [inc, l.frozen_displ, l.frozen_child, fChild, km, fDispl, fSlip, fc, fcLin, fcQuad,
    gram, beta, show c.frozen.parent = c.parent from rfl,
    show c.frozen.d = c.b from rfl, show c.frozen.h = c.h from rfl]
  simp only [parent, grad_dot, l.jacobian_avg_b, transpose_mul, transpose_add, transpose_one,
    ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, sub_mulVec, mulVec_smul, mulVec_sub]
  rw [half_sub_eq]
  abel

theorem frozen_res : c.frozen.res = c.fRes := by
  funext F S m X
  rw [res, l.frozen_push, pressure, l.frozen_inc, l.frozen_child]
  rfl

end Laws

end DifferentialLayer.Cell

/-! ## Graded estimates for the Taylor series -/

section

open DifferentialLayer LayerSplice

variable {A : Type}

theorem LayerSplice.Stock.res_flat [CommRing A] {u : Gauge A} {c : Cell A} {Y k}
    (h : ((Stock.flat u).res c).B Y k) : u.state.B Y k :=
  have osc : u.state.B (Y - Stock.onState c.avg Y) k := h.2
  osc.of_sub h.1

variable [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  {s : Stock A} {c : Cell A} {base : Gauge A} {p g : ℝ}

theorem DifferentialLayer.Cell.Good.estimates (h : c.Good base p g) (wide : 100 * p < g) :
    c.HasEstimates base p g := ⟨h, wide⟩

open Est

theorem DifferentialLayer.Cell.HasEstimates.bill (h : c.HasEstimates base p g) :
    Bill (Stock.flat base) c base p g where
  toHasEstimates := h
  ok := {
    closed _ _ := h.equiv.isClosed
    one := h.toRingGauge.one
    mul _ _ _ _ := h.mul
    weaken _ _ _ _ _ _ hx _ _ := hx
  }
  base_bound _ _ hx := hx
  stable _ _ := h.toRingGauge.stable
  avg_cost _ _ := h.bound_avg
  d_cost _ _ := h.bound_d
  gap_cost _ _ := h.small
  prim_cost _ _ _ := h.bound_prim

theorem DifferentialLayer.Cell.HasEstimates.margin (h : c.HasEstimates base p g) :
    2 * p - g < 0 := by tiny_linarith only [h.wide, h.nn]

namespace LayerSplice.Est.Bill

variable (b : Bill s c base p g)
  {i j : ℤ} {x : A} {r : ℝ} {v : Vec A}
include b

theorem h_small (hv : s.v.B v p) (k) : (s.test 0 1).B (c.h v k) (p + p) :=
  b.prim_cost 0 1 (by decide)
    (b.ok.weaken (hv k) le_rfl (by have := tilt_range k; omega))

theorem slow_deriv (hx : (s.test i j).B x r) (hs : c.slow x) (k) :
    (s.test i j).B (c.d k x) (r + -g) := by
  simpa only [b.toLaws.b_zero k hs, sub_zero] using b.gap_cost i j k hx

/-! At each Taylor step we charge a slow derivative, gaining the gap;
we also charge the displacement `h`, gaining an inverse depth (grade +1). -/

theorem tc (hv : s.v.B v p) (hx : (s.test i j).B x r) (hs : c.slow x) (n : ℕ) :
    (s.test i (n + j)).B (c.tc (c.h v) n x) (r + n * (2 * p - g)) := by
  induction n generalizing x r with
  | zero => simpa [Cell.tc] using hx
  | succ n ih =>
    rw [Cell.tc, Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
    apply (b.stable ..).smul
    refine Gauge.sum_bound _ fun k _ => ?_
    have h := b.ok.mul (b.h_small hv k)
      (ih (b.slow_deriv hx hs k) (b.toLaws.slow_d k hs))
    rw [zero_add, ← add_assoc, add_comm 1] at h
    exact h.mono (by tiny_linarith only)

theorem pc (hv : s.v.B v p) (hx : (s.test i j).B x r) (n : ℕ) :
    (s.test i (n + j)).B (c.pc (c.h v) n x) (r + p + n * (2 * p - g)) := by
  induction n generalizing i j x r with
  | zero => simpa [Cell.pc] using b.avg_cost _ _ hx
  | succ n ih =>
    rw [Cell.pc, Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
    apply Gauge.neg
    apply (b.stable ..).smul
    refine Gauge.sum_bound _ fun k _ => ?_
    have h := b.slow_deriv (ih (b.ok.mul (b.h_small hv k) hx)) (b.toLaws.slow_pc ..) k
    rw [zero_add, ← add_assoc] at h
    exact h.mono (by tiny_linarith only)

end LayerSplice.Est.Bill

variable {v : Vec A} {x : A} {r : ℝ}

namespace DifferentialLayer.Cell.HasEstimates

variable (h : c.HasEstimates base p g) (hv : base.vec.B v p)
include h hv

theorem bound_tc (hs : c.slow x) (hx : base.B x r) (n : ℕ) :
    base.B (c.tc (c.h v) n x) (r + n * (2 * p - g)) :=
  h.bill.tc (i := 0) (j := 0) hv hx hs n

theorem bound_pc (hx : base.B x r) (n : ℕ) :
    base.B (c.pc (c.h v) n x) (r + p + n * (2 * p - g)) :=
  h.bill.pc (i := 0) (j := 0) hv hx n

theorem converges [CompleteSpace A] : c.Converges (c.h v) where
  tc f hf := by
    obtain ⟨s, hs⟩ := h.equiv.full f
    exact h.equiv.summable_decay_nat h.margin (h.bound_tc hv hf hs)
  bridge f hf := by
    obtain ⟨s, hs⟩ := h.equiv.full f
    exact h.equiv.summable_decay_nat h.margin
      (fun n => h.toRingGauge.stable.smul _ (h.bound_tc hv hf hs n))
  pc f := by
    obtain ⟨s, hs⟩ := h.equiv.full f
    exact h.equiv.summable_decay_nat h.margin (h.bound_pc hv hs)

end DifferentialLayer.Cell.HasEstimates

namespace LayerSplice.Est.Bill

variable (b : Bill s c base p g) {i j : ℤ}
include b

private theorem tail {f : ℕ → A} (hf : Summable f)
    (h : ∀ n : ℕ, (s.test i (n + j)).B (f n) (r + n * (2 * p - g))) :
    (s.test i (1 + j)).B ((∑' n, f n) - f 0) (r + 2 * p - g) := by
  rw [hf.tsum_eq_zero_add, add_sub_cancel_left]
  refine (b.ok.closed ..).mem_of_tendsto ((summable_nat_add_iff 1).mpr hf).hasSum
    (.of_forall fun _ => Gauge.sum_bound _ fun n _ => ?_)
  refine b.ok.weaken ((h (n + 1)).mono ?_) (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  tiny_linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
    b.toHasEstimates.margin.le]

private theorem bound {x y : A} {q}
    (hxy : (s.test i (1 + j)).B (x - y) q) (hy : (s.test i j).B y r) (le : q ≤ r) :
    (s.test i j).B x r :=
  (b.ok.weaken (hxy.mono le) (by omega) (by omega)).of_sub hy

variable [CompleteSpace A]

theorem converges (hv : s.v.B v p) : c.Converges (c.h v) :=
  b.toHasEstimates.converges (fun k => b.base_bound
    (b.ok.weaken (hv k) (by decide) (by have := tilt_range k; omega)))

theorem pull_gap (hv : s.v.B v p) (hx : (s.test i j).B x r) (hs : c.slow x) :
    (s.test i (1 + j)).B (c.pull (c.h v) x - x) (r + 2 * p - g) := by
  simpa only [Cell.pull, Cell.tc, id_eq] using b.tail ((b.converges hv).tc hs) (b.tc hv hx hs)

theorem pull (hv : s.v.B v p) (hx : (s.test i j).B x r) (hs : c.slow x) :
    (s.test i j).B (c.pull (c.h v) x) r :=
  b.bound (b.pull_gap hv hx hs) hx (by tiny_linarith only [b.toHasEstimates.margin])

theorem bridge_gap (hv : s.v.B v p) (hx : (s.test i j).B x r) (hs : c.slow x) :
    (s.test i (1 + j)).B (c.bridge (c.h v) x - x) (r + 2 * p - g) := by
  simpa [Cell.bridge, Cell.tc] using b.tail ((b.converges hv).bridge hs)
    (fun n => (b.stable ..).smul _ (b.tc hv hx hs n))

theorem push_gap (hv : s.v.B v p) (hx : (s.test i j).B x r) :
    (s.test i (1 + j)).B (c.push (c.h v) x - c.avg x) (r + 3 * p - g) := by
  have h := b.tail ((b.converges hv).pc x) (b.pc hv hx)
  rw [Cell.pc] at h
  exact h.mono (by tiny_linarith only)

theorem push (hv : s.v.B v p) (hx : (s.test i j).B x r) :
    (s.test i j).B (c.push (c.h v) x) (r + p) :=
  b.bound (b.push_gap hv hx) (b.avg_cost _ _ hx)
    (by tiny_linarith only [b.toHasEstimates.margin])

theorem push_slow (hv : s.v.B v p) : c.slow (c.push (c.h v) x) :=
  (isClosed_eq b.toGood.cont_avg continuous_id).mem_of_tendsto
    ((b.converges hv).pc x).hasSum
    (.of_forall fun _ => Cell.slow_sum (fun _ _ => b.toLaws.slow_pc ..))

end LayerSplice.Est.Bill

theorem DifferentialLayer.Cell.Good.bound_push [CompleteSpace A]
    (h : c.Good base p g) (wide : 100 * p < g) (rate : base.vec.B v p) :
    base.Cost base (c.push (c.h v)) p :=
  fun _ _ => (h.estimates wide).bill.push (i := 0) (j := 0) rate

end
end GaugeSpace

end

/-!
## Gains from freezing

`R u v n x y` associates an estimate on a pair (actual scalar quantity x)
and (frozen counterpart y), paying n price units at weight (u,v) for either
and gaining the gap on their difference. This file develops elementary
calculus transporting the weights and bounds through equations. We obtain
the grades as specified in `Stock`, including the crucial depth gain
in the change of deformation: `change₁` and `change₂` gain +1 in the
second grade over the grade for the parent. In an ordinary (flat)
gauge the same proofs work with no attention to grade — just read
the prices `n`.

`R.move` permits weakening grade and/or price. To trace the depth
costs one can follow occurrences of `move`; the inequalities there
(and in applying the primitive) are mainly automatic integer
arithmetic after invoking `tilt_range` (vertical input index is worst
for deformations).
-/

namespace GaugeSpace.LayerSplice.Est.Bill

open DifferentialLayer Matrix

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  {s : Stock A} {c : Cell A} {base : Gauge A} {p g : ℝ} (b : Bill s c base p g)

section

structure R (b : Bill s c base p g) (u v : ℤ) (n : ℕ) (x y : A) : Prop where
  actual : (s.test u v).B x (n * p)
  gap : (s.test u v).B (x - y) (n * p - g)

variable {u v w z : ℤ} {n m : ℕ} {x x' y y' : A}

theorem eqn (hx : (s.test u v).B x (n * p)) : b.R u v n x x :=
  ⟨hx, Gauge.refl _⟩

theorem start (hx : (s.test u v).B x p) : b.R u v 1 x x :=
  b.eqn (by simpa)

theorem zero : b.R u v n 0 0 := b.eqn (Gauge.zero _)

theorem one : b.R 0 0 0 1 1 :=
  b.eqn (by simpa using b.ok.one)

theorem sum {ι : Type*} {X Y : ι → A} (h : ∀ i, b.R u v n (X i) (Y i)) {s : Finset ι} :
    b.R u v n (∑ i ∈ s, X i) (∑ i ∈ s, Y i) where
  actual := Gauge.sum_bound _ fun i _ => (h i).actual
  gap := by
    rw [← Finset.sum_sub_distrib]
    exact Gauge.sum_bound _ fun i _ => (h i).gap

namespace R
variable {b} (h : b.R u v n x y)
include h

theorem prior : (s.test u v).B y (n * p) :=
  (h.gap.symm.mono (sub_le_self _ b.pos.le)).of_sub h.actual

theorem mono (he : n ≤ m := by decide) : b.R u v m x y := by
  have hn : (n : ℝ) * p ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right (by exact_mod_cast he) b.nn
  exact ⟨h.actual.mono hn, h.gap.mono (by gcongr)⟩

theorem move (hz : z ≤ v := by omega) (hw : w + z ≤ u + v := by omega)
    (he : n ≤ m := by decide) : b.R w z m x y :=
  let h' := h.mono he
  ⟨b.ok.weaken h'.actual hz hw, b.ok.weaken h'.gap hz hw⟩

theorem add (h' : b.R u v n x' y') : b.R u v n (x + x') (y + y') :=
  ⟨h.actual.add h'.actual,
    by rw [add_sub_add_comm]; exact h.gap.add h'.gap⟩

theorem sub (h' : b.R u v n x' y') : b.R u v n (x - x') (y - y') :=
  ⟨h.actual.sub h'.actual,
    by rw [sub_sub_sub_comm]; exact h.gap.sub h'.gap⟩

theorem rat (a : ℚ) : b.R u v n (a • x) (a • y) :=
  ⟨(b.stable ..).smul a h.actual,
    by rw [← smul_sub]; exact (b.stable ..).smul a h.gap⟩

theorem mul (h' : b.R w z m x' y') :
    b.R (u + w) (v + z) (n + m) (x * x') (y * y') := by
  constructor <;> rw [Nat.cast_add, add_mul]
  · exact b.ok.mul h.actual h'.actual
  · rw [← sub_add_sub_cancel _ (x * y'), ← mul_sub, ← sub_mul]
    exact ((b.ok.mul h.actual h'.gap).mono (by tiny_linarith only)).add
      ((b.ok.mul h.gap h'.prior).mono (by tiny_linarith only))

theorem op (f : A →+ A) (hf : (s.test u v).Cost (s.test u v) f p) :
    b.R u v (n + 1) (f x) (f y) := by
  constructor <;> rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · exact hf h.actual
  · rw [← map_sub]
    exact (hf h.gap).mono (by tiny_linarith only)

theorem avg : b.R u v (n + 1) (c.avg x) (c.avg y) :=
  h.op _ (b.avg_cost ..)

theorem osc : b.R u v (n + 1) (c.osc x) (c.osc y) :=
  (h.mono (Nat.le_succ _)).sub h.avg

theorem prim (hw : 0 ≤ u + v := by omega) : b.R u v (n + 1) (c.prim x) (c.prim y) :=
  h.op _ (b.prim_cost _ _ hw)

theorem perturb (hx : (s.test u v).B (x' - x) (n * p - g)) : b.R u v n x' y where
  actual := (hx.mono (sub_le_self _ b.pos.le)).of_sub h.actual
  gap := hx.trans h.gap

theorem modify (hy : (s.test u v).B (y - y') (n * p - g)) : b.R u v n x y' where
  actual := h.actual
  gap := h.gap.trans hy

theorem der (i) : b.R u v (n + 1) (c.d i x) (c.frozen.d i y) :=
  (h.op (c.d i).toLinearMap.toAddMonoidHom (b.d_cost ..)).modify
    ((b.gap_cost u v i h.prior).mono (by push_cast; rw [add_mul]; tiny_linarith only [b.nn]))

variable [CompleteSpace A] {V : Vec A}

theorem push (hV : s.v.B V p) :
    b.R u v (n + 3) (c.push (c.h V) x) (c.frozen.push (c.h V) y) := by
  rw [b.toLaws.frozen_push]
  refine (h.avg.mono (by omega)).perturb ?_
  exact b.ok.weaken ((b.push_gap hV h.actual).mono (by push_cast; rw [add_mul]))
    (by omega) (by omega)

end R

theorem defect (hx : (s.test u v).B x (n * p - g)) : b.R u v n x 0 :=
  b.zero.perturb (by simpa)

end

/-!
## Child and displacement

For parent deformation and its rate, the displacement calculation
uses the columns of F times shift components. Velocity in a costly
column direction has correspondingly small weight.
-/

variable {F : Defo A} {v : Vec A}
  (hF : s.F.B F p) (hv : s.v.B v p)

section

theorem gather {u : ℤ} {x y z : A} {n : ℕ}
    (basePair : b.R u 0 2 z z) (d : b.R u 1 n (x - z) (y - z))
    (hn : 2 ≤ n := by decide) :
    b.R u 0 n x y := by
  simpa using (d.move (w := u) (z := 0) (m := n) (he := le_rfl)).add (basePair.mono hn)

section v
include hv

theorem vel (i) : b.R (-tilt i) 1 1 (v i) (v i) := b.start (hv i)

theorem relabel (i) : b.R (-tilt i) 1 2 (c.h v i) (c.frozen.h v i) :=
  (b.vel hv i).prim (by have := tilt_range i; omega)

end v
include hF

theorem par (i j) :
    b.R (1 + tilt j) 0 2 ((c.parent F).1 i j) ((c.frozen.parent F).1 i j) :=
  (b.start (hF.1 i j)).avg

theorem par₂ (i j) :
    b.R (1 + tilt j) 0 2 ((c.parent F).2 i j) ((c.frozen.parent F).2 i j) :=
  (b.start (hF.2 i j)).avg

include hv
variable [CompleteSpace A]

theorem at_diff (i j) :
    b.R (1 + tilt j) 1 4
      ((c.atQ F v - (c.parent F).1) i j) ((c.frozen.atQ F v - (c.parent F).1) i j) := by
  rw [b.toLaws.frozen_atQ, sub_self, Matrix.zero_apply]
  exact b.defect ((b.pull_gap hv (b.par hF i j).actual
    (b.toLaws.slow_avg _)).mono (by push_cast; tiny_linarith only))

theorem atR (i j) : b.R (1 + tilt j) 0 4 (c.atQ F v i j) (c.frozen.atQ F v i j) :=
  b.gather (b.par hF i j) (b.at_diff hF hv i j)

theorem rate_diff (i j) :
    b.R (1 + tilt j) 1 4
      ((c.rateQ F v - (c.parent F).2) i j) ((c.frozen.rateQ F v - (c.parent F).2) i j) := by
  rw [b.toLaws.frozen_rateQ, sub_self, Matrix.zero_apply]
  apply b.defect
  simp only [Cell.rateQ, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [add_sub_right_comm]
  apply Gauge.add
  · exact (b.pull_gap hv (b.par₂ hF i j).actual (b.toLaws.slow_avg _)).mono
      (by push_cast; tiny_linarith only)
  · refine Gauge.sum_bound _ fun k _ => ?_
    have slow := b.toLaws.slow_avg (F.1 i j)
    have h := b.ok.mul (hv k) (b.pull hv (b.slow_deriv (b.par hF i j).actual slow k)
      (b.toLaws.slow_d k slow))
    exact b.ok.weaken (h.mono (by push_cast; tiny_linarith only [b.nn])) le_rfl
      (by have := tilt_range k; omega)

theorem rateR (i j) : b.R (1 + tilt j) 0 4 (c.rateQ F v i j) (c.frozen.rateQ F v i j) :=
  b.gather (b.par₂ hF i j) (b.rate_diff hF hv i j)

theorem change₁ (i j) :
    b.R (1 + tilt j) 1 7
      (((c.child F v).1 - (c.parent F).1) i j)
      (((c.frozen.child F v).1 - (c.parent F).1) i j) := by
  simp only [Cell.child, Cell.km, mul_add, mul_one]
  rw [add_sub_right_comm, add_sub_right_comm (c.frozen.atQ F v)]
  refine ((b.at_diff hF hv i j).mono).add ?_
  have := tilt_range j
  simp only [Matrix.mul_apply]
  refine b.sum (fun k => ?_)
  exact ((b.atR hF hv i k).mul ((b.relabel hv k).der j)).move

theorem change₂ (i j) :
    b.R (1 + tilt j) 1 7
      (((c.child F v).2 - (c.parent F).2) i j)
      (((c.frozen.child F v).2 - (c.parent F).2) i j) := by
  simp only [Cell.child, Cell.km, mul_add, mul_one, add_assoc]
  rw [add_sub_right_comm, add_sub_right_comm (c.frozen.rateQ F v)]
  refine ((b.rate_diff hF hv i j).mono).add ?_
  have := tilt_range j
  simp only [Matrix.add_apply, Matrix.mul_apply]
  refine R.add (b.sum (fun k => ?_)) (b.sum (fun k => ?_))
  · exact ((b.rateR hF hv i k).mul ((b.relabel hv k).der j)).move
  · exact ((b.atR hF hv i k).mul ((b.vel hv k).der j)).move

theorem child₁ (i j) :
    b.R (1 + tilt j) 0 7 ((c.child F v).1 i j) ((c.frozen.child F v).1 i j) :=
  b.gather (b.par hF i j) (b.change₁ hF hv i j)

theorem child₂ (i j) :
    b.R (1 + tilt j) 0 7 ((c.child F v).2 i j) ((c.frozen.child F v).2 i j) :=
  b.gather (b.par₂ hF i j) (b.change₂ hF hv i j)

theorem slip (i) : b.R 1 1 5 (c.slip F v i) (c.frozen.slip F v i) := by
  simp only [Cell.slip, mulVec, dotProduct]
  exact b.sum (fun k => ((b.atR hF hv i k).mul (b.vel hv k)).move)

omit hF in
theorem bridgeR (i : Fin 3) {x : A} (hx : b.R (1 + tilt i) 0 2 x x)
    (hs : c.slow x) :
    b.R (1 + tilt i) 0 4 (c.bridge (c.h v) x) x :=
  hx.mono.perturb (b.ok.weaken
    ((b.bridge_gap hv hx.actual hs).mono (by push_cast; tiny_linarith only))
    (by decide) (by omega))

theorem disp₁ (i) :
    b.R 1 1 6 ((c.displ F v).1 i) ((c.frozen.displ F v).1 i) := by
  rw [b.toLaws.frozen_displ]
  simp only [Cell.displ, Cell.fDispl, mulVec, dotProduct]
  exact b.sum (fun k => ((b.bridgeR hv k (b.par hF i k) (b.toLaws.slow_avg _)).mul
    (b.relabel hv k)).move)

theorem disp₂ (i) :
    b.R 1 1 6 ((c.displ F v).2 i) ((c.frozen.displ F v).2 i) := by
  rw [b.toLaws.frozen_displ]
  simp only [Cell.displ, Cell.fDispl, ← b.toLaws.frozen_slip, Pi.add_apply, mulVec, dotProduct]
  exact (b.slip hF hv i).mono.add (b.sum (fun k => ((b.bridgeR hv k (b.par₂ hF i k)
    (b.toLaws.slow_avg _)).mul (b.relabel hv k)).move))

theorem stress {S} (hS : s.S.B S p) (i j) :
    b.R 2 2 13 (c.stress F S v i j) (c.frozen.stress F S v i j) :=
  ((b.start (hS i j)).mono.add ((b.slip hF hv i).mul (b.slip hF hv j))).push hv

end

/-!
## Residual estimates

For the adjugate used in the divergence, only distinct columns
are paired; hence at most one of them comes at the large cost.
-/

section Det
include hv

theorem km (i j) : b.R 0 0 3 (c.km v i j) (c.frozen.km v i j) := by
  have one : b.R 0 0 3 ((1 : Mat3 A) i j) ((1 : Mat3 A) i j) := by
    rw [one_apply]
    split
    · exact b.one.mono
    · exact b.zero
  have := tilt_range i
  exact one.add (((b.relabel hv i).der j).move)

theorem det : b.R 0 1 8 (c.detRate v) (c.frozen.detRate v) := by
  have adj (i j) : b.R 0 0 6 ((c.km v).adjugate i j) ((c.frozen.km v).adjugate i j) := by
    rw [adjugate_entry, adjugate_entry]
    exact ((b.km hv ..).mul (b.km hv ..)).sub ((b.km hv ..).mul (b.km hv ..))
  simp only [Cell.detRate, trace, diag_apply, mul_apply]
  refine b.sum fun i => b.sum fun j => ?_
  have := tilt_range j
  exact ((adj i j).mul ((b.vel hv j).der i)).move

end Det

section Forces
include hF hv

theorem dot (i) :
    b.R 1 1 4
      (((c.parent F).1 *ᵥ c.h v) i) (((c.frozen.parent F).1 *ᵥ c.frozen.h v) i) ∧
    b.R 1 1 4
      (((c.parent F).2 *ᵥ c.h v) i) (((c.frozen.parent F).2 *ᵥ c.frozen.h v) i) := by
  simp only [mulVec, dotProduct]
  exact ⟨b.sum fun j => ((b.par hF i j).mul (b.relabel hv j)).move,
         b.sum fun j => ((b.par₂ hF i j).mul (b.relabel hv j)).move⟩

variable [CompleteSpace A]

theorem inc (i) :
    b.R (2 + tilt i) 1 13 (c.inc F v i) (c.frozen.inc F v i) := by
  have := tilt_range i
  simp only [Cell.inc, Pi.sub_apply, Pi.smul_apply]
  refine R.sub (R.sub ?_ ?_) ?_
  · simp only [mulVec, dotProduct]
    exact b.sum fun j => ((b.child₁ hF hv j i).mul (b.disp₂ hF hv j)).move
  · simp only [mulVec, dotProduct]
    exact b.sum fun j => ((b.par₂ hF j i).mul (b.disp₁ hF hv j)).move
  · simp only [grad, dotProduct]
    exact R.rat (((b.sum
      (fun j => (b.dot hF hv j).1.mul (b.dot hF hv j).2)).der i).move) _

theorem adj (i j) :
    b.R (-1) 0 14
      ((c.child F v).1.adjugate i j) ((c.frozen.child F v).1.adjugate i j) := by
  have hr := tilt_range i
  have hs := tilt_sum i
  rw [adjugate_entry, adjugate_entry]
  exact ((b.child₁ hF hv _ _).mul (b.child₁ hF hv _ _)).move.sub
    (((b.child₁ hF hv _ _).mul (b.child₁ hF hv _ _)).move)

variable {S : Mat3 A}

theorem div (hS : s.S.B S p) (i) :
    b.R 1 2 16
      (DifferentialLayer.div c.d (c.child F v).1 S i)
        (DifferentialLayer.div c.frozen.d (c.frozen.child F v).1 S i) := by
  simp only [DifferentialLayer.div]
  exact b.sum fun j => b.sum fun k => (b.adj hF hv k j).mul ((b.start (hS i j)).der k)

theorem force (hS : s.S.B S p) (i) :
    b.R (2 + tilt i) 2 23
      (DifferentialLayer.force c.d (c.child F v).1 S i)
        (DifferentialLayer.force c.frozen.d (c.frozen.child F v).1 S i) := by
  simp only [DifferentialLayer.force, mulVec, dotProduct]
  exact b.sum fun j => ((b.child₁ hF hv j i).mul (b.div hF hv hS j)).move

theorem pressure (hS : s.S.B S p) {m} (hm : s.m.B m p) (i) :
    b.R (2 + tilt i) 1 24
      (c.pressure F S m v i) (c.frozen.pressure F S m v i) := by
  have := tilt_range i
  simp only [Cell.pressure, Pi.add_apply, Function.comp_apply, Pi.sub_apply]
  exact ((b.inc hF hv i).mono.sub (b.start (hm i)).mono).add (b.force hF hv hS i).prim.move

end Forces

theorem split {a d z n : ℤ} {x x' y y' : A}
    (hx : b.R a d 24 x x') (hy : b.R z n 24 y y')
    (hs : c.slow x) (hs' : c.slow x') :
    b.R a d 25 (c.avg (x + c.osc y)) (c.avg (x' + c.osc y')) ∧
    b.R z n 25 (c.osc (x + c.osc y)) (c.osc (x' + c.osc y')) := by
  have osc {u} (h : c.slow u) (v) : c.osc (u + c.osc v) = c.osc v := by
    rw [Cell.osc, b.toLaws.avg_pair h, add_sub_cancel_left]
  rw [b.toLaws.avg_pair hs, b.toLaws.avg_pair hs', osc hs, osc hs']
  exact ⟨hx.mono, hy.osc⟩

section Residual
variable {S : Mat3 A} {m : Vec A} {X : State A}
  (hS : s.S.B S p) (hm : s.m.B m p) (hX : s.X.B X p)
include hF hS hm hX

theorem res₁ [CompleteSpace A] (i) :
    let x := (c.res F S m X).1 i
    let y := (c.frozen.res F S m X).1 i
    b.R (-tilt i) 1 25 (c.avg x) (c.avg y) ∧
    b.R (2 + tilt i) 1 25 (c.osc x) (c.osc y) := by
  have := tilt_range i
  apply b.split
  · exact ((b.start (hX.1 i)).push hX.1).mono
  · exact (b.pressure hF hX.1 hS hm i).sub ((b.start hX.2).der i).move
  · exact b.push_slow hX.1
  · rw [b.toLaws.frozen_push]
    exact b.toLaws.slow_avg _

omit hF hS hm in
theorem res₂ :
    let x := (c.res F S m X).2
    let y := (c.frozen.res F S m X).2
    b.R 2 1 25 (c.avg x) (c.avg y) ∧ b.R 0 1 25 (c.osc x) (c.osc y) := by
  simp only [Cell.res, Cell.pack]
  rw [add_comm _ (c.avg _), add_comm _ (c.frozen.avg _)]
  exact b.split (b.start hX.2).avg.mono (b.det hX.1).mono
    (b.toLaws.slow_avg _) (b.toLaws.slow_avg _)

end Residual

theorem R.bound {b : Bill s c base p g} {u v n} {x y : A} (h : b.R u v n x y)
    (hn : n ≤ 100 := by decide) :
    (s.test u v).B x (100 * p) := by
  simpa only [Nat.cast_ofNat] using (h.mono hn).actual

theorem R.error {b : Bill s c base p g} {u v n} {x y : A} (h : b.R u v n x y)
    (hn : n ≤ 100 := by decide) :
    (s.test u v).B (x - y) (100 * p - g) := by
  simpa only [Nat.cast_ofNat] using (h.mono hn).gap

theorem pullback_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {g : Gauge B} {f : A →+ B} {x y : A} {r}
    (h : g.B (f x - f y) r) :
    (g.pullback f).B (x - y) r :=
  show g.B _ _ by rw [map_sub]; exact h

/-! ## Public estimates -/

include b

variable [CompleteSpace A]

public section

theorem result_bound (x) (hx : s.ins.B x p) :
    (s.outs c).B (result c x) (100 * p) := by
  rcases x with ⟨F, S, m, X⟩
  rcases hx with ⟨hF, hS, hm, hX⟩
  have h1 := b.res₁ hF hS hm hX
  have h2 := b.res₂ (F := F) (S := S) (m := m) hX
  exact ⟨⟨fun i j => (b.child₁ hF hX.1 i j).bound,
    fun i j => (b.child₂ hF hX.1 i j).bound⟩,
    fun i j => (b.stress hF hX.1 hS i j).bound,
    ⟨fun i => (h1 i).1.bound, h2.1.bound⟩, fun i => (h1 i).2.bound, h2.2.bound⟩

theorem error (x) (hx : s.ins.B x p) :
    (s.outs c).B (result c x - frozen c x) (100 * p - g) := by
  rcases x with ⟨F, S, m, X⟩
  rcases hx with ⟨hF, hS, hm, hX⟩
  have h1 := b.res₁ hF hS hm hX
  have h2 := b.res₂ (F := F) (S := S) (m := m) hX
  have l := b.toLaws
  simp only [result, frozen, ← l.frozen_child, ← l.frozen_stress, ← l.frozen_res,
    Prod.mk_sub_mk]
  exact ⟨⟨fun i j => (b.child₁ hF hX.1 i j).error,
    fun i j => (b.child₂ hF hX.1 i j).error⟩,
    fun i j => (b.stress hF hX.1 hS i j).error,
    pullback_sub ⟨fun i => (h1 i).1.error, h2.1.error⟩,
    pullback_sub ⟨fun i => (h1 i).2.error, h2.2.error⟩⟩

theorem frozen_bound (x) (hx : s.ins.B x p) :
    (s.outs c).B (frozen c x) (100 * p) := by
  simpa using (b.result_bound x hx).sub ((b.error x hx).mono (sub_le_self _ b.pos.le))

theorem displ : s.F.B F p → s.v.B v p → s.disp.B (c.displ F v) (100 * p) :=
  fun hF hv => ⟨fun i => (b.disp₁ hF hv i).bound, fun i => (b.disp₂ hF hv i).bound⟩

include hF hv

theorem displ_gap :
    s.disp.B (c.displ F v - c.fDispl F v) (100 * p - g) := by
  rw [← b.toLaws.frozen_displ]
  exact ⟨fun i => (b.disp₁ hF hv i).error, fun i => (b.disp₂ hF hv i).error⟩

theorem child_change : s.dF.B (c.child F v - c.parent F) (100 * p) :=
  ⟨fun i j => (b.change₁ hF hv i j).bound, fun i j => (b.change₂ hF hv i j).bound⟩

omit hF hv in
theorem pressure_bound {S m} (hF : s.F.B F p) (hS : s.S.B S p) (hm : s.m.B m p)
    (hv : s.v.B v p) : s.m.B (c.pressure F S m v) (100 * p) :=
  fun i => (b.pressure hF hv hS hm i).bound

end
end GaugeSpace.LayerSplice.Est.Bill

end

end OAI.Analysis.AsymptoticField
