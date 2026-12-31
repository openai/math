module

public import OAI.Analysis.AsymptoticField.GaugeSpace.GradedEstimates
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StressTransfer
import OAI.Analysis.AsymptoticField.TaylorChangeOfVariables
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# The pull/push identities

Paper III, Sec. RD, in particular the derivative identities of Lemma RDpush.
We derive these purely algebraically from the Taylor recurrence, including
the module identity push(pull(f)*g) = f*push(g) by a Cauchy product induction.
Then we sum using geometric decay from scale separation.

At the end, near-identity injectivity for the push on slow fields and
a Poincaré lemma for oscillatory fields.
-/

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace GaugeSpace.DifferentialLayer.Cell

open Matrix Finset Filter Topology

section Coefficients

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem clear_denoms (n : ℕ) (x : A) :
    (n + 1) • ((n + 1 : ℚ)⁻¹ • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_succ, smul_inv_smul₀ (by positivity)]

variable (c : Cell A) (h : Vec A)

theorem system : TaylorSystem (fun i => c.d i) h (c.tc h) where
  cancel n _ _ e := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at e
    exact smul_right_injective A (by positivity) e
  add := c.tc_add h
  first _ := rfl
  step _ _ := by rw [tc, clear_denoms]

theorem push_step (n x) :
    (n + 1) • c.pc h (n + 1) x = -∑ i, c.d i (c.pc h n (h i * x)) := by
  rw [pc, smul_neg, clear_denoms]

theorem pc_sum (n) (f : Vec A) :
    c.pc h n (∑ i, f i) = ∑ i, c.pc h n (f i) :=
  map_sum (c.pcAdd h n) _ _

theorem pc_nsmul (n) (q : ℕ) (x) :
    c.pc h n (q • x) = q • c.pc h n x :=
  map_nsmul (c.pcAdd h n) q x

variable {c} (l : c.Laws)
include l

/-- Here each derivative landing on x in the pc recurrence is canceled
by a term of the tc recurrence. -/
theorem module_coeff (n) {x} (hx : c.slow x) (y) :
    (∑ p ∈ antidiagonal n, c.pc h p.1 (c.tc h p.2 x * y)) = x * c.pc h n y := by
  induction n generalizing x y with
  | zero => simp [pc, tc, l.avg_mul_left hx]
  | succ n ih =>
    apply (system c h).cancel n
    rw [split_degree, ← mul_smul_comm _ x, push_step]
    trans (-(∑ i, c.d i (x * c.pc h n (h i * y)))) +
      ∑ i, c.d i x * c.pc h n (h i * y)
    · refine congrArg₂ (· + ·) ?_ ?_
      · simp only [push_step, sum_neg_distrib, mul_left_comm (h _) (c.tc ..)]
        rw [sum_comm]
        simp only [← map_sum, ih hx]
      · simp only [← pc_nsmul, ← smul_mul_assoc, (system c h).step, sum_mul, pc_sum, mul_assoc,
          mul_left_comm (h _) (c.tc ..)]
        rw [sum_comm]
        simp only [ih (l.slow_d _ hx)]
    · simp only [der_mul, sum_add_distrib, mul_neg, mul_sum]
      rw [neg_add_rev, add_assoc, neg_add_cancel, add_zero]

/-- Derivative of an averaged pushforward coefficient. Induction pulls L inside
the string of derivatives; the terms where L hits a factor h are all identical
up to permuting the derivatives. This is where we use commutation of c.d. -/
theorem der_pc {L : Der A} (hd : ∀ i, Function.Commute L (c.d i))
    (ha : Function.Commute L c.avg) (n x) :
    L (c.pc h (n + 1) x) =
      c.pc h (n + 1) (L x) - ∑ i, c.d i (c.pc h n (L (h i) * x)) := by
  induction n generalizing x with
  | zero =>
    simp only [pc, Nat.cast_zero, zero_add, inv_one, one_smul, map_neg, map_sum,
      hd _ _, ha _, der_mul, map_add, sum_add_distrib]
    exact (neg_add_rev ..).trans (sub_eq_add_neg ..).symm
  | succ n ih =>
    apply (system c h).cancel (n + 1)
    rw [← map_nsmul, push_step, smul_sub, push_step]
    have e : (∑ i, c.d i (∑ j, c.d j (c.pc h n (L (h j) * (h i * x))))) =
        -((n + 1) • ∑ j, c.d j (c.pc h (n + 1) (L (h j) * x))) := by
      simp only [smul_sum, ← map_nsmul, push_step, map_neg, map_sum, sum_neg_distrib, neg_neg]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [l.dd i j _, mul_left_comm]
    rw [map_neg, map_sum]
    simp only [hd _ _, ih, der_mul, pc_add, map_add, map_sub, sum_sub_distrib,
      sum_add_distrib, e]
    rw [add_smul (n + 1), one_smul]
    rw [sub_neg_eq_add, add_comm, ← add_assoc, neg_add_rev, sub_eq_add_neg]

theorem init_pc (v n x) (hn : n ≠ 0) :
    c.init (c.pc (c.h v) n x) = 0 := by
  induction n generalizing x with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    have e (i) : c.init (c.pc (c.h v) n (c.h v i * x)) = 0 := by
      by_cases hz : n = 0
      · rw [hz, pc, l.init_avg _, map_mul, Cell.h, Function.comp_apply, l.init_prim,
          zero_mul, map_zero]
      exact ih _ hz
    apply (system c (c.h v)).cancel n
    rw [← map_nsmul, push_step, smul_zero]
    simp only [map_neg, map_sum, l.init_d _ _, e, map_zero, sum_const_zero, neg_zero]

end Coefficients

theorem cofinite_add :
    Tendsto (fun p : ℕ × ℕ => p.1 + p.2) cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have hs := Set.finite_Iio n
  refine (hs.prod hs).subset fun p hp => ?_
  have e : p.1 + p.2 < n := lt_of_not_ge hp
  exact ⟨(Nat.le_add_right ..).trans_lt e, (Nat.le_add_left ..).trans_lt e⟩

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]

/-! ## Summation -/

structure Data (c : Cell A) (g : Gauge A) (p gap : ℝ) (v : Vec A) : Prop
    extends c.HasEstimates g p gap where
  rate : g.vec.B v p

namespace Data

variable {c : Cell A} {g : Gauge A} {p gap : ℝ} {v : Vec A}
variable (q : Data c g p gap v)
include q

local notation "H" => c.h v
local notation "P" => c.push H
local notation "T" => c.pull H

theorem cont_pc (n) : Continuous (c.pcAdd H n) := by
  refine q.equiv.continuous (p := p + n * (2 * p - gap)) ?_
  intro x r hx
  rw [← add_assoc]
  exact q.toHasEstimates.bound_pc q.rate hx n

variable [CompleteSpace A] {x : A}

theorem converges : c.Converges H := q.toHasEstimates.converges q.rate

theorem sumT (hx : c.slow x) : HasSum (fun n => c.tc H n x) (T x) :=
  (q.converges.tc hx).hasSum

theorem sumP (x) : HasSum (fun n => c.pc H n x) (P x) :=
  (q.converges.pc x).hasSum

theorem module_left (hx : c.slow x) (y) :
    P (T x * y) = x * P y := by
  have hf : Summable (fun ij : ℕ × ℕ => c.pc H ij.1 (c.tc H ij.2 x * y)) := by
    obtain ⟨r, hr⟩ := q.equiv.full x
    obtain ⟨s, hs⟩ := q.equiv.full y
    refine q.equiv.summable_decay (r := r + s + p) q.toHasEstimates.margin
      cofinite_add (fun ij => ?_)
    rw [Nat.cast_add, add_mul]
    have ht := q.toHasEstimates.bound_tc q.rate hx hr ij.2
    exact (q.toHasEstimates.bound_pc q.rate (q.mul ht hs) _).mono (by tiny_linarith only)
  have row (i) : HasSum (fun j => c.pc H i (c.tc H j x * y)) (c.pc H i (T x * y)) :=
    ((q.sumT hx).mul_right y).map (c.pcAdd H i) (q.cont_pc i)
  rw [(q.sumP _).unique (hf.hasSum.prod_fiberwise row)]
  refine (hasSum_antidiagonal hf.hasSum).unique (((q.sumP y).mul_left x).congr_fun ?_)
  exact fun n => module_coeff H q.toLaws n hx y

theorem init_push (x) : c.init (P x) = c.avg (c.init x) := by
  rw [← ((q.sumP x).map _ q.toGood.cont_init).tsum_eq]
  simp only [Function.comp_apply]
  rw [tsum_eq_single 0 (fun n hn => init_pc q.toLaws v n x hn)]
  exact q.toLaws.init_avg x

theorem pull_bridge (hx : c.slow x) :
    T x = x + (c.bridge H ∘ grad c.d x) ⬝ᵥ H := by
  have hb (i) : HasSum (fun n : ℕ => ((n + 1 : ℚ)⁻¹) • c.tc H n (c.d i x))
      (c.bridge H (c.d i x)) :=
    (q.converges.bridge (q.toLaws.slow_d i hx)).hasSum
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine (hasSum_tail_nat (q.sumT hx)).unique
    ((hasSum_sum (fun i _ => (hb i).mul_right (H i))).congr_fun ?_)
  intro n
  simp only [tc, smul_sum]
  exact sum_congr rfl fun i _ => (mul_smul_comm ..).symm.trans (mul_comm ..)

section Derivative

variable (L : Der A) (hd : ∀ i, Function.Commute L (c.d i))
  (ha : Function.Commute L c.avg) (hc : Continuous L)
include hd ha hc

theorem der_pull (hx : c.slow x) :
    L (T x) = T (L x) + ∑ i, L (H i) * T (c.d i x) := by
  have hs : c.slow (L x) := (ha x).symm.trans (congrArg L hx)
  exact (system c H).chain q.dd L.toLinearMap.toAddMonoidHom
    (fun _ _ => der_mul ..) hd hc (q.sumT hx) (q.sumT hs)
    (fun i => q.sumT (q.toLaws.slow_d i hx))

theorem der_push (x) :
    L (P x) = P (L x) - ∑ i, c.d i (P (L (H i) * x)) := by
  have ht := hasSum_tail_nat ((q.sumP x).map L hc)
  rw [Function.comp_apply, pc, ha x] at ht
  apply (sub_left_inj (a := c.avg (L x))).mp
  rw [sub_right_comm]
  refine ht.unique (((hasSum_tail_nat (q.sumP (L x))).sub
    (hasSum_sum fun i _ => (q.sumP (L (H i) * x)).map _ (q.toGood.cont_d i))).congr_fun ?_)
  exact fun n => der_pc H q.toLaws hd ha n x

end Derivative

/-! ## Near-identity arguments

On slow fields, push is near identity by the empty-degree term.
So is the vector version w ↦ push(K w): in degree zero the part
with K - 1 inherits a slow derivative on averaging. -/

theorem push_near {r} (hx : g.B x r) (he : P x = 0) : g.B (c.avg x) (r + 3 * p - gap) := by
  have h := q.toHasEstimates.bill.push_gap (i := 0) (j := 0) q.rate hx
  rw [he] at h
  exact sub_zero (c.avg x) ▸ h.symm

theorem inject_scalar (hx : c.slow x) (he : P x = 0) : x = 0 := by
  refine Gauge.Full.absorb q.equiv.full q.equiv.separated (δ := gap - 3 * p)
    (by tiny_linarith only [q.nn, q.wide]) ?_
  intro r hr
  have h := q.push_near hr he
  rw [show c.avg x = x from hx] at h
  exact h.mono (by tiny_linarith only)

theorem inject_vector {w} (hw : c.Slow w) (he : P ∘ (c.km v *ᵥ w) = 0) : w = 0 := by
  refine Gauge.Full.absorb q.equiv.full.vec q.equiv.separated.vec (δ := gap - 6 * p)
    (by tiny_linarith only [q.nn, q.wide]) ?_
  intro r hr i
  let b := q.toHasEstimates.bill
  have hh : g.vec.B H (p + p) := b.h_small q.rate
  have hJ := Gauge.cost_jacobian q.bound_d hh
  have hw' : g.vec.B (c.km v *ᵥ w) (p + p + p + r) := by
    rw [km, add_mulVec, one_mulVec]
    exact (hr.mono (by tiny_linarith only [q.nn])).add (q.product.mulVec hJ hr)
  have h := q.push_near (hw' i) (congrFun he i)
  rw [km, add_mulVec, one_mulVec,
    Pi.add_apply, map_add, show c.avg (w i) = w i from hw i] at h

  rw [← add_sub_cancel_right (w i) (c.avg ((jacobian c.d H *ᵥ w) i))]
  refine Gauge.B.sub (h.mono (by tiny_linarith only)) ?_
  rw [mulVec, dotProduct, map_sum]
  refine g.sum_bound fun j _ => ?_
  rw [jacobian_apply, q.toLaws.avg_mul _ (hw j), ← q.d_avg j _]
  exact (q.mul
    (b.slow_deriv (i := 0) (j := 0) (q.bound_avg (hh i)) (q.toLaws.slow_avg _) j)
    (hr j)).mono (by tiny_linarith only [q.nn])

theorem shift : c.Shift v where
  toLaws := q.toLaws
  converges := q.converges
  pull_add x y hx hy :=
    (((q.sumT hx).add (q.sumT hy)).congr_fun (fun n => c.tc_add H n x y)).tsum_eq
  push_add x y :=
    (((q.sumP x).add (q.sumP y)).congr_fun (fun n => c.pc_add H n x y)).tsum_eq
  pull_mul _ _ hx hy :=
    ((system c H).hasSum_mul (fun _ _ _ => der_mul ..) (q.sumT hx) (q.sumT hy)).tsum_eq
  module_left _ := q.module_left
  slow_push _ := q.toHasEstimates.bill.push_slow q.rate
  init_push := q.init_push
  der_pull L hd ha hc _ := q.der_pull L hd ha hc
  der_push := q.der_push
  cont_dt := q.cont_dt
  cont_d := q.toGood.cont_d
  pull_bridge _ := q.pull_bridge
  inj _ := q.inject_scalar
  vecInj _ := q.inject_vector

end Data

namespace Good

variable {c : Cell A} {g : Gauge A} {p gap : ℝ} (q : c.Good g p gap)
include q

/-- Construct the shift calculus. -/
public theorem transfer [CompleteSpace A] {v : Vec A} (wide : 100 * p < gap)
    (rate : g.vec.B v p) : c.Shift v :=
  Data.shift ⟨q.estimates wide, rate⟩

/-! ## Oscillatory exactness -/

/-- Correct a closed oscillatory covector by an approximate potential. -/
theorem correct (hf : c.FastHom g p) {w} (ha : c.avg ∘ w = 0)
    (hc : curl c.d w = 0) {r} (hr : g.vec.B w r) :
    ∃ a, g.B a (r + p) ∧ g.vec.B (w - grad c.d (c.osc a)) (r - (gap - p)) := by
  obtain ⟨R, hR, hav, hb, he⟩ := hf
  let a := ∑ j, R j (w j)
  have h : g.B a (r + p) := g.sum_bound fun _ _ => hR _ (hr _)
  have hs (i j) : c.d i (w j) = c.d j (w i) :=
    congrArg (fun M : Mat3 A => M j i) ((curl_eq_zero_iff ..).mp hc)
  have hz : c.osc a = a := by
    simp only [a, osc, map_sum, hav, sum_const_zero, sub_zero]
  refine ⟨a, h, ?_⟩
  rw [hz]
  intro i
  refine Gauge.B.trans (y := c.b i a) ?_
    ((q.small i h).symm.mono (by tiny_linarith only))
  have hi : w i = ∑ j, c.b j (R j (w i)) := by
    rw [he, osc, show c.avg (w i) = 0 from congrFun ha i, sub_zero]
  rw [hi, show a = ∑ j, R j (w j) from rfl, map_sum, ← sum_sub_distrib]
  refine g.sum_bound fun j _ => ?_
  rw [← hb j j _, ← hb j i _, ← map_sub]
  refine (hR j (Gauge.B.trans (q.small j (hr i)).symm ?_)).mono (by tiny_linarith only)
  rw [hs]
  exact q.small i (hr j)

/-- Exactness for oscillatory closed covectors, from the fast homotopy. -/
public theorem exact_osc [CompleteSpace A] (wide : 100 * p < gap) (hf : c.FastHom g p) :
    c.Exact := by
  intro w ha hc
  let f b := w - grad c.d (c.osc b)
  obtain ⟨_, h⟩ := q.equiv.full.vec (f 0)
  have hd : 0 < gap - p := by tiny_linarith only [wide, q.nn]
  refine Exists.elim
    ((q.equiv.complete.shift p).solve (C := 3 * p) (f := f) hd h ?_ ?_)
    (fun b hb => ⟨_, q.toLaws.avg_osc b, (sub_eq_zero.mp (q.equiv.separated.vec hb.2)).symm⟩)
  · intro r b b' _ _ hr
    unfold f
    rw [sub_sub_sub_cancel_left, ← grad_sub, ← osc_sub]
    exact (Gauge.cost_grad q.bound_d (q.bound_osc hr.symm)).mono
      (by tiny_linarith only)
  · intro r b _ _ hr
    have hav : c.avg ∘ f b = 0 := by
      unfold f
      rw [post_sub, ha]
      funext i
      simp only [Pi.sub_apply, Pi.zero_apply, Function.comp_apply, grad,
        ← q.d_avg i _, q.toLaws.avg_osc, map_zero, sub_self]
    have hz : curl c.d (f b) = 0 := by
      unfold f; rw [curl_sub, hc, curl_grad q.dd, sub_self]
    obtain ⟨a, h₁, h₂⟩ := q.correct hf hav hz hr
    refine ⟨b + a, ?_, ?_⟩
    · rw [add_sub_cancel_left]; exact h₁
    · unfold f; rw [osc_add, grad_add, ← sub_sub]; exact h₂

end Good
end GaugeSpace.DifferentialLayer.Cell

end

end OAI.Analysis.AsymptoticField
