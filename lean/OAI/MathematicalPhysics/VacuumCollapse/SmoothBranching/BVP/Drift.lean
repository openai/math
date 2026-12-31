module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Room

/-!
# Scalar flight and polynomial budgets

Now fix `n` long, the number of steps. We can pay polynomial losses
in n. A key to the two-point problem is that any sufficiently accurate
pseudo-orbit can first be studied by the scalar map: hyperbolic transverse
sizes decay from opposite ends, so their products are small throughout.
Here we first treat scalar pseudo-orbits on their own.

We get both a bounded square sum (useful for signed distortion) and
a logarithmic absolute sum, the latter by testing the quadratic drift
against a signed log. Hence (Gronwall) we have shadowing with
*polynomial* losses. This allows the exact Abel clocks to control the
duration and even give clock matching to infinitesimal error despite
large clock derivatives at the bottleneck (for inbound orbits).

For existence arguments we want a corridor paved with exact orbits.
This is handled by clock barriers.

Then we come back to the full dynamics and prove the basic Green
estimate (polynomial loss). All this precedes any choice of a solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick

class Span where
  n : Hy ℕ
  long : Huge YY ↑n

export BVP.Span (n long)

variable [Span]

def poly := Budget.poly YY ↑n
def logn : Hy ℝ := Real.log n

lemma pay : Y ≤ poly := Budget.level_le_poly _ _
lemma n_poly : Nat.cast n ≐[poly] 1 := long.same_poly
lemma n_huge : 1 ≺[Y] Nat.cast n := long.one_strict_level
lemma n_pos : Ev (0 < n) := long.pos.mono fun g => by exact_mod_cast g
lemma logn_pos : Ev (0 < logn) := long.log.pos
lemma logn_huge : 1 ≺[Y] logn := long.log.one_strict_level
lemma n_inv : (Nat.cast n)⁻¹ ≺[Y] 1 := by ugrow [n_huge]

lemma logn_small : logn ≺[Y] Nat.cast n := by
  unfold logn Y
  ugrow [long.log_subpow, long.one_strict, Budget.level_le_subpow YY ↑n]

variable {a b : Hy ℝ}

lemma exp_below (h : a ≲[Y] logn) : Real.exp a ≲[poly] 1 := by
  obtain ⟨C,hC,-,g⟩ := Budget.bound_level_iff.mp h
  refine (long.bound_poly_iff).mpr ⟨C,hC,?_⟩
  filter_upwards [long.pos,logn_pos,g] with _ p q g
  rw [Real.rpow_def_of_pos p, abs_one, mul_one, Real.abs_exp]
  rw [abs_of_pos q,mul_comm] at g
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans g)

lemma exp_poly (h : a ≲[Y] logn) : Real.exp a ≐[poly] 1 := by
  have e : Ev (Real.exp a * Real.exp (-a) = 1) :=
    filter_all _ => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ugrow [e,exp_below h, exp_below (a := -a) (by ugrow [h])]

lemma exp_tiny (h : Clear a) : Real.exp (-a * n) ≺[poly] 1 := by
  refine long.strict_poly_iff.mpr fun d hd => ?_
  have g : Ev (logn * d < a*n) := by
    ugrow [h.unit,h.pos,long.pos,logn_small,hd.level_bound]
  filter_upwards [g,long.pos] with _ g p
  rw [Real.rpow_def_of_pos p, Real.abs_exp, ← Real.exp_add, abs_one]
  unfold logn at g
  exact Real.exp_lt_one_iff.mpr (by rarith [g])

abbrev fog := small pay
abbrev loss (a : Hy ℝ) := fee pay a

variable {E : Type} [NormedAddCommGroup E]

lemma Gap.light {x y : Hy E} (h : Gap fog x y) : x ≈₀ y := by
  change ‖x - y‖ ≺[Y] 1
  ugrow [pay, h.tiny]

/-! ## Some hyperfinite conventions -/

def Ix (i : Hy ℕ) := Ev (i ≤ n)
def Pre (i : Hy ℕ) := Ev (i < n)

variable {i j : Hy ℕ}

lemma Ix.ev (hi : Ix i) : Ev (i ≤ n) := hi
lemma Pre.ev (hi : Pre i) : Ev (i < n) := hi
lemma Ix.zero : Ix 0 := Ev.of_forall (Nat.zero_le _)
lemma Ix.last : Ix n := Ev.of_forall le_rfl
lemma Pre.zero : Pre 0 := n_pos
lemma Pre.here (hi : Pre i) : Ix i := hi.ev.mono le_of_lt
lemma Pre.next (hi : Pre i) : Ix (i+1) := hi
lemma Pre.sub (hi : Pre i) : Ev (n - i = n - (i+1) + 1) := hi.ev.mono fun g => by omega

lemma Ix.all {p : Hy (ℕ → Prop)} (h : ∀ i : Hy ℕ, Ix i → Ev (p i)) :
    Ev (∀ i ≤ n, p i) := by
  rw [ev_forall]; intro i
  exact ev_imp.mpr (h i)

lemma Pre.all {p : Hy (ℕ → Prop)} (h : ∀ i : Hy ℕ, Pre i → Ev (p i)) :
    Ev (∀ i < n, p i) := by
  rw [ev_forall]; intro i
  exact ev_imp.mpr (h i)

lemma Ix.induct (p : Hy (ℕ → Prop)) (h0 : Ev (p 0))
    (step : ∀ i : Hy ℕ, Pre i → Ev (p i) → Ev (p (i+1))) (hi : Ix i) :
    Ev (p i) := by
  have g : Ev (∀ i < n, p i → p (i+1)) := Pre.all fun i hi => ev_imp.mpr (step i hi)
  filter_upwards [hi.ev,g,h0] with _ e g h
  exact Nat.rec (motive := fun i => i ≤ n → p i) (fun _ => h)
    (fun i ih h => g _ h (ih (Nat.le_of_succ_le h))) i e

lemma Ix.reverse (p : Hy (ℕ → Prop)) (hn : Ev (p n))
    (step : ∀ i : Hy ℕ, Pre i → Ev (p (i+1)) → Ev (p i)) (hi : Ix i) :
    Ev (p i) := by
  have g : Ev (∀ i < n, p (i+1) → p i) := Pre.all fun i hi => ev_imp.mpr (step i hi)
  filter_upwards [hi.ev,g,hn] with _ e g h
  exact Nat.decreasingInduction (motive := fun i _ => p i) (fun i h => g i h) h e

lemma Pre.max (x : Hy (ℕ → ℝ)) :
    ∃ j : Hy ℕ, Pre j ∧ Ev (∀ i < n, x i ≤ x j) := by
  have g : Ev (∃ j < n, ∀ i < n, x i ≤ x j) := by
    filter_upwards [n_pos] with _ p
    simpa using (Finset.range n).exists_max_image x (Finset.nonempty_range_iff.mpr p.ne')
  obtain ⟨j,g⟩ := ev_exists.mp g
  exact ⟨j,ev_and.mp g⟩

/-- Limited total size on steps, relative to some scale. -/
def Mass (a : Hy ℝ) (x : Hy (ℕ → ℝ)) : Prop :=
  ∑ i ∈ Finset.range n, |x i| ≲[Y] a

namespace Mass

open Finset

variable {x y z : Hy (ℕ → ℝ)}

lemma bound (h : Mass a x) : (∑ i ∈ range n, |x i|) ≲[Y] a := h

lemma mono (h : Mass a x) (e : a ≲[Y] b) : Mass b x :=
  h.bound.trans e

lemma smaller (h : Mass a x) (g : ∀ i : Hy ℕ, Pre i → y i ≲[Y] x i) : Mass a y := by
  obtain ⟨C,hC,-,e⟩ := Y.uniform (fun i => i < n) y x g
  have t : Ev (|∑ i ∈ range n, (|y i|)| ≤ C * ∑ i ∈ range n, |x i|) := by
    filter_upwards [e] with _ g
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _), mul_sum]
    exact sum_le_sum fun i hi => g i (mem_range.mp hi)
  unfold Mass; ugrow [h.bound,hC,t]

lemma total_abs (h : Mass a x) (g : Mass a y) : Mass a (fun i => |x i| + |y i|) := by
  unfold Mass
  have e (x y : ℝ) : abs (|x| + |y|) = |x| + |y| := abs_of_nonneg (by positivity)
  simp only [e, sum_add_distrib]
  exact h.bound.add g.bound

lemma smaller₂ (h : Mass a x) (g : Mass a y)
    (e : ∀ i : Hy ℕ, Pre i → z i ≲[Y] |x i| + |y i|) : Mass a z :=
  (h.total_abs g).smaller e

lemma const (h : n * b ≲[Y] a) : Mass a (fun _ => b) := by
  unfold Mass; simp only [sum_const, card_range, nsmul_eq_mul]; ugrow [h]

lemma inv : Mass 1 (fun _ => (n:ℝ)⁻¹) := const (by ugrow [long.pos])

lemma of_tiny (h : ∀ i : Hy ℕ, Pre i → x i ≺[poly] 1) : Mass 1 x :=
  inv.smaller fun i hi => by ugrow [h i hi,n_poly]

lemma partial_sum (h : Mass a x) (hi : Ix i) : (∑ j ∈ range i, x j) ≲[Y] a := by
  have g : Ev (|∑ j ∈ range i, x j| ≤ ∑ j ∈ range n, |x j|) :=
    hi.ev.mono fun e => (abs_sum_le_sum_abs ..).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => abs_nonneg _))
  ugrow [g,h.bound]

lemma sum (h : Mass a x) : (∑ i ∈ range n, x i) ≲[Y] a :=
  h.partial_sum .last

lemma log (h : Mass 1 x) : Mass logn x :=
  h.mono (by ugrow [logn_huge])

end Mass

/-- Logarithmic Gronwall. -/
lemma gronwall {c : Hy (ℕ → ℝ)} (hc : Mass logn c)
    (x err : Hy (ℕ → ℝ)) (pos : ∀ i : Hy ℕ, Ix i → Ev (0 ≤ x i))
    (step : ∀ i : Hy ℕ, Pre i → Ev (x (i+1) ≤ (1 + c i) * x i + err i)) (hi : Ix i) :
    ∃ j : Hy ℕ, Pre j ∧ x i ≲[poly] |x 0| + |err j| := by
  obtain ⟨j,hj,m⟩ := Pre.max err
  let weight : Hy (ℕ → ℝ) := fun k => Real.exp (∑ l ∈ Finset.range k, |c l|)
  have de : Ev (x i ≤ weight i * (x 0 + i * |err j|)) := by
    apply hi.induct (p := fun i => x i ≤ weight i * (x 0 + i * |err j|))
    · exact filter_all _ => by simp [weight]
    · intro k hk ih
      filter_upwards [ih, step k hk, pos k hk.here, hk.ev,m] with _ g e p h m
      have ew : weight (k+1) = weight k * Real.exp |c k| := by
        unfold weight
        rw [Finset.sum_range_succ, Real.exp_add]
      have cw : 1 + c k ≤ Real.exp |c k| := by
        rarith [Real.add_one_le_exp |c k|, le_abs_self (c k)]
      have w : 1 ≤ weight k * Real.exp |c k| :=
        ew ▸ (show 1 ≤ weight (k+1) from Real.one_le_exp (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      rw [ew,Nat.cast_add,Nat.cast_one]
      rarith [e,cw * p,g * Real.exp_pos |c k|,(m k h).trans (le_abs_self _), w * abs_nonneg (err j)]
  have w : weight i ≐[poly] 1 := exp_poly <|
    (hc.smaller (y := fun i => |c i|) (fun _ _ => by ugrow [])).partial_sum hi
  have s : Ev (0 ≤ (i:ℝ) ∧ (i:ℝ) ≤ n) :=
    hi.ev.mono fun h => ⟨by positivity, by exact_mod_cast h⟩
  exact ⟨j,hj,by ugrow [pos i hi,de,w,s,n_poly]⟩

/-! ## Testing the scalar drift -/

private def test (d x : ℝ) :=
  Real.log (d + max x 0) - Real.log (d + max (-x) 0)

omit [Span] in
private lemma log_growth {x y w : ℝ} (x0 : 0 < x) (y0 : 0 < y) (h : y-x ≤ x*w) :
    Real.log y - Real.log x ≤ w := by
  rw [← Real.log_div y0.ne' x0.ne']
  have g := Real.log_le_sub_one_of_pos (div_pos y0 x0)
  have e : y / x ≤ 1+w := (div_le_iff₀ x0).mpr (by rarith [h])
  rarith [g,e]

omit [Span] in
private lemma testing {d x y : ℝ} (dp : 0 < d) (hx : |x| ≤ 1) (h : y ≤ x - x^2/2 + d^2) :
    |x| ≤ 4 * (test d x - test d y) + 9*d := by
  let z := x - x^2/2
  have p (x : ℝ) : 0 < d + max x 0 := add_pos_of_pos_of_nonneg dp (le_max_right ..)
  have cost {x y} (l : y ≤ x + d^2) :
      Real.log (d + max y 0) - Real.log (d + max x 0) ≤ d := by
    have g : max y 0 ≤ max x 0 + d^2 :=
      max_le (l.trans (by rarith [le_max_left x 0])) (add_nonneg (le_max_right ..) (sq_nonneg _))
    exact log_growth (p _) (p _) (by rarith [g,dp * le_max_right x 0])
  change y ≤ z + d^2 at h
  have hz : test d y - test d z ≤ 2*d := by
    unfold test; rarith [cost h, cost (show -z ≤ -y + d^2 by rarith [h])]
  have g : test d z - test d x ≤ (d - |x|)/4 := by
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    unfold test
    rcases le_total 0 x with e|e
    · have v : 0 ≤ z := by unfold z; rarith [e*hi,e]
      rw [abs_of_nonneg e,max_eq_left v,max_eq_left e,
        max_eq_right (neg_nonpos.mpr v),max_eq_right (neg_nonpos.mpr e),sub_sub_sub_cancel_right]
      refine log_growth (by positivity) (by positivity) ?_
      unfold z; rarith [sq_nonneg d, sq_nonneg x]
    · have v : z ≤ 0 := by unfold z; rarith [e,sq_nonneg x]
      rw [abs_of_nonpos e,max_eq_right v,max_eq_right e,
        max_eq_left (neg_nonneg.mpr v),max_eq_left (neg_nonneg.mpr e),sub_sub_sub_cancel_left]
      refine log_growth (by rarith [dp,v]) (by rarith [dp,e]) ?_
      unfold z; rarith [sq_nonneg d, sq_nonneg x,sq_nonneg x * dp,sq_nonneg x * lo]
  rarith [g,hz]

private lemma telescope {b c : Hy ℝ} {x : Hy (ℕ → ℝ)} (u : Hy (ℕ → ℝ))
    (l : u 0 ≲[Y] b) (r : u n ≲[Y] b) (h : n*c ≲[Y] b)
    (s : ∀ i : Hy ℕ, Pre i → Ev (|x i| ≤ u i - u (i+1) + c)) :
    Mass b x := by
  have g : Ev (∀ i < n, |x i| ≤ u i - u (i+1) + c) := Pre.all s
  have e : Ev (0 ≤ ∑ i ∈ Finset.range n, |x i| ∧
      ∑ i ∈ Finset.range n, |x i| ≤ u 0 - u n + n*c) := by
    filter_upwards [g] with _ g
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simpa only [Finset.sum_add_distrib,Finset.sum_range_sub',Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum fun i hi => g i (Finset.mem_range.mp hi)
  unfold Mass
  ugrow [e,l,r,h]

private lemma test_bound (ha : Ev (|a| ≤ 1/10)) : test n⁻¹ a ≲[Y] logn := by
  have d : Ev ((n:ℝ)⁻¹ < 1/2) := by ugrow [n_inv]
  have g : Ev (|test n⁻¹ a| ≤ logn) := by
    filter_upwards [ha,d,long.pos] with _ ha d hp
    have bound (x : ℝ) (l : x ≤ 1/10) :
        Real.log ((n:ℝ)⁻¹ + max x 0) ∈ Icc (-logn) 0 := by
      have w := inv_pos.mpr hp
      have p : (n:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ + max x 0 := by rarith [le_max_right x 0]
      unfold logn
      rw [← Real.log_inv]
      refine ⟨Real.log_le_log w p, Real.log_nonpos (w.le.trans p) ?_⟩
      rarith [d,max_le l (show (0:ℝ) ≤ 1/10 by norm_num)]
    obtain ⟨al,au⟩ := abs_le.mp ha
    obtain ⟨l,u⟩ := bound a au
    obtain ⟨l',u'⟩ := bound (-a) (by rarith [al])
    unfold test
    exact abs_le.mpr ⟨by rarith [l,u'], by rarith [l',u]⟩
  ugrow [g]

variable [Scale] [Rig] [Room]

structure Drifts (x : Hy (ℕ → ℝ)) : Prop where
  bounds {i : Hy ℕ} : Ix i → In 2 (x i)
  miss {i : Hy ℕ} : Pre i → x (i+1) - f (x i) ≺[poly] 1

namespace Drifts
variable {x : Hy (ℕ → ℝ)}

lemma drop (h : Drifts x) (hi : Pre i) :
    Ev (x (i+1) ≤ x i - (x i)^2/2 - r.D^2 + ((n:ℝ)⁻¹)^2) := by
  have t : Ev (x (i+1) - f (x i) ≤ ((n:ℝ)⁻¹)^2) := by ugrow [n_poly,h.miss hi]
  exact filter_all _ => by rarith [¡t, ¡(parabola (h.bounds hi.here))]

lemma square (h : Drifts x) : Mass 1 (fun i => (x i)^2 + r.D^2) := by
  refine telescope (c := 2*((n:ℝ)⁻¹)^2) (fun i => 2*x i)
    (by ugrow [(h.bounds .zero).lim.real]) (by ugrow [(h.bounds .last).lim.real])
    (by ugrow [n_huge]) ?_
  exact fun i hi => (h.drop hi).mono fun e => by
    rw [abs_of_nonneg (by positivity)]
    rarith [e,sq_nonneg r.D]

lemma mass (h : Drifts x) : Mass logn x := by
  have u {i : Hy ℕ} (hi : Ix i) : 4*test n⁻¹ (x i) ≲[Y] logn := by
    ugrow [test_bound (a := x i) (h.bounds hi).small]
  refine telescope (c := 9*((n:ℝ)⁻¹)) (fun i => 4*test n⁻¹ (x i))
    (u .zero) (u .last) (by ugrow [logn_huge]) ?_
  intro i hi
  filter_upwards [long.pos,(h.bounds hi.here).small,h.drop hi] with _ p b e
  rw [Real.norm_eq_abs] at b
  rw [← mul_sub]
  exact testing (inv_pos.mpr p) (by rarith [b]) (by rarith [e,sq_nonneg r.D])

end Drifts

def A : Hy (ℕ → ℝ → ℝ) := fun i => f^[i]

omit [Span] [Room] in
lemma A_next : Ev (∀ i a, A (i+1) a = f (A i a)) :=
  .of_forall fun _ _ => Function.iterate_succ_apply' ..

lemma Mass.dev {x y : Hy (ℕ → BP)} (hx : Mass a (fun i => ‖x i‖)) (hy : Mass a (fun i => ‖y i‖))
    (h : ∀ i : Hy ℕ, Pre i → In 8 (x i, y i)) : Mass a (fun i => deviation (x i, y i)) :=
  hx.smaller₂ hy fun i hi => by vgrow [deviation_bound (h i hi)]

lemma Mass.dev_axis {x y : Hy (ℕ → ℝ)} (hx : Mass a x) (hy : Mass a y)
    (h : ∀ i : Hy ℕ, Pre i → In 8 (x i, y i)) :
    Mass a (fun i => deviation (axis (x i), axis (y i))) := by
  apply Mass.dev
  · simpa only [Mass, norm_axis, abs_abs] using hx
  · simpa only [Mass, norm_axis, abs_abs] using hy
  · exact fun i hi => (h i hi).fst.axis.pair (h i hi).snd.axis

lemma Drifts.close {x : Hy (ℕ → ℝ)} (h : Drifts x) (hi : Ix i) :
    Gap fog (A i (x 0)) (x i) := by
  let y : Hy (ℕ → ℝ) := fun i => A i (x 0)
  let d : Hy ℝ := (n:ℝ)⁻¹
  have dp := long.pos.mono inv_pos.mpr
  have dpoly : d ≐[poly] 1 := by unfold d; ugrow [n_poly]
  let z : Hy (ℕ → ℝ) := fun i => if |y i-x i| ≤ d then y i else x i
  have gap (i : Hy ℕ) : Ev (|z i-x i| ≤ d) :=
    dp.mono fun p => by dsimp [z]; split; assumption; simpa only [sub_self,abs_zero] using p.le
  have dg : d ≺[Y] 1 := n_inv
  have mz : Mass logn z :=
    h.mass.smaller₂ (show Mass logn (fun _ => d) from Mass.inv.log) fun i _ => by ugrow [gap i]
  have bx {i : Hy ℕ} (hi : Pre i) : In 8 (x i) := (h.bounds hi.here).widen 8
  have bz {i : Hy ℕ} (hi : Pre i) : In 8 (z i) :=
    (h.bounds hi.here).halo 8 (show ‖z i-x i‖ ≺[Y] 1 by vgrow [gap i,dg])
  have cost := mz.dev_axis h.mass (fun _ hi => (bz hi).pair (bx hi))
  let D : Hy (ℕ → ℝ) := fun i => min |y i-x i| d
  obtain ⟨j,hj,g⟩ := gronwall cost D (fun i => |x (i+1)-f (x i)|)
    (fun _ _ => dp.mono fun p => le_min (abs_nonneg _) p.le)
    (fun i hi => by
      filter_upwards [link_lip (bz hi) (bx hi), A_next,
        deviation_nonneg (z := (axis (z i), axis (x i))),dp] with _ l a e p
      change 0 < d at p
      dsimp [D]
      by_cases t : |y i - x i| ≤ d
      · rw [min_eq_left t]
        have s : z i = y i := ite_eq_left t
        rw [s] at l ⊢
        apply le_trans (min_le_left ..)
        have yn : y (i+1) = f (y i) := a ..
        rw [yn]
        exact (abs_sub_le _ (f (x i)) _).trans
          (add_le_add l (abs_sub_comm _ _).le)
      · rw [min_eq_right (le_of_not_ge t)]
        apply le_trans (min_le_right ..)
        rarith [e*p,abs_nonneg (x (i+1)-f (x i))]) hi
  have d0 : Ev (D 0 = 0) := dp.mono fun p => by
    change min |x 0-x 0| d = 0
    rw [sub_self,abs_zero,min_eq_left p.le]
  have small : D i ≺[poly] 1 := by ugrow [d0,g,h.miss hj]
  have less : Ev (D i < d) := by ugrow [small,dpoly,show Ev (0 < d) from dp]
  have w : Ev (|y i-x i| = D i) := less.mono fun e => by
    unfold D at *
    exact (min_eq_left ((min_lt_iff.mp e).resolve_right (lt_irrefl _)).le).symm
  change |y i-x i| ≺[poly] 1
  ugrow [w,small]

/-! ## Exact scalar orbits -/

def Anchored (a : Hy ℝ) := ∀ ⦃i : Hy ℕ⦄, Ix i → In 2 (A i a)

lemma Drifts.anchor {x : Hy (ℕ → ℝ)} (h : Drifts x) (hx : ∀ i : Hy ℕ, Ix i → In 1 (x i)) :
    Anchored (x 0) :=
  fun i hi => (hx i hi).halo 2 (h.close hi).light

namespace Anchored

lemma init (h : Anchored a) : In 2 a := h .zero

lemma drift (h : Anchored a) : Drifts (fun i => A i a) where
  bounds hi := h hi
  miss {i} _ := by ugrow [A_next.mono fun g => g i a]

lemma cd (h : Anchored a) (hi : Ix i) : Ev (ContDiffAt ℝ 8 (A i) a) := by
  refine hi.induct (fun i => ContDiffAt ℝ 8 (A i) a) (.of_forall contDiffAt_id) ?_
  intro i hi ih
  filter_upwards [A_next,ih,((plot_f (h hi.here)).jet .refl).cd] with _ e g d
  rw [funext (e i)]
  exact d.comp _ g

lemma diff (h : Anchored a) (hi : Ix i) : Ev (DifferentiableAt ℝ (A i) a) :=
  (h.cd hi).mono fun g => g.differentiableAt (by decide)

lemma clock_germ (h : Anchored a) (hi : Ix i) (s : End) :
    Ev (∀ᶠ x in 𝓝 a, θ s (A i x) = θ s x - i) := by
  refine hi.induct (fun i => ∀ᶠ x in 𝓝 a, θ s (A i x) = θ s x - i) ?_ ?_
  · exact filter_all _ => .of_forall fun x => by rw [Nat.cast_zero,sub_zero]; rfl
  intro i hi ih
  have g : Ev (∀ᶠ y in 𝓝 (A i a), θ s (f y) = θ s y - 1) :=
    Gap.nhds fun _ e => θ_abel s ((h hi.here).halo 4 e)
  filter_upwards [A_next,g,ih,h.diff hi.here] with _ n g t d
  filter_upwards [t,d.continuousAt.eventually g] with x e k
  rw [n,k,e,Nat.cast_add,Nat.cast_one]
  rarith

lemma clock (h : Anchored a) (hi : Ix i) (s : End) :
    Ev (θ s (A i a) = θ s a - i) :=
  (h.clock_germ hi s).mono fun g => g.self_of_nhds

lemma rate (h : Anchored a) (hi : Ix i) (s : End) :
    Ev (deriv (θ s) (A i a) * deriv (A i) a = deriv (θ s) a) := by
  filter_upwards [θ_dif s h.init,θ_dif s (h hi),h.diff hi,h.clock_germ hi s]
    with _ l r d g
  exact (r.hasDerivAt.comp _ d.hasDerivAt).unique
    ((l.hasDerivAt.sub_const _).congr_of_eventuallyEq g)

lemma scale (h : Anchored a) (hi : Ix i) :
    Ev (deriv (A i) a = Real.exp (∑ j ∈ Finset.range i, jog (A j a))) := by
  refine hi.induct (fun i => deriv (A i) a = Real.exp (∑ j ∈ Finset.range i, jog (A j a))) ?_ ?_
  · exact filter_all _ => by simp [A]
  intro i hi ih
  filter_upwards [A_next,h.diff hi.here,(plot_f (h hi.here)).dif .refl,
    (df_clear (h hi.here)).pos,ih] with _ e d k p g
  have t : A (i+1) = f ∘ A i := funext (e i)
  have s : Real.exp (jog (A i a)) = deriv f (A i a) := Real.exp_log p
  rw [t,(k.hasDerivAt.comp _ d.hasDerivAt).deriv,g,Finset.sum_range_succ,Real.exp_add,s,mul_comm]

lemma mass_jog (h : Anchored a) : Mass logn (fun i => jog (A i a)) :=
  h.drift.mass.smaller fun _ hi => jog_bound (h hi.here)

lemma derivative (h : Anchored a) (hi : Ix i) : deriv (A i) a ≐[poly] 1 := by
  ugrow [h.scale hi,exp_poly (h.mass_jog.partial_sum hi)]

end Anchored

omit [Span] in
lemma θ_balance (s : End) (ha : In 8 a) :
    ((a^2 + r.D^2) * deriv (θ s) a) ≐[Y] 1 := by
  have l : Ev (1/2 ≤ (a^2 + r.D^2) * deriv (θ s) a ∧
      (a^2 + r.D^2) * deriv (θ s) a ≤ 2) := θ_slope s ha
  ugrow [l]

omit [Span] in
lemma θ_unit (s : End) (ha : In 8 a) (u : a ≐[Y] 1) : deriv (θ s) a ≐[Y] 1 := by
  ugrow [θ_balance s ha, u,raw.D]

namespace Anchored

lemma width (h : Anchored a) (u : a ≐[Y] 1) (hi : Ix i) :
    (A i a)^2 + r.D^2 ≐[poly] 1 := by
  ugrow [h.derivative hi,h.rate hi .stable,θ_unit .stable (h.init.widen 8) u,
    θ_balance .stable ((h hi).widen 8),pay]

lemma clock_fog (h : Anchored a) (u : a ≐[Y] 1) (hi : Ix i)
    (g : Gap fog b (A i a)) (s : End) : Gap fog (θ s b) (θ s (A i a)) := by
  have ia := (h hi).widen 8
  have ib := (h hi).halo 8 g.light
  obtain ⟨t,ht,e⟩ := θ_mean s ib ia
  have d : Ev (|t - A i a| ≤ |b - A i a|) := by
    filter_upwards [ht] with _ h
    rcases mem_uIcc.mp h with h|h <;>
      exact abs_le.mpr ⟨by rarith [h.1,h.2,le_abs_self (b-A i a),neg_le_abs (b-A i a)],
        by rarith [h.1,h.2,le_abs_self (b-A i a),neg_le_abs (b-A i a)]⟩
  have v : t^2 + r.D^2 ≐[poly] 1 := by vgrow [h.width u hi,d,g.tiny]
  change |θ s b - θ s (A i a)| ≺[poly] 1
  vgrow [e,g.tiny,v,θ_balance s (ib.interval ia ht),pay]

lemma jog_total (h : Anchored a) (u : a ≐[Y] 1) (v : A n a ≐[Y] 1) :
    Lim (∑ i ∈ Finset.range n, jog (A i a)) := by
  have he : Clear (Real.exp (∑ i ∈ Finset.range n, jog (A i a))) :=
    ⟨.of_forall (Real.exp_pos _), by
      ugrow [h.rate .last .stable,h.scale .last,θ_unit .stable (h.init.widen 8) u,
        θ_unit .stable ((h .last).widen 8) v]⟩
  simpa only [Real.log_exp] using he.log

/-- Duration cannot overshoot the tuned length by more than O(1). -/
lemma duration (h : Anchored a) :
    max 0 (n * r.P - Param.t * L) ≲[Y] 1 := by
  let plus : Hy ℝ := 2*R
  let minus : Hy ℝ := -plus
  have p : Far .stable plus := R_clear_mul 2
  have m : Far .unstable minus := by
    simpa only [Far,minus,signed,neg_neg] using p.clear
  have i : In 2 plus :=
    show Ev (|plus| ≤ plus) from p.clear.pos.mono fun g => (abs_of_pos g).le
  have j : In 2 minus := by simpa only [In,minus,norm_neg] using i
  let d : Hy ℝ := θ .stable plus - θ .unstable minus -
    r.offset .unstable + r.offset .stable
  have g : Ev ((n:ℝ) ≤ r.N + d) := by
    filter_upwards [θ_barrier .stable i h.init, θ_barrier .stable (h .last) j,
      h.clock .last .stable,θ_slip j,h.init.ev,(h .last).ev,raw.slip]
      with _ up lo clk s l r' e
    have hi : a ≤ plus := le_trans (le_abs_self _) l
    have hj : minus ≤ A n a := (abs_le.mp r').1
    unfold d
    rarith [e,s,clk,hi,hj,up hi,lo hj]
  have c : d ≲[Y] 1 := by
    unfold d
    ugrow [(plot_θ i p).lim.real,(plot_θ j m).lim.real,raw.offset .stable,raw.offset .unstable]
  let o : Hy ℝ := max 0 (n * r.P - Param.t * L)
  have t : Ev (0 ≤ o ∧ o ≤ |r.N*r.P - Param.t*L + d*r.P|) := by
    filter_upwards [g,period.pos] with _ g p
    refine ⟨le_max_left .., max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))⟩
    rarith [g*p]
  change o ≲[Y] 1
  ugrow [raw.duration,period.unit,c,t]

end Anchored

/-! ## Scalar corridors -/

structure Board (a b : Hy ℝ) : Prop where
  left : In (1/4) a
  right : In (1/4) b
  far : Far .stable a
  timing : θ .stable a - n ≈₀ θ .stable b

namespace Board
variable {x : Hy ℝ}

lemma start_clock (h : Board a b) (hx : x ≈₀ a) :
    θ .stable x - n ≈₀ θ .stable b :=
  (((plot_θ h.left h.far).halo hx).sub .refl).trans h.timing

lemma bounds (h : Board a b) (hx : x ≈₀ a) (hi : Ix i) :
    In (1/2) (A i x) := by
  have g := (h.start_clock hx).lt (Room.std.map fun R => 1/4 * R) (R_clear_mul _).pos
  refine (ev_and.mp (hi.induct
    (fun i => ‖A i x‖ ≤ 1/2 * R ∧ θ .stable (A i x) = θ .stable x - i)
    (ev_and.mpr ⟨(h.left.halo (1/2) hx).ev, filter_all _ => by
      rw [Nat.cast_zero,sub_zero]; rfl⟩) ?_)).1
  intro i hi ih
  have e : In (1/2) (A i x) := (ev_and.mp ih).1
  have v := f_in (e.widen 4)
  filter_upwards [A_next,ih,f_decr e,θ_abel .stable e,
    θ_barrier .stable (h.right.widen 8) v,h.right.ev,hi.ev,g,R_pos]
    with _ step ih d s t j hi hx p
  rw [step]
  have k : θ .stable (f (A i x)) = θ .stable x - (i+1 : ℕ) := by
    rw [s,ih.2,Nat.cast_add,Nat.cast_one]
    rarith
  rw [Real.norm_eq_abs] at hx j ih ⊢
  refine ⟨abs_le.mpr ⟨?_,d.trans (abs_le.mp ih.1).2⟩,k⟩
  rcases le_total b (f (A i x)) with lo|lo
  · rarith [p,lo,(abs_le.mp j).1]
  have ni : ((i+1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  rarith [k,ni,(abs_lt.mp hx).1,t lo,(abs_le.mp j).1]

lemma anchored (h : Board a b) (hx : x ≈₀ a) : Anchored x :=
  fun _ hi => (h.bounds hx hi).widen 2

lemma arrive (h : Board a b) (hx : x ≈₀ a) : A n x ≈₀ b :=
  θ_reflect .stable (h.bounds hx .last) (h.right.widen _)
    ((Gap.eq ((h.anchored hx).clock .last .stable)).trans (h.start_clock hx))

end Board

/-! ## Step pseudo-orbits -/

def S : Hy ℝ := σ^n

omit [Room] in
lemma S_pos : Ev (0 < S) := σ_pos.mono fun p => pow_pos p _

omit [Span] [Scale] [Rig] [Room] in
lemma haze_gap : Clear (1 - haze/2) :=
  .std (std_haze.map fun x => 1-x/2) (by upar)

omit [Room] in
lemma S_tiny : S ≺[poly] 1 := by
  have e : Ev (S = Real.exp (-((1 - haze/2)*pulse)*n)) :=
    filter_all _ => by unfold S σ; rw [← Real.exp_nat_mul]; congr 1; rarith
  ugrow [e, exp_tiny (haze_gap.mul pulse_clear)]

omit [Room] in
lemma S_split (hi : Ix i) : Ev (σ^i * σ^(n-i) = S) :=
  hi.ev.mono fun e => by rw [← pow_add,Nat.add_sub_of_le e]; rfl

omit [Room] [Span] in
lemma σ_pow (i : Hy ℕ) : Ev (0 < σ^i ∧ σ^i ≤ 1) :=
  filter_all _ => ⟨pow_pos ¡σ_pos _, pow_le_one₀ (le_of_lt ¡σ_pos) (le_of_lt ¡σ_lt)⟩

omit [Room] [Rig] [Scale] in
lemma mass_geom (p : Ev (0 < a)) (h : Clear (1-a)) : Mass 1 (fun i => a^i) := by
  have e : Ev (|∑ i ∈ Finset.range n, (|a^i|)| * (1-a) ≤ 1) := by
    filter_upwards [p] with _ p
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    simp only [abs_pow,abs_of_pos p]
    rarith [geom_sum_mul a n, pow_pos p n]
  unfold Mass; ugrow [e,h.unit,h.pos]

omit [Room] [Rig] [Scale] in
lemma Mass.reverse {x : Hy (ℕ → ℝ)} (h : Mass a x) : Mass a (fun i => x (n-1-i)) := by
  have g : Ev ((∑ i ∈ Finset.range n, |x (n-1-i)|) = ∑ i ∈ Finset.range n, |x i|) :=
    .of_forall (Finset.sum_range_reflect (fun i => |x i|) n)
  unfold Mass
  ugrow [g,h.bound]

omit [Room] [Rig] [Scale] in
lemma mass_geom_rev (p : Ev (0 < a)) (h : Clear (1-a)) :
    Mass 1 (fun i => a^(n-i)) := by
  refine (mass_geom p h).reverse.smaller fun i hi => ?_
  have g : Ev (a^(n-i) = a^(n-1-i)*a) :=
    hi.ev.mono fun l => by rw [← pow_succ]; rw [show n-1-i+1 = n-i by omega]
  ugrow [g,h.unit]

/-- Step errors smaller than any inverse polynomial. -/
structure Stay (x : Hy (ℕ → BP)) : Prop where
  bounds {i : Hy ℕ} : Ix i → In 1 (x i)
  kick {i : Hy ℕ} : Pre i → Gap fog (x (i+1)) (F (x i))

namespace Stay

variable {x y : Hy (ℕ → BP)}

lemma forward (h : Stay x) (err : ∀ i : Hy ℕ, Pre i →
    Ev (‖x (i+1)-F (x i)‖ ≤ (1 - σ) * b)) (p : Ev (0 ≤ b)) (hi : Ix i) :
    Ev (‖(x i).1.2‖ ≤ σ^i * ‖(x 0).1.2‖ + b) := by
  refine hi.induct (fun i => ‖(x i).1.2‖ ≤ σ^i * ‖(x 0).1.2‖ + b) ?_ ?_
  · exact p.mono fun p => by rw [pow_zero,one_mul]; rarith [p]
  intro i hi ih
  filter_upwards [ih,p_shrinks (h.bounds hi.here),err i hi,σ_pos] with _ g k e p
  have t : ‖(x (i+1)).1.2‖ - ‖(F (x i)).1.2‖ ≤ (1-σ)*b :=
    (norm_sub_norm_le ..).trans ((norm_snd_le _).trans ((norm_fst_le _).trans e))
  rw [pow_succ]
  rarith [p*g,t,k]

lemma backward (h : Stay x) (err : ∀ i : Hy ℕ, Pre i →
    Ev (‖x (i+1)-F (x i)‖ ≤ (1 - σ) * b)) (p : Ev (0 ≤ b)) (hi : Ix i) :
    Ev (‖(x i).2‖ ≤ σ^(n-i) * ‖(x n).2‖ + b) := by
  refine hi.reverse (fun i => ‖(x i).2‖ ≤ σ^(n-i) * ‖(x n).2‖ + b) ?_ ?_
  · exact p.mono fun p => by rw [Nat.sub_self,pow_zero,one_mul]; rarith [p]
  intro i hi ih
  filter_upwards [ih,q_expands (h.bounds hi.here),err i hi,σ_pos,σ_lt,hi.sub,p]
    with _ g k e s t l p
  have f : ‖(F (x i)).2‖ - ‖(x (i+1)).2‖ ≤ (1-σ)*b :=
    (norm_gain ..).2.trans ((norm_snd_le _).trans e)
  rw [l,pow_succ]
  rarith [s*g,k.1,s*f,sq_nonneg (1-σ)*p]

structure Tail (x : Hy (ℕ → BP)) (b : Hy ℝ) : Prop where
  pos : Ev (0 ≤ b)
  tiny : b ≺[poly] 1
  p {i : Hy ℕ} : Ix i → ‖(x i).1.2‖ ≲[Y] σ^i + b
  q {i : Hy ℕ} : Ix i → ‖(x i).2‖ ≲[Y] σ^(n-i) + b

lemma envelope (h : Stay x) :
    ∃ (j : Hy ℕ) (b : Hy ℝ), Pre j ∧ Tail x b ∧ b ≲[Y] ‖x (j+1)-F (x j)‖ := by
  obtain ⟨j,hj,m⟩ := Pre.max (fun i => ‖x (i+1)-F (x i)‖)
  let b : Hy ℝ := ‖x (j+1)-F (x j)‖ / (1-σ)
  have p : Ev (0 ≤ b) := by unfold b; ugrow [σ_slack.pos]
  have err (i : Hy ℕ) (hi : Pre i) : Ev (‖x (i+1)-F (x i)‖ ≤ (1-σ)*b) :=
    filter_all _ => by
      unfold b; rw [mul_div_cancel₀ _ (¡σ_slack.pos).ne']; exact (¡m) _ ¡hi.ev
  have tiny : b ≺[poly] 1 := by unfold b; ugrow [pay, (h.kick hj).tiny,σ_slack.unit]
  refine ⟨j,b,hj,⟨p,tiny, ?_, ?_⟩, by unfold b; ugrow [σ_slack.unit]⟩
  · intro i hi
    ugrow [h.forward err p hi,σ_pow i,p,(h.bounds .zero).lim.fst.snd.bound]
  · intro i hi
    ugrow [h.backward err p hi,σ_pow (n-i),p,(h.bounds .last).lim.snd.bound]

lemma tail (h : Stay x) : ∃ b : Hy ℝ, Tail x b := by
  obtain ⟨_,_,_,t,_⟩ := h.envelope
  exact ⟨_,t⟩

lemma product (h : Stay x) (hi : Ix i) :
    ‖(x i).1.2‖ * ‖(x i).2‖ ≺[poly] 1 := by
  obtain ⟨_,t⟩ := h.tail
  ugrow [pay,t.p hi,t.q hi,t.tiny,σ_pow i,σ_pow (n-i),S_split hi,S_tiny]

lemma mass_p (h : Stay x) : Mass 1 (fun i => ‖(x i).1.2‖) := by
  obtain ⟨b,t⟩ := h.tail
  have m : Mass 1 (fun _ => b) := .of_tiny (fun _ _ => t.tiny)
  exact (mass_geom σ_pos σ_slack).smaller₂ m (fun _ hi => by ugrow [t.p hi.here])

lemma mass_q (h : Stay x) : Mass 1 (fun i => ‖(x i).2‖) := by
  obtain ⟨b,t⟩ := h.tail
  have m : Mass 1 (fun _ => b) := .of_tiny (fun _ _ => t.tiny)
  exact (mass_geom_rev σ_pos σ_slack).smaller₂ m (fun _ hi => by ugrow [t.q hi.here])

lemma drift (h : Stay x) : Drifts (fun i => (x i).1.1) where
  bounds hi := (h.bounds hi).fst.fst.widen _
  miss {i} hi := by
    have e : Gap fog (F (x i)).1.1 (f (x i).1.1) := by
      change |(F (x i)).1.1 - f (x i).1.1| ≺[poly] 1
      ugrow [pay,mist_bound (h.bounds hi.here), h.product hi.here]
    vgrow [((h.kick hi).fst.fst.trans e).tiny]

lemma anchored (h : Stay x) : Anchored (x 0).1.1 :=
  h.drift.anchor fun _ hi => (h.bounds hi).fst.fst

lemma close (h : Stay x) (hi : Ix i) : Gap fog (A i (x 0).1.1) (x i).1.1 :=
  h.drift.close hi

lemma mass (h : Stay x) : Mass logn (fun i => ‖x i‖) := by
  have w : Mass logn (fun i => ‖(x i).1‖) :=
    h.drift.mass.smaller₂ h.mass_p.log (fun _ _ => by vgrow [])
  exact w.smaller₂ h.mass_q.log (fun _ _ => by vgrow [])

/-! ## Green estimate for the mixed problem

Along a stay or chordwise between stays, with error terms (no smallness
needed). We use a backward induction with a cone to be able to apply
forward Gronwall here, just like in the scalar case. -/

lemma green (hx : Stay x) (hy : Stay y)
    (v : Hy (ℕ → BP))
    (left : ‖(v 0).1‖ ≲[poly] a)
    (right : ‖(v n).2‖ ≲[poly] a)
    (err : ∀ i : Hy ℕ, Pre i → ‖v (i+1) - T (x i,y i) (v i)‖ ≲[poly] a)
    (hi : Ix i) : ‖v i‖ ≲[poly] a := by
  let e : Hy (ℕ → ℝ) := fun i => ‖v (i+1) - T (x i,y i) (v i)‖
  obtain ⟨k,hk,m⟩ := Pre.max e
  let b : Hy ℝ := ‖(v n).2‖ + e k / slack
  have pe (i : Hy ℕ) : Ev (0 ≤ e i) := .of_forall (norm_nonneg _)
  have pb : Ev (‖(v n).2‖ ≤ b) :=
    filter_all _ => le_add_of_nonneg_right (div_nonneg ¡(pe k) (¡slack_clear.pos).le)
  have p : Ev (0 ≤ b) := pb.mono fun g => (norm_nonneg _).trans g
  have bound : b ≲[poly] a := by
    have g : e k ≲[poly] a := err k hk
    unfold b; ugrow [right,g,slack_clear.unit,pay]
  have box (j : Hy ℕ) (hj : Pre j) : In 8 (x j, y j) :=
    ((hx.bounds hj.here).pair (hy.bounds hj.here)).widen _
  have small (i : Hy ℕ) (hi : Ix i) : Ev (cone (v i) → ‖v i‖ ≤ b) := by
    refine hi.reverse (fun i => cone (v i) → ‖v i‖ ≤ b)
      (pb.mono fun g h => le_trans h g) ?_
    intro i h ih
    filter_upwards [step (box i h),slack_clear.pos,m,h.ev,ih] with _ s p m h ih
    intro c
    by_contra! l
    have g : e k / slack ≤ b := le_add_of_nonneg_left (norm_nonneg _)
    have g := (div_le_iff₀' p).mp (g.trans l.le)
    obtain ⟨c,_,u⟩ := (s _).robust c (v (i+1)) ((m i h).trans g)
    exact l.not_ge (u.trans (ih c))
  have mass := hx.mass.dev hy.mass box
  have base : ‖v 0‖ ≲[poly] a := by
    have t : Ev (‖v 0‖ ≤ b ∨ ‖v 0‖ ≤ ‖(v 0).1‖) :=
      filter_all _ => by
        rcases le_total ‖(v 0).1‖ ‖(v 0).2‖ with c|c
        · exact Or.inl ((¡(small 0 .zero)) (max_le c le_rfl))
        exact Or.inr (max_le le_rfl c)
    ugrow [t,bound,left]
  obtain ⟨j,hj,g⟩ := gronwall mass (fun i => ‖v i‖) (fun i => e i+b)
    (fun _ _ => .of_forall (norm_nonneg _)) (fun i hi => by
      filter_upwards [step (box i hi),small _ hi.next,pe i,p,
        deviation_nonneg (z := (x i,y i))] with _ s g pe p d
      rcases le_total ‖(v (i+1)).1‖ ‖(v (i+1)).2‖ with c|c
      · rarith [g (max_le c le_rfl),pe,d * norm_nonneg (v i),norm_nonneg (v i)]
      · apply le_trans (max_le le_rfl c)
        have t : ‖(v (i+1)).1‖ - ‖(T (x i,y i) (v i)).1‖ ≤ e i :=
          (norm_sub_norm_le ..).trans (norm_fst_le (v (i+1) - T (x i,y i) (v i)))
        rarith [(s (v i)).fore,t,p]) hi
  ugrow [g,base,bound, show e j ≲[poly] a from err j hj]

lemma compare (hx : Stay x) (hy : Stay y)
    (left : Gap (loss a) (x 0).1 (y 0).1)
    (right : Gap (loss a) (x n).2 (y n).2)
    (xe : ∀ i : Hy ℕ, Pre i → Gap (loss a) (x (i+1)) (F (x i)))
    (ye : ∀ i : Hy ℕ, Pre i → Gap (loss a) (y (i+1)) (F (y i)))
    (hi : Ix i) : Gap (loss a) (x i) (y i) :=
  hx.green hy (fun i => x i - y i) left.bound right.bound
    (fun i hi => (((xe i hi).sub (ye i hi)).via
      ((chord_F (hx.bounds hi.here) (hy.bounds hi.here)).mono Eq.symm)).bound) hi

lemma linear (hx : Stay x)
    (v : Hy (ℕ → BP))
    (left : ‖(v 0).1‖ ≲[poly] a)
    (right : ‖(v n).2‖ ≲[poly] a)
    (err : ∀ i : Hy ℕ, Pre i → ‖v (i+1) - fderiv ℝ F (x i) (v i)‖ ≲[poly] a)
    (hi : Ix i) : ‖v i‖ ≲[poly] a :=
  hx.green hx v left right (by simpa only [T,chord_diag] using err) hi

end Stay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
