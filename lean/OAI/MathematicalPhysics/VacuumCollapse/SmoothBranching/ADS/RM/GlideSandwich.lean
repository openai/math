module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GlideZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDyadGap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Algebra

/-!
# Frame commutators and cross-annulus estimates

For a composite operator through one piecewise multiplier, with the smoothing
and matching trade in `Fresco`, this proves Sobolev and off-band estimates.
This is the part of the annular theory suited e.g. to the quadratic action
(ADS Ysetup, Xlocal). One gets two orders in the off-band result.

We use boundedness also under iterated frame derivation (`Tier`). A simple
commutator argument with the Laplacian turns each such test into a gain
of one order across a relative frequency gap: divide by row energy minus
column energy, summing a geometric series (`MBd.ratio_gap`). This allows
retaining the full gain even at arbitrarily large frequency ratio.

Also the paired result `paired_gap`, using a commutator of
rather different nature (see below).

The second part of this file gives the annular sandwich estimates
for both paired and fresco, and finally concludes `GlideAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open scoped Topology

namespace Annulus

variable {I J K L : Type}

/-- Commutator with the frame derivative. -/
def act [Period] (i : Fin 4) (X : COp I J) : COp I J :=
  frameOp i ⊚ X - X ⊚ frameOp i

/-- Matrix on a frequency rectangle (row then column). -/
def rect [Period] (S T : Set ℝ) (X : COp I J) : COp I J :=
  lamSlice S ⊚ X ⊚ lamSlice T

section
variable [Period] (S T : Set ℝ) (X : COp I J)

lemma slice_proj :
    lamSlice S = MatOp.proj {i : CIdx × I | lam i.1 ∈ S} := by
  classical
  rw [lamSlice, MatOp.proj_eq]
  congr 1

open Classical in
lemma rect_get (j i) :
    (rect S T X).get j i =
      if lam j.1 ∈ S ∧ lam i.1 ∈ T then X.get j i else 0 := by
  rw [rect, lamSlice, lamSlice, MatOp.diag_mul_get, MatOp.mul_diag_get]
  split_ifs <;> simp_all

lemma rect_mem {j i} (h : (rect S T X).get j i ≠ 0) :
    lam j.1 ∈ S ∧ lam i.1 ∈ T := by
  rw [rect_get] at h
  exact of_not_not (fun e => h (ite_eq_right e))

lemma rect_dag : (rect S T X)† = rect T S X† := by
  refine MatOp.ext fun i j => ?_
  simp only [MatOp.dag_get, rect_get]
  split
  next h => rw [ite_eq_left h.symm]
  next h => rw [ite_eq_right (mt And.symm h), map_zero]

lemma rect_add (Y : COp I J) : rect S T (X+Y) = rect S T X + rect S T Y := by
  unfold rect
  rw [MatOp.add_mul, MatOp.mul_add]

variable [BaseAPI]

lemma frame_slice (i : Fin 4) :
    frameOp (I:=I) i ⊚ lamSlice S = lamSlice S ⊚ frameOp i := by
  refine frameOp_diag _ _ (fun p q he => ?_)
  simp only [cBlock, Prod.mk.injEq] at he
  have ha : lam p.1 = lam q.1 := by
    unfold lam lamAt slam
    rw [he.1, he.2.1]
  classical
  exact congrArg (fun t => if t ∈ S then (1:ℂ) else 0) ha

lemma act_rect (i : Fin 4) : act i (rect S T X) = rect S T (act i X) := by
  simp only [act, rect, MatOp.sub_mul, MatOp.mul_sub]
  rw [← (rowFin_frameOp i).mul_assoc, frame_slice,
    show (lamSlice S ⊚ frameOp i) ⊚ X ⊚ lamSlice T = lamSlice S ⊚ (frameOp i ⊚ X) ⊚ lamSlice T by
      rw [lamSlice, MatOp.diag_mul_assoc, (rowFin_frameOp i).mul_assoc]]
  rw [(colFin_frameOp i).mul_assoc, (colFin_frameOp i).mul_assoc, ← frame_slice]
  simp only [lamSlice, MatOp.mul_assoc_diag]

lemma act_dag (i : Fin 4) : act i X† = (act i X)† := by
  rw [act, act, MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, dag_frameOp, dag_frameOp,
    MatOp.mul_neg, MatOp.neg_mul, neg_sub_neg]

lemma lap_comm :
    MatOp.weight (full 2) ⊚ X - X ⊚ MatOp.weight (full 2) =
      -∑ i, (frameOp i ⊚ act i X + act i X ⊚ frameOp i) := by
  have summand (i : Fin 4) :
      frameOp i ⊚ act i X + act i X ⊚ frameOp i =
        (frameOp i ⊚ frameOp i) ⊚ X - X ⊚ frameOp i ⊚ frameOp i := by
    rw [act, MatOp.mul_sub, MatOp.sub_mul, (colFin_frameOp i).mul_assoc,
      (colFin_frameOp i).mul_assoc, (rowFin_frameOp i).mul_assoc]
    abel
  simp only [summand, Finset.sum_sub_distrib, ← frameOp_lap, MatOp.sub_mul, MatOp.mul_sub,
    MatOp.sum_mul, MatOp.mul_sum, MatOp.one_mul, MatOp.mul_one]
  abel

end

/-! ## Sobolev boundedness and relative gaps -/

variable [HPeriod] {b : Budget} {A B C : Hy ℝ} {s t u v : ℝ}
  {X X' : Hy (COp I J)} {S T : Hy (Set ℝ)}

lemma slice_omb (S : Hy (Set ℝ)) (w : Hy (Wt (CIdx × I))) :
    OMB b w w (lamSlice S) 1 :=
  RMB.of_mbd (.of_forall (by intro; rw [slice_proj]; exact MBd.proj ..))

lemma rect_omb {w : Hy (Wt (CIdx × I))} {z : Hy (Wt (CIdx × J))}
    (h : OMB b w z X A) (S T : Hy (Set ℝ)) :
    OMB b w z (rect S T X) A := by
  simpa only [rect, mul_one, one_mul] using (slice_omb S z).mul (h.mul (slice_omb T w))

abbrev Bound (b : Budget) (A : Hy ℝ) (s t : ℝ) (X : Hy (COp I J)) :=
  OMB b (full s) (full t) X A

lemma Bound.move (h : Bound b A s t X) (hs : s ≤ u) (ht : v ≤ t) :
    Bound b A u v X :=
  h.wmono_ev (.of_forall (full.mono hs)) (.of_forall (full.mono ht))

lemma Bound.turn (h : Bound b A s t X) : Bound b A (-t) (-s) X† := by
  simp only [Bound, SobWt.neg]
  exact h.dag

lemma bound_frame [BaseAPI] (i : Fin 4) (e : s = t+1) :
    Bound (I:=I) b 1 s t (frameOp i) := by
  subst s
  exact RMB.of_mbd (.of_forall (mbd_frameOp i t))

lemma Bound.of_lap (h : Bound b A s (t-2) (MatOp.weight (full 2) ⊚ X)) :
    Bound b A s t X := by
  have k : Bound (I:=J) b 1 (t-2) t (MatOp.weight (full 2)⁻¹) := by
    simp only [Bound, sub_eq_add_neg, SobWt.add, SobWt.neg]
    exact RMB.weight ..
  have u := k.mul h
  simp only [one_mul] at u
  refine u.congr (.of_forall ?_)
  intro
  refine MatOp.ext fun j i => ?_
  simp only [MatOp.weight_eq, MatOp.diag_mul_get, Wt.inv_apply, Complex.ofReal_inv]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ((full 2).ne_zero j)) _

/-- One extra derivative. -/
lemma Bound.step [BaseAPI] (h : Bound b A s t X)
    (hd : ∀ i, Bound b A s t (act i X)) :
    Bound b A (s+1) (t+1) X := by
  have hf (i) : Bound b A (s+1) t (frameOp i ⊚ X) := by
    have ha := (hd i).move (u:=s+1) (by linarith) le_rfl
    have hb := h.mul (bound_frame i rfl)
    simp only [mul_one] at hb
    simpa only [act, sub_add_cancel] using ha.add hb
  apply Bound.of_lap
  simp only [← frameOp_lap, MatOp.sub_mul, MatOp.one_mul, MatOp.sum_mul]
  refine (h.move (by linarith) (by linarith)).sub (RMB.sum fun i _ => ?_)
  have hb := (bound_frame (t:=t+1-2) i (by ring)).mul (hf i)
  simp only [one_mul] at hb
  exact hb.congr (.of_forall ((rowFin_frameOp i).mul_assoc ..).symm)

/-- Output band is high. -/
def Higher (S T : Hy (Set ℝ)) : Prop :=
  Ev (∀ r ∈ S, ∀ t ∈ T, 2*t ≤ r)

omit [HPeriod] in
lemma higher_of_gap (h : Ev (lamGap S T)) : Higher S T ∨ Higher T S := by
  unfold Higher
  apply ev_or.mp
  filter_upwards [h] with _ h
  obtain ⟨_,_,h|h⟩ := h
  · right
    exact fun _ hr _ hs => le_trans (mul_le_mul_of_nonneg_left (h.1 hs) (by norm_num)) (h.2 hr)
  · left
    exact fun _ hr _ hs => le_trans (mul_le_mul_of_nonneg_left (h.1 hs) (by norm_num)) (h.2 hr)

lemma Bound.slide (h : Bound b A s t X) (hg : Higher S T)
    (hu : u ≤ s) (hv : v-t = u-s) :
    Bound b A u v (rect S T X) := by
  obtain ⟨c, hm, hc⟩ := rect_omb h S T
  refine ⟨c, ?_, hc⟩
  filter_upwards [hm, hg] with _ hm hg
  rw [← mul_one c]
  refine MBd.change hm zero_le_one fun j i h => ?_
  obtain ⟨hj, hi⟩ := rect_mem _ _ _ h
  rw [full_apply, full_apply, full_apply, full_apply, one_mul, ← Real.rpow_sub (lam_pos _),
    ← Real.rpow_sub (lam_pos _), hv]
  exact Real.rpow_le_rpow_of_nonpos (lam_pos _) (by linarith [hg _ hj _ hi, lam_pos i.1])
    (by linarith)

/-- Divide a Laplacian commutator on the separated rectangle. -/
lemma divide_lap (hg : Higher S T)
    (h : Bound b A s (t-2) (MatOp.weight (full 2) ⊚ rect S T X -
      rect S T X ⊚ MatOp.weight (full 2))) :
    Bound b A s t (rect S T X) := by
  apply Bound.of_lap
  obtain ⟨c, hm, hc⟩ := h
  refine ⟨c / (1-1/4), ?_, ?_⟩
  · filter_upwards [hg, hm] with _ hg hm
    refine MBd.ratio_gap hm (full 2) (full 2) (by norm_num) (by norm_num) ?_ ?_
    · intro j i h
      rw [MatOp.weight_eq, MatOp.diag_mul_get] at h
      obtain ⟨hj, hi⟩ := rect_mem _ _ _ (right_ne_zero_of_mul h)
      rw [div_le_iff₀ ((full 2).pos _), full_apply, full_apply, Real.rpow_two, Real.rpow_two]
      have hk := pow_le_pow_left₀ (mul_nonneg (by norm_num) (lam_pos _).le) (hg _ hj _ hi) 2
      linarith
    · intro j i
      rw [MatOp.sub_get, MatOp.weight_eq, MatOp.weight_eq, MatOp.diag_mul_get,
        MatOp.mul_diag_get, Complex.ofReal_div, ← mul_assoc, sub_mul, one_mul,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((full 2).ne_zero _))]
      ring
  · ugrow [hc]

/-- Also test iterated commutators with the frame operators. -/
def Tier (b : Budget) (A : Hy ℝ) (s t : ℝ) : ℕ → Hy (COp I J) → Prop
  | 0, X => Bound b A s t X
  | n+1, X => Bound b A s t X ∧ ∀ i, Tier b A s t n (act i X)

variable {n : ℕ}

lemma Tier.bound (h : Tier b A s t n X) : Bound b A s t X := by
  cases n <;> rw [Tier] at h
  · exact h
  exact h.1

lemma Tier.diff (h : Tier b A s t (n+1) X) (i) : Tier b A s t n (act i X) := by
  rw [Tier] at h
  exact h.2 i

/-- Gain one order per commutator across a relative gap. The gain
is measured on the higher (here output) band. -/
lemma Tier.gain [BaseAPI] (h : Tier b A s t n X)
    (hg : Higher S T) (hu : u ≤ s) (hv : v - u = t - s + n) :
    Bound b A u v (rect S T X) := by
  induction n generalizing X u v with
  | zero =>
    simpa using h.bound.slide hg hu (v:=v) (by push_cast at hv; linarith)
  | succ n ih =>
    apply divide_lap hg
    push_cast at hv
    simp only [lap_comm, act_rect]
    refine (RMB.sum (fun i _ => RMB.add ?_ ?_)).neg
    · have hx := ih (v:=v-2+1) (h.diff i) hu (by linarith)
      simpa only [one_mul] using (bound_frame i rfl).mul hx
    · have hx := ih (u:=u-1) (v:=v-2) (h.diff i) (by linarith) (by linarith)
      simpa only [mul_one] using hx.mul (bound_frame i (by ring))

lemma Tier.prev (h : Tier b A s t (n+1) X) : Tier b A s t n X := by
  induction n generalizing X with
  | zero => rw [Tier]; exact h.bound
  | succ _ ih => rw [Tier]; exact ⟨h.bound, fun i => ih (h.diff i)⟩

lemma Tier.congr (h : Tier b A s t n X) (e : Ev (X = X')) :
    Tier b A s t n X' := by
  induction n generalizing X X' with
  | zero => rw [Tier]; exact h.bound.congr e
  | succ _ ih =>
    rw [Tier]
    exact ⟨h.bound.congr e, fun i => ih (h.diff i) (e.mono fun e => congrArg _ e)⟩

lemma Tier.add (h : Tier b A s t n X) (k : Tier b A s t n X') :
    Tier b A s t n (X+X') := by
  induction n generalizing X X' with
  | zero => rw [Tier]; exact h.bound.add k.bound
  | succ _ ih =>
    rw [Tier]
    refine ⟨h.bound.add k.bound, fun i => (ih (h.diff i) (k.diff i)).congr (.of_forall ?_)⟩
    intro
    rw [act, act, act, MatOp.mul_add, MatOp.add_mul]
    abel

lemma Tier.dag [BaseAPI] (h : Tier b A s t n X) : Tier b A (-t) (-s) n X† := by
  induction n generalizing X with
  | zero => rw [Tier]; exact h.bound.turn
  | succ _ ih =>
    simp only [Tier, act_dag]
    exact ⟨h.bound.turn, fun i => ih (h.diff i)⟩

/-- One-derivative Sobolev boundedness and two orders across gaps. -/
structure Bands (b : Budget) (A : Hy ℝ) (X : Hy (COp I J)) : Prop where
  one : Bound b A 1 1 X
  neg : Bound b A (-1) (-1) X
  gap {S T : Hy (Set ℝ)} (hs : Ev (lamGap S T)) :
    Bound b A (-1) 1 (rect S T X)

lemma Bands.mono (h : Bands b A X) (hab : A ≲[b] B) : Bands b B X :=
  ⟨h.one.trans hab, h.neg.trans hab, fun hs => (h.gap hs).trans hab⟩

lemma Bands.congr (h : Bands b A X) (e : Ev (X = X')) : Bands b A X' :=
  ⟨h.one.congr e, h.neg.congr e,
    fun hs => (h.gap hs).congr (e.mono fun e => congrArg _ e)⟩

lemma Bands.add (h : Bands b A X) (k : Bands b A X') : Bands b A (X+X') :=
  ⟨h.one.add k.one, h.neg.add k.neg, fun hs =>
    ((h.gap hs).add (k.gap hs)).congr (.of_forall (rect_add ..).symm)⟩

variable [BaseAPI]

lemma Tier.one (h : Tier b A s t n X)
    (hs : -1 ≤ s) (hs' : s ≤ 0) (ht : 0 ≤ t) (hn : t - s + n = 2) :
    Bound b A 1 1 X := by
  cases n with
  | zero => push_cast at hn; exact h.bound.move (by linarith) (by linarith)
  | succ _ => exact (h.bound.step (fun i => (h.diff i).bound)).move (by linarith) (by linarith)

lemma Tier.bands (h : Tier b A s t n X)
    (hs : -1 ≤ s) (hs' : s ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : t - s + n = 2) :
    Bands b A X := by
  refine ⟨h.one hs hs' ht hn, ?_, ?_⟩
  · simpa only [MatOp.dag_dag] using
      (h.dag.one (by linarith) (by linarith) (by linarith) (by linarith)).turn
  intro S T hg
  rcases higher_of_gap hg with hg|hg
  · exact h.gain hg hs (by linarith)
  simpa only [rect_dag, MatOp.dag_dag, neg_neg] using
    (h.dag.gain (u:=-1) (v:=1) hg (by linarith) (by linarith)).turn

/-! ## Products -/

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [RoughAPI]
  {m : ℝ} {R : Hy (COp K I)} {P : Hy (COp J K)}

omit [BaseAPI] in
lemma smooth_diff (h : Smooth b A m X) (i) : Smooth b A m (act i X) := by
  simpa only [one_mul, diffOp_frameV, act] using h.comm_diffOp (coeff_frameV i)

omit [BaseAPI] in
lemma smooth_tier (h : Smooth b A m X) (e : t + m ≤ s) (n : ℕ) :
    Tier b A s t n X := by
  induction n generalizing X with
  | zero => rw [Tier]; exact h.shift.omb e
  | succ n ih =>
    rw [Tier]
    exact ⟨h.shift.omb e, fun i => ih (smooth_diff h i)⟩

omit [Fintype I] in
lemma prod_rule (hp : Smooth b B m P) (h : Bound b A s t X) (i) :
    Ev (act i P ⊚ X + P ⊚ act i X = act i (P ⊚ X)) := by
  have kp : Bound b B (t-1) (t-1-m) P := hp.shift.omb (by linarith)
  have ke := bound_frame (I:=J) (b:=b) (s:=t) (t:=t-1) i (by ring)
  filter_upwards [kp.maps, ke.maps, h.maps] with _ kp ke h
  rw [act, act, act, MatOp.sub_mul, MatOp.mul_sub, (rowFin_frameOp i).mul_assoc,
    (colFin_frameOp i).mul_assoc, kp.mul_assoc ke h]
  abel

omit [Fintype I] in
lemma Tier.left (h : Tier b A s t n X) (hp : Smooth b B m P) (e : v + m ≤ t) :
    Tier b (B * A) s v n (P ⊚ X) := by
  induction n generalizing P X with
  | zero => rw [Tier]; exact (hp.shift.omb e).mul h.bound
  | succ n ih =>
    rw [Tier]
    refine ⟨(hp.shift.omb e).mul h.bound, fun i => ?_⟩
    exact ((ih h.prev (smooth_diff hp i)).add (ih (h.diff i) hp)).congr (prod_rule hp h.bound i)

omit [Fintype J] in
lemma Tier.right (h : Tier b A s t n X) (hr : Smooth b B m R) (e : s + m ≤ u) :
    Tier b (A * B) u t n (X ⊚ R) := by
  have k := (h.dag.left hr.dag (v:=-u) (by linarith)).dag
  simp only [MatOp.dag_mul, MatOp.dag_dag, neg_neg] at k
  simpa only [mul_comm] using k

/-! ## Limited regularity -/

variable [SeamAPI]
  {f : Hy (Bool → ESU → Matrix J I ℂ)} {g : Hy (ESU → Matrix J I ℂ)}

lemma side_tier (r : Bool) (n : ℕ) : Tier (I:=I) b 1 0 0 n (sidePower r n) := by
  have h (k : ℕ) : Bound (I:=I) b 1 0 0 (sidePower r k) := by
    simp only [Bound, SobWt.zero]
    exact RMB.of_mbd (.of_forall (mbd_sidePower ..))
  induction n with
  | zero => rw [Tier]; exact h 0
  | succ n ih =>
    rw [Tier]
    refine ⟨h _, fun i => ?_⟩
    have hg := (Coeff.const_std ((n:ℂ)+1)).mul ((coeff_z (b:=b)).ederiv i).ofReal
    simpa only [act, comm_frameOp_sidePower, one_mul] using
      ih.left (hg.smooth_scalarOp (I:=I)) (v:=0) (by simp)

/-- Matrix assembled from two sides. -/
def fused [Period] (f : Bool → ESU → Matrix J I ℂ) : COp I J :=
  matrixOp (fun x => f (decide (0 ≤ ESU.z x)) x)

lemma fused_eq (hg : Coeff b A g)
    (he : Ev (∀ x, f true x - f false x = ESU.z x ^ n • g x)) (r : Bool) :
    ∃ G : Hy (ESU → Matrix J I ℂ), Coeff b A G ∧
      Ev (fused f = matrixOp (f r) + sidePower (!r) n ⊚ matrixOp G) := by
  obtain ⟨G,hG,e⟩ : ∃ G : Hy (ESU → Matrix J I ℂ), Coeff b A G ∧
      Ev (∀ x, f (!r) x - f r x = ESU.z x ^ n • G x) := by
    cases r
    · exact ⟨g,hg,he⟩
    refine ⟨-g, hg.neg, he.mono (fun e x => ?_)⟩
    change f false x - f true x = _ • -g x
    rw [smul_neg, ← e, neg_sub]
  refine ⟨G,hG,?_⟩
  filter_upwards [e, hG.memLp (p:=2)] with _ e hG
  rw [fused, sidePower_eq, scalarOp_mul_matrixOp (memLp_sidePowerFn ..) hG, ← map_add]
  congr 1
  funext x
  rw [Pi.add_apply, sidePowerFn]
  split
  next hx =>
    have hr : decide (0 ≤ ESU.z x) = (!r) := by cases r <;> simpa [onSide] using hx
    rw [hr, ← Complex.ofReal_pow, Complex.coe_smul, ← e, add_sub_cancel]
  next hx =>
    have hr : decide (0 ≤ ESU.z x) = r := by cases r <;> simpa [onSide] using hx
    rw [hr, zero_smul, add_zero]

lemma fused_tier (hf : ∀ r : Bool, Coeff b A (f r)) (hg : Coeff b A g)
    (he : Ev (∀ x, f true x - f false x = ESU.z x ^ n • g x)) :
    Tier b A 0 0 n (fused f) := by
  obtain ⟨G,hG,e⟩ := fused_eq hg he false
  have h := (side_tier (!false) n).right hG.smooth_matrixOp (u:=0) (by simp)
  simp only [one_mul] at h
  exact ((smooth_tier (hf false).smooth_matrixOp (by simp) _).add h).congr (e.mono Eq.symm)

omit [BaseAPI] [RoughAPI] in
lemma fused_sewn (hf : ∀ r : Bool, Coeff b A (f r)) (hg : Coeff b A g)
    (he : Ev (∀ x, f true x - f false x = ESU.z x ^ n • g x)) :
    Sewn b A 0 .T .T n (fused f) (fun r => matrixOp (f r)) := by
  refine (Sewn.matrix_match hf hg he).congr (.of_forall ?_) (.of_forall rfl)
  intro
  unfold fused
  congr 1
  funext x
  split
  next h => rw [decide_eq_true h]
  next h => rw [decide_eq_false h]

variable {Y : Hy (Bool → COp I J)}

lemma fresco_bands (h : Fresco b A X Y) : Bands b A X := by
  change Fresco b (@A) (@X) (@Y) at h
  induction h with
  | smooth h =>
    exact (smooth_tier (t:=0) (s:=0) h (by simp) 2).bands
      (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  | @piece _ _ _ _ j k _ _ _ _ _ _ _ hj hk hp hq hf hg he =>
    have hk' : (k:ℝ) ≤ 1 := by exact_mod_cast hk
    have ht := ((fused_tier hf hg he).right hq (u:=-(k:ℝ)) (by simp)).left hp (v:=j) (by simp)
    simp only [mul_assoc]
    exact ht.bands (neg_le_neg hk') (neg_nonpos.mpr (by positivity)) (by positivity)
      (by exact_mod_cast hj)
      (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)
  | add _ _ h k => exact h.add k
  | mono _ hab h => exact h.mono hab
  | congr _ hx _ h => exact h.congr hx

omit [BaseAPI] [RoughAPI] in
lemma fresco_sewn (h : Fresco b A X Y) : Sewn b A 0 .T .T 2 X Y := by
  change Fresco b (@A) (@X) (@Y) at h
  induction h with
  | smooth h => exact Sewn.smooth_tt h le_rfl
  | @piece _ _ _ _ j k _ _ _ _ _ _ _ hj hk hp hq hf hg he =>
    have ht := (Sewn.smooth_tt hp (by simp)).mul
      ((fused_sewn hf hg he).mul (Sewn.smooth_tt hq (by simp)))
    simp only [mul_assoc]
    exact ht.weaken (by linarith [(Nat.cast_nonneg (α:=ℝ) j), (Nat.cast_nonneg (α:=ℝ) k)]) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      exact le_of_eq (by ring))
  | add _ _ h k => exact h.add k
  | mono _ hab h => exact h.mono hab
  | congr _ hx hy h => exact h.congr hx hy

/-! ## Paired gap

Use not frame commutators but iterated commutators with a smoothed
spectral cutoff separating the regions. As a smooth operator of
order zero this cutoff works simultaneously on both lanes. Each
commutation lowers both smooth completions one order; overall the
gain is limited by the depth of the pairing.
-/

omit [BaseAPI]

variable {k : ℕ}

lemma paired_fallen (h : Paired b A m .F .T k X Y)
    (g : ∀ r : Bool, Smooth b A (m-k) (Y r)) :
    OMB b (full (m-k)) 1 X A := by
  have hs (r) : OMB b (full (m-k)) 1 (sidePower r 0 ⊚ X) A := by
    have hm : OMB (I := CIdx × J) b 1 1 (sidePower r 0) 1 :=
      RMB.of_mbd (.of_forall (mbd_sidePower ..))
    have q := hm.mul (g r).shift.omb_one
    simp only [one_mul] at q
    simpa only [Lane.wt_F, MatOp.mul_sub, sub_add_cancel] using
      (h.opposite r).on_side.shift.omb_one.add q
  simpa only [← MatOp.add_mul, sidePower_sum_zero, MatOp.one_mul] using
    (hs true).add (hs false)

/-- The scalar spectral test, used simultaneously on different fibers. -/
def paddle [Period] (f : ℝ → ℂ) : COp I I :=
  MatOp.diag fun i => f (lam i.1)

def Paddle (b : Budget) (S T : Hy (Set ℝ)) (g : Hy (ℝ → ℂ)) : Prop :=
  Ev (∀ x ∈ S, ∀ y ∈ T, g x - g y = 1) ∧
  ∀ (D : Type) [Fintype D] [DecidableEq D],
    Principal b 1 0 (paddle (I:=D) g) (fun _ ξ => g (rad ξ) • 1)

omit [RoughAPI] [SeamAPI] in
lemma exists_paddle [SymbolAPI] [SpectralAPI] (h : Ev (lamGap S T)) :
    ∃ g, Paddle b S T g := by
  unfold lamGap at h
  obtain ⟨r,hr⟩ := ev_exists.mp h
  obtain ⟨hr,hst⟩ := ev_and.mp hr
  replace hst := ev_or.mp hst
  obtain ⟨w,hw⟩ : ∃ w : ℂ, Ev (∀ x ∈ S, ∀ y ∈ T,
      w * (Real.smoothTransition (x/r-1) : ℂ) -
        w * (Real.smoothTransition (y/r-1) : ℂ) = 1) := by
    have lo {r x : ℝ} (hr : 1 ≤ r) (hx : x ≤ r) : Real.smoothTransition (x/r-1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (by linarith)).mpr hx))
    have hi {r x : ℝ} (hr : 1 ≤ r) (hx : 2*r ≤ x) : Real.smoothTransition (x/r-1) = 1 := by
      have e := (le_div_iff₀ (by linarith : 0 < r)).mpr hx
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rcases hst with hst|hst
    · refine ⟨-1, ?_⟩
      filter_upwards [hr,hst] with _ hr hst x hx y hy
      rw [lo hr (hst.1 hx), hi hr (hst.2 hy)]
      simp
    · refine ⟨1, ?_⟩
      filter_upwards [hr,hst] with _ hr hst x hx y hy
      rw [lo hr (hst.1 hy), hi hr (hst.2 hx)]
      simp
  let f : ℝ → ℂ := fun x => w * Real.smoothTransition (x-1)
  have df : ContDiff ℝ ∞ f := contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have cf (x : ℝ) (hx : 2 < x) : f x = w := by
    unfold f
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  refine ⟨fun x => f (x/r), hw, ?_⟩
  intro D _ _
  have hpr := principal_lam (I:=D) df ⟨w,2,cf⟩ 0 (hr.mono (fun hr => zero_lt_one.trans_le hr))
  simpa only [paddle, rad, Real.rpow_zero, one_smul] using hpr.mono_budget b.base_le

def paddleAd [Period] (f : ℝ → ℂ) (X : COp I J) :=
  paddle f ⊚ X - X ⊚ paddle f

variable {g₀ : Hy (ℝ → ℂ)}

omit [Fintype I] [Fintype J] [RoughAPI] [SeamAPI] in
lemma paddle_rect (hg : Paddle b S T g₀) (X : Hy (COp I J)) :
    Ev (rect S T (paddleAd g₀ X) = rect S T X) := by
  filter_upwards [hg.1] with _ hg
  refine MatOp.ext fun j i => ?_
  rw [rect_get, rect_get]
  split
  next hm =>
    unfold paddleAd paddle
    rw [MatOp.sub_get, MatOp.diag_mul_get, MatOp.mul_diag_get]
    linear_combination X.get j i * (hg _ hm.1 _ hm.2)
  rfl

omit [RoughAPI] [SeamAPI] in
lemma paddle_smooth [SymbolAPI] (hg : Paddle b S T g₀) (h : Smooth b A m X) :
    Smooth b A (m-1) (paddleAd g₀ X) := by
  classical
  have l := (hg.2 J).mul h.principal_extract
  have r := h.principal_extract.mul (hg.2 I)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_one,
    one_mul, zero_add, add_zero] at l r
  have p := l.sub r
  simp only [sub_self] at p
  exact p.lower Principal.zero.symbol

omit [RoughAPI] in
lemma paddle_paired (hg : Paddle b S T g₀)
    (h : Paired b A m .F .T k X Y) :
    Paired b A m .F .T k (paddleAd g₀ X) (fun r => paddleAd g₀ (Y r)) := by
  classical
  have l := (Paired.smooth_tt (hg.2 J).smooth le_rfl).mul h
  have r := h.mul (Paired.smooth_ff (hg.2 I).smooth)
  simp only [one_mul, zero_add] at l
  simp only [mul_one, add_zero] at r
  exact l.sub r

lemma paired_gap [SymbolAPI] [SpectralAPI] (h : Paired b A m .F .T k X Y)
    (hs : Ev (lamGap S T)) :
    OMB b (full (m-k)) 1 (rect S T X) A := by
  obtain ⟨f,hf⟩ := exists_paddle (b:=b) hs
  suffices h' : ∀ n : ℕ, ∃ (X' : Hy (COp I J)) (Y' : Hy (Bool → COp I J)),
      Paired b A m .F .T k X' Y' ∧ (∀ r : Bool, Smooth b A (m-n) (Y' r)) ∧
      Ev (rect S T X' = rect S T X) by
    obtain ⟨_, _, p, low, e⟩ := h' k
    exact (rect_omb (paired_fallen p low) S T).congr e
  intro n
  induction n with
  | zero => exact ⟨X,Y,h, fun r => by simpa using h.smooth r, .of_forall rfl⟩
  | succ n ih =>
    obtain ⟨X', Y', p, low, e⟩ := ih
    refine ⟨_, _, paddle_paired hf p, fun r => ?_, ?_⟩
    · rw [Nat.cast_succ, ← sub_sub]
      exact paddle_smooth hf (low r)
    · filter_upwards [paddle_rect hf X', e] with _ e₁ e₂
      exact e₁.trans e₂

end Annulus

/-!
# Annular sandwich estimates

For a paired operator with full source lane or for a fresco operator,
consider the sandwich P X R with P and R focused at a common scale.
If we have principal symbols of the smooth completions of X which
match at the wall, we can glue to get a (Lipschitz) Snap description
of the sandwich kernel.

We compare the sandwich kernel itself with the two smooth sandwiches,
gaining a negative power of the scale at outputs on the respective
sides. For paired we combine the two-lane opposite-side estimate
and a Swift sandwich through a sharp indicator: for the latter the
wall matching is key. For fresco we simply work piece by piece,
using any negative order on either side and taking advantage of
vanishing at the wall for the remaining case.
-/

namespace Annulus
open scoped Ultra.Auction

open Page (cyl)

variable [HPeriod] {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {b : Budget} {A B C p : Hy ℝ} {X X' : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
  {a : Hy (FSym I J)} {d : Hy (Bool → FSym I J)} {s : Bool}

/-- Swift on one output side (but regular globally). -/
structure SideBound (s : Bool) (b : Budget) (A p : Hy ℝ)
    (X : Hy (COp I J)) : Prop where
  reg : Ev (RegularKernel cyl X)
  bound (n : ℕ) {x : Hy ESU} (hs : Ev (onSide s x)) (y : Hy ESU) :
    ‖kernel cyl X x y‖ ≲[b] A * p ^ cyl.dim / (1 + p * cyl.cdist x y)^n

lemma SideBound.mono (h : SideBound s b A p X) (hab : A ≲[b] B) :
    SideBound s b B p X :=
  ⟨h.reg, fun n _ hs y => (h.bound n hs y).trans (by ugrow [hab])⟩

lemma SideBound.congr (h : SideBound s b A p X) (e : Ev (X = X')) :
    SideBound s b A p X' := by
  constructor
  · filter_upwards [e,h.reg] with _ e h
    rwa [← e]
  · intro n x hs y
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (h.bound n hs y)
    exact e.mono (fun e => by rw [e])

lemma SideBound.add (h : SideBound s b A p X) (k : SideBound s b A p X') :
    SideBound s b A p (X+X') := by
  constructor
  · filter_upwards [h.reg,k.reg] with _ h k
    exact h.add k
  · intro n x hs y
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
      ((h.bound n hs y).add (k.bound n hs y))
    refine .of_forall ?_
    intro
    rw [kernel_add]
    exact norm_add_le ..

lemma SideBound.of_swift (h : ∀ n, Swift cyl b A p n X) (s) : SideBound s b A p X :=
  ⟨(h 0).reg, fun n x _ y => (h n).bound x y⟩

lemma side_swift (h : ∀ s, SideBound s b A p X) (n) : Swift cyl b A p n X := by
  refine ⟨(h true).reg, fun x y => ?_⟩
  rcases ev_or.mp (.of_forall (le_or_gt 0 (ESU.z x))) with hs|hs
  · exact (h true).bound n hs y
  · exact (h false).bound n hs y

/-! ## Gluing -/

/-- Assemble a single symbol. Needs matching for a Lipschitz profile. -/
def meld (d : Bool → FSym I J) : FSym I J := fun x =>
  d (decide (0 ≤ ESU.z x)) x

omit [HPeriod] [Fintype I] [Fintype J] in
lemma meld_eq (d : Bool → FSym I J) {x} (hx : onSide s x) : meld d x = d s x := by
  have e : decide (0 ≤ ESU.z x) = s := by cases s <;> simpa [onSide] using hx
  rw [meld,e]

def Kiss (d : Bool → FSym I J) := ∀ x, ESU.z x = 0 → d true x = d false x

section
variable [SnapAPI]

lemma meld_profile {n : ℕ}
    (h : ∀ s : Bool, Profile cyl b A 1 n 1 (d s)) (hw : Ev (Kiss d)) :
    Profile cyl b A 1 n 1 (meld d) := by
  refine ((h true).glue (h false) (.of_forall le_rfl) hw (by omega)).congr (.of_forall ?_)
  intro
  funext x
  split
  · exact (meld_eq _ ‹_›).symm
  · exact (meld_eq _ (lt_of_not_ge ‹_›)).symm

lemma SideBound.of_snap (hp : Ev (1 ≤ p))
    (h : ∀ n, Snap cyl b A p 1 n 1 X a) (hz : Ev (∀ x, onSide s x → a x = 0)) :
    SideBound s b (A * (1/p)) p X := by
  refine ⟨(h 0).swift.reg, fun n x hs y => ?_⟩
  refine (h _).bound_at (.one hp) ?_ (.refl _) y
  refine Fleet.zero.congr ?_
  filter_upwards [hz,hs] with _ hz hs
  exact (hz _ hs).symm

/-- To glue two comparators into a Snap for X, it suffices that each
comparison is accurate at outputs on its side and symbols match at wall.
We subtract a quantization of the glued profile, after which each
comparison symbol vanishes on its whole side. -/
lemma meld_snap (hp : Ev (1 ≤ p))
    (h : ∀ (s : Bool) n, Snap cyl b A p 1 n 1 (Y s) (d s))
    (hw : Ev (Kiss d)) (g : ∀ s : Bool, SideBound s b (A/p) p (X-Y s)) (n : ℕ) :
    Snap cyl b A p 1 n 1 X (meld d) := by
  let Z : Hy (COp I J) := snapQuant cyl p (meld d)
  have hz (m) : Snap cyl b A p 1 m 1 Z (meld d) :=
    Snap.quant (meld_profile (fun s => (h s _).profile) hw) (.one hp)
  have hs (s : Bool) : SideBound s b (A * (1/p)) p (X-Z) := by
    have k : SideBound s b (A * (1/p)) p (Y s - Z) := by
      refine SideBound.of_snap (a:=d s - meld d) hp (fun m => ?_) (.of_forall ?_)
      · exact ((h s (m+5)).sub (hz _) (by omega)).lower hp (by omega)
      intro _ x hx
      rw [Pi.sub_apply, meld_eq _ hx, sub_self]
    exact (((g s).mono (by ugrow [])).add k).congr (.of_forall (sub_add_sub_cancel ..))
  have t := (Snap.of_swift_one (side_swift hs (n+5)) (.one hp)).add (hz _) (by omega)
  simp only [zero_add, sub_add_cancel] at t
  exact t.lower hp (by omega)

end

/-! ## Through a sharp multiplier -/

section
variable [KernelAPI] [SeamAPI]

omit [HPeriod] in
lemma through_side [Period] {X : COp I J} {R : COp K I}
    (hx : RegularKernel cyl X) (hr : RegularKernel cyl R) (s : Bool) (k : ℕ) :
    RegularKernel cyl (X ⊚ sidePower s k ⊚ R) ∧
      ∀ x y, kernel cyl (X ⊚ sidePower s k ⊚ R) x y =
        ∫ z, kernel cyl X x z * (sidePowerFn s k z • kernel cyl R z y) ∂cyl.waves.μ := by
  let f (z) : Matrix I I ℂ := scalarMat (sidePowerFn s k z)
  have hp : cyl.Per f := fun z => congrArg scalarMat (per_sidePowerFn s k z)
  let L : ℂ →L[ℂ] Matrix I I ℂ := LinearMap.toContinuousLinearMap scalarMat
  have hf : MemLp f ⊤ cyl.waves.μ := L.comp_memLp' (memLp_sidePowerFn ..)
  refine ⟨hx.sandwich hr hp hf, fun x y => (hx.kernel_sandwich hr hp hf x y).trans ?_⟩
  classical
  simp only [Matrix.mul_assoc, f, scalarMat_eq, Matrix.smul_mul, Matrix.one_mul]

variable {R : Hy (COp K I)}

omit [KernelAPI] [SeamAPI] in
lemma nonneg_cdist (x y : Hy ESU) : Ev (0 ≤ cyl.cdist x y) :=
  .of_forall (dist_nonneg.trans (le_max_right _ _))

/-- If the right kernel's value on the far side (weighted by the cut)
is bounded in terms of distance across, the factor on the left
absorbs the distance cost. -/
lemma through_bound (hp : Ev (1 ≤ p))
    (hx : ∀ n, Swift cyl b A p n X)
    (hr : Ev (RegularKernel cyl R)) (k : ℕ)
    (hg : ∀ (n : ℕ) (x z y : Hy ESU),
      Ev (onSide s x) → Ev (onSide (!s) z) →
      ‖sidePowerFn (!s) k z • kernel cyl R z y‖ ≲[b]
        (B * (1 + p * cyl.cdist x z)) *
          (p ^ cyl.dim / (1 + p * cyl.cdist z y)^n)) :
    SideBound s b (A*B) p (X ⊚ sidePower (!s) k ⊚ R) := by
  constructor
  · filter_upwards [(hx 0).reg,hr] with _ h g
    exact (through_side h g _ _).1
  intro n x hs y
  suffices ‖kernel cyl (X ⊚ sidePower (!s) k ⊚ R) x y‖ ≲[b]
      A * B * p ^ cyl.dim / (1 + p * cyl.cdist x y)^(n+5) by
    simp only [pow_add] at this
    ugrow [this,hp,nonneg_cdist x y]
  refine Single.b_congr (((hx 0).reg.and hr).mono
    (fun h => (through_side h.1 h.2 _ _).2 x y)) ?_
  refine cyl.tail_conv (hp.mono (lt_of_lt_of_le zero_lt_one)) (by omega) ?_
  intro z
  by_cases hz : Ev (onSide (!s) z)
  · refine (Single.b_mul ((hx (n+5+1)).bound _ _) (hg (n+5) x z y hs hz)).trans ?_
    simp only [pow_succ _ (n+5)]
    ugrow [hp, nonneg_cdist x z]
  exact Single.b_zero' ((ev_not.mpr hz).mono (fun h => by
    rw [sidePowerFn, ite_eq_right h, zero_smul, Matrix.mul_zero]))

omit [HPeriod] [KernelAPI] [SeamAPI] in
lemma z_le_across [Period] {x z : ESU} (hx : onSide s x) (hz : onSide (!s) z) :
    |ESU.z z| ≤ cyl.cdist x z := by
  calc
    _ ≤ |ESU.z x - ESU.z z| := by
      cases s
      · rw [abs_of_nonneg hz]
        exact (by change ESU.z x < 0 at hx; linarith :
          ESU.z z ≤ -(ESU.z x - ESU.z z)).trans (neg_le_abs _)
      · rw [abs_of_neg hz]
        exact (by change 0 ≤ ESU.z x at hx; linarith :
          -ESU.z z ≤ ESU.z x - ESU.z z).trans (le_abs_self _)
    _ ≤ dist x.2 z.2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact norm_le_pi_norm (x.2.val - z.2.val) 3
    _ ≤ _ := le_max_right _ _

omit [HPeriod] [KernelAPI] [SeamAPI] in
lemma side_succ_le [Period] {x z : ESU} (hx : onSide s x) (hz : onSide (!s) z) (k) :
    ‖sidePowerFn (!s) (k+1) z‖ ≤ cyl.cdist x z := by
  rw [sidePowerFn, ite_eq_left hz, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (sph.abs_le_one z.2 3))).trans (z_le_across hx hz)

lemma through_swift (hp : Ev (1 ≤ p)) (hx : ∀ n, Swift cyl b A p n X)
    (hr : ∀ n, Swift cyl b B p n R) (k : ℕ) :
    SideBound s b (A * (B / p ^ (min k 1))) p (X ⊚ sidePower (!s) k ⊚ R) := by
  refine through_bound hp hx (hr 0).reg k ?_
  intro n x z y hx hz
  simp only [norm_smul]
  have h := (hr n).bound z y
  cases k with
  | zero =>
    have hs : Ev (‖sidePowerFn (!s) 0 z‖ ≤ 1) := .of_forall (norm_sidePowerFn_le ..)
    simp only [Nat.zero_min, pow_zero]
    ugrow [hs,h,hp,nonneg_cdist x z]
  | succ k =>
    have hs : Ev (‖sidePowerFn (!s) (k+1) z‖ ≤ cyl.cdist x z) :=
      (hx.and hz).mono fun h => side_succ_le h.1 h.2 _
    simp only [show min (k+1) 1 = 1 by omega, pow_one]
    ugrow [hs,h,hp,nonneg_cdist x z]

variable [SnapAPI]
  {W : Hy (Bool → COp K I)} {w : Hy (Bool → FSym K I)}

lemma through_jump (hp : Ev (1 ≤ p)) (hx : ∀ n, Swift cyl b A p n X)
    (hr : ∀ (r : Bool) n, Snap cyl b B p 1 n 1 (W r) (w r)) (hw : Ev (Kiss w)) :
    SideBound s b (A * (B/p)) p (X ⊚ sidePower (!s) 0 ⊚ (W (!s) - W s)) := by
  have jump (n) := (hr (!s) (n+16)).sub (hr s (n+16)) (by omega)
  refine through_bound hp hx (jump 0).swift.reg 0 ?_
  intro n x z y hx hz
  have hc := nonneg_cdist x z
  -- Use the glued symbol to see the gain across.
  have prof := (meld_profile (fun r => (hr r (n+8)).profile) hw).sub (hr s _).profile
  have f : Fleet b (B/p * (1 + p * cyl.cdist x z)) (n+8) ((w (!s) - w s) z) := by
    -- reverse Lipschitz orientation to avoid symmetry
    refine ((prof.lip x z).neg.mono (by ugrow [hp,hc])).congr ?_
    filter_upwards [hx,hz] with _ hx hz
    simp only [Pi.sub_apply, meld_eq _ hx, meld_eq _ hz, sub_self, zero_sub, neg_neg]
  have t := (jump n).bound_at (.one hp) f (by ugrow [hp,hc]) y
  refine Single.b_congr (hz.mono fun h => ?_) (t.trans (by ugrow []))
  rw [sidePowerFn, ite_eq_left h, pow_zero, one_smul]

end

/-! ## Sandwich criterion -/

variable {m : ℝ} {P : Hy (COp J L)} {R : Hy (COp K I)}
  {u : Hy (FSym J L)} {v : Hy (FSym K I)}

section
variable [SnapAPI] [Glide.FocusTheory]

lemma sandwich_of_error
    (hd : ∀ s : Bool, Principal b A m (Y s) (d s))
    (hh : ∀ s : Bool, Ev (FrameHomog m (d s)))
    (hw : Ev (∀ x, ESU.z x = 0 → ∀ ξ, ξ ≠ 0 → d true x ξ = d false x ξ))
    (hl : Focus b B p P u) (hr : Focus b C p R v)
    (hp : Ev (1 ≤ p)) (n : ℕ)
    (err : ∀ w : Hy (Bool → FSym K J),
      (∀ (s : Bool) n, Snap cyl b (A*C*p^m) p 1 n 1 (Y s ⊚ R) (w s)) →
      Ev (Kiss w) →
      ∀ s : Bool, SideBound s b (B*A*C*p^m/p) p (P ⊚ (X - Y s) ⊚ R)) :
    Snap cyl b (B*A*C*p^m) p 1 n 1 (P ⊚ X ⊚ R)
      (expand p fun x ξ => u x ξ * d (decide (0 ≤ ESU.z x)) x ξ * v x ξ) := by
  let w : Hy (Bool → FSym K J) := fun s => expand p fun x ξ => d s x ξ * v x ξ
  have match_w : Ev (Kiss w) := by
    obtain ⟨_,_,hv⟩ := hr.supp
    filter_upwards [hw,hv,hp] with _ hw hv hp x hx
    funext ξ
    simp only [w, expand]
    by_cases he : p • ξ = 0
    · have z : v x 0 = 0 := by
        by_contra ne
        have g := (hv x 0 ne).1
        rw [rad_zero, mul_zero] at g
        linarith
      rw [he, z, Matrix.mul_zero, Matrix.mul_zero]
    rw [hw x hx _ he]
  let ws : Hy (Bool → FSym K L) := fun s x ξ => expand p u x ξ * w s x ξ
  have match_ws : Ev (Kiss ws) := match_w.mono fun e x hx =>
    funext fun ξ => congrArg (expand p u x ξ * ·) (congrFun (e x hx) ξ)
  have hf (s : Bool) := (hd s).mul_focus (hh s) hr hp
  have g := err w (fun s _ => (hf s).snap hp ..) match_w
  refine (meld_snap (Y:=fun s => P ⊚ Y s ⊚ R) hp (fun s n => ?_) match_ws
    (fun s => ?_) n).congr (.of_forall rfl) (.of_forall ?_)
  · exact ((hl.mul (hf s) hp).snap hp n 1).mono (by ugrow [])
  · exact (g s).congr (.of_forall (by intro; rw [MatOp.sub_mul, MatOp.mul_sub]))
  · exact funext fun x => funext fun ξ => (Matrix.mul_assoc ..).symm

end

/-! ## Paired

On each side, the remainder in X R beyond the corresponding
completion Y R gains one order. Because R zooms, this remainder
contributes a smaller Swift after applying P. That leaves a jump
term through the opposite-side multiplier, treated by `through_jump`.
-/

variable [SnapAPI] [KernelAPI] [SeamAPI] [RoughAPI] [BaseAPI]

omit [SnapAPI] [KernelAPI] [SeamAPI] [RoughAPI] [BaseAPI] in
lemma focus_zoom (h : Focus b A p X a) : ZoomSmooth b A p X :=
  fun m => (h.zoom m).smooth

lemma paired_error {k : ℕ} (h : Paired b A m .F .T k X Y) (hk : 1 ≤ k)
    (hl : ZoomSmooth b B p P) (hr : ZoomSmooth b C p R) (hp : Ev (1 ≤ p))
    (w : Hy (Bool → FSym K J))
    (hg : ∀ (s : Bool) n, Snap cyl b (A*C*p^m) p 1 n 1 (Y s ⊚ R) (w s))
    (hw : Ev (Kiss w)) (s : Bool) :
    SideBound s b (B * A * C * p^m / p) p (P ⊚ (X - Y s) ⊚ R) := by
  have hs (r : Bool) : Spray b (A*C*p^m/p) p .F .T
      (sidePower r 0 ⊚ (X ⊚ R - Y r ⊚ R)) := by
    intro m'
    have u := ((h.depth hk).mul (Paired.smooth_ff (hr (m'+1-m)))).opposite r
    rw [show m + (m'+1-m) - (↑(1:ℕ):ℝ) = m' by push_cast; ring] at u
    exact u.on_side.mono (by aprice [hp])
  have term (r) := SideBound.of_swift (swift_meet (spray hl) (hs r) hp) s
  have jump := through_jump (s:=s) hp (zoom_swift hl hp) hg hw
  refine (((term s).add ((term (!s)).add jump)).mono (by ugrow [])).congr (.of_forall ?_)
  intro
  have e : sidePower s 0 + sidePower (!s) 0 = (1 : COp J J) := by
    cases s
    · rw [add_comm]; exact sidePower_sum_zero
    exact sidePower_sum_zero
  rw [← MatOp.mul_add, ← MatOp.mul_add, ← MatOp.mul_add, sub_add_sub_cancel,
    ← MatOp.add_mul, e, MatOp.one_mul, MatOp.sub_mul]

/-! ## Fresco

Here we don't have a full source lane on which to profit from a gain in
order of an error. Instead write a comparison error as a sum through
cut wall powers, and estimate directly on kernels.
-/

omit [SnapAPI]

lemma fresco_error (h : Fresco b A X Y)
    (hl : ZoomSmooth b B p P) (hr : ZoomSmooth b C p R) (hp : Ev (1 ≤ p)) (s : Bool) :
    SideBound s b (B*A*C/p) p (P ⊚ (X - Y s) ⊚ R) := by
  change Fresco b (@A) (@X) (@Y) at h
  induction h with
  | smooth _ =>
    simp only [sub_self, MatOp.zero_mul, MatOp.mul_zero]
    exact SideBound.of_swift (fun _ => Swift.zero) s
  | add _ _ h k =>
    refine (h.add k).congr (.of_forall ?_)
    intro
    dsimp only
    rw [Pi.add_apply, add_sub_add_comm, MatOp.add_mul, MatOp.mul_add]
  | congr _ hx hy h =>
    refine h.congr ?_
    filter_upwards [hx,hy] with _ hx hy using by rw [hx,hy]
  | mono _ hab h => exact h.mono (by ugrow [hab])
  | @piece M N _ _ j k f _ D E F L' Q _ _ hl' hq _ hg he =>
    obtain ⟨G,hG,e⟩ := fused_eq hg he s
    have t₁ : ZoomSmooth b (B*D/p^j) p (P ⊚ L') := by
      intro m
      exact ((hl (m+j)).mul hl').adjust (by aprice [hp]) (by linarith)
    have t₂ : ZoomSmooth b (E*F*C/p^k) p (matrixOp G ⊚ Q ⊚ R) := by
      intro m
      exact (hG.smooth_matrixOp.mul (hq.mul (hr (m+k)))).adjust (by aprice [hp]) (by linarith)
    have t := through_swift (s:=s) hp (zoom_swift t₁ hp) (zoom_swift t₂ hp) (2-j-k)
    have hk : 1 ≤ j + k + min (2-j-k) 1 := by omega
    refine (t.mono (by aprice [hp,hk])).congr ?_
    filter_upwards [e, (hl 0).shift.l2.maps, (hr 0).shift.l2.maps,
        (hl'.order (n:=0) (by simp)).shift.l2.maps, (hq.order (n:=0) (by simp)).shift.l2.maps,
        hG.smooth_matrixOp.shift.l2.maps] with _ e p r l q g
    have t := (mbd_sidePower (I:=M) (!s) (2-j-k)).maps
    unfold fused at e
    rw [← MatOp.mul_sub, ← MatOp.sub_mul, e, add_sub_cancel_left,
      l.mul_assoc ((t.mul g).mul q) r, (t.mul g).mul_assoc q r,
      t.mul_assoc g (q.mul r), p.mul_assoc l (t.mul (g.mul (q.mul r)))]

end Annulus

/-! ## Assemble GlideAPI -/

open Annulus

theorem paired_theory [SymbolAPI] [BaseAPI] [RoughAPI] [SnapAPI] [KernelAPI]
    [SpectralAPI] [SeamAPI] [Glide.FocusTheory] :
    Glide.PairedTheory where
  gap h := paired_gap h
  snap h hk hd hh hw hl hr hp n :=
    sandwich_of_error hd hh hw hl hr hp n (paired_error h hk (focus_zoom hl) (focus_zoom hr) hp)

theorem fresco_theory [BaseAPI] [RoughAPI] [SnapAPI] [KernelAPI] [SeamAPI] [Glide.FocusTheory] :
    Glide.FrescoTheory where
  omb h := (fresco_sewn h).rough.shift.l2
  omb_one h := (fresco_bands h).one
  omb_neg_one h := (fresco_bands h).neg
  gap h := (fresco_bands h).gap
  sewn := fresco_sewn
  snap h hd hh hw hl hr hp n := by
    rename_i X _ _ _ _ _ _
    have g := sandwich_of_error (X:=X) hd hh hw hl hr hp n
    simp only [Real.rpow_zero, mul_one] at g
    exact g (fun _ _ _ => fresco_error h (focus_zoom hl) (focus_zoom hr) hp)

/-- Annular consequences of the two-lane calculus. -/
theorem makeGlide [SymbolAPI] [RoughAPI] [BaseAPI] [KernelAPI] [GlobalAlg] [SnapAPI]
    [SpectralAPI] [JointAPI] [SeamAPI] :
    GlideAPI := by
  let := zoom_theory
  let := focus_theory
  exact ⟨zoom_theory, focus_theory, spatial_theory, fresco_theory, paired_theory⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeGlide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
