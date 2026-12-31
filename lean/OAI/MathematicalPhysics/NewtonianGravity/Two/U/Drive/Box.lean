module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Certificate
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Locating exact Hénon tangencies

An elementary sup-box contraction for systems of sequences, applied
to solve simultaneously for the orbit, tangent and parameter. We use
the trial hypotheses of `Sample.Checked`. Also obtain perturbed half-tails
when varying the central position. Diagonal dominance estimates for
half-orbits and their variations; finite Wronskian estimate justifying
the rank test.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

open Filter
open scoped Topology

variable {ι : Type*}

/-- Uniform closeness. -/
def Close (x y : ι → ℝ) (d : ℝ) : Prop := ∀ i, |x i - y i| ≤ d

/-- Elementary contraction lemma with uniform estimates on a closed box. -/
theorem box_fixed {c : ℝ} (hc : 0 ≤ c) (h1 : c < 1) {x : ι → ℝ}
    (F : (ι → ℝ) → (ι → ℝ)) (K : ι → Set ℝ) (D : ℝ)
    (hK : ∀ i, IsClosed (K i)) (hx : ∀ i, x i ∈ K i)
    (hd : ∀ y, (∀ i, y i ∈ K i) → Close y x D)
    (hm : ∀ y, (∀ i, y i ∈ K i) → ∀ i, F y i ∈ K i)
    (hl : ∀ y z d, (∀ i, y i ∈ K i) → (∀ i, z i ∈ K i) → Close y z d →
      Close (F y) (F z) (c*d)) :
    ∃ y, (∀ i, y i ∈ K i) ∧ F y = y := by
  let u (n : ℕ) := F^[n] x
  have step (n) : u (n+1) = F (u n) := Function.iterate_succ_apply' ..
  have mem (n) : ∀ i, u n i ∈ K i := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [step]; exact hm _ ih
  have bound (n) : ∀ m ≥ n, Close (u m) (u n) (c ^ n * D) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact fun m _ => hd _ (mem m)
    | succ n ih =>
      rintro (_|m) h
      · exact (Nat.not_succ_le_zero _ h).elim
      rw [step, step, pow_succ', mul_assoc]
      exact hl _ _ _ (mem m) (mem n) (ih m (Nat.le_of_succ_le_succ h))
  have ct : Tendsto (fun n : ℕ => c ^ n * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc h1).mul_const D
  have ex (i) : ∃ y, Tendsto (fun n => u n i) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (ct.eventually (gt_mem_nhds hε)).exists
    exact ⟨n, fun m h => (Real.dist_eq ..).trans_lt ((bound n m h i).trans_lt hn)⟩
  choose y hy using ex
  have ymem (i) := (hK i).mem_of_tendsto (hy i) (Eventually.of_forall fun n => mem n i)
  have close (n) : Close y (u n) (c ^ n * D) := fun i =>
    le_of_tendsto ((hy i).sub_const _).abs
      ((eventually_ge_atTop n).mono fun m h => bound n m h i)
  refine ⟨y, ymem, funext fun i => sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  have fc (n) : |F y i - u (n+1) i| ≤ c ^ (n+1) * D := by
    rw [step, pow_succ', mul_assoc]
    exact hl _ _ _ ymem (mem n) (close n) i
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub ((hy i).comp (tendsto_add_atTop_nat 1))).abs
    (ct.comp (tendsto_add_atTop_nat 1)) fc

theorem abs_le_of_mul {x a A B : ℝ} (h : 0 < A) (ha : A ≤ |a|)
    (hw : |a * x| ≤ A * B) : |x| ≤ B :=
  (mul_le_mul_iff_right₀ h).mp
    (((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (abs_mul ..).symm).trans hw)

private theorem corrected {a r s x y d : ℝ} (ha : 4.5 ≤ |a|)
    (h : |r - s - a * (x-y)| ≤ 4.4*d) (hd : 0 ≤ d) :
    |(x - r/a) - (y - s/a)| ≤ 0.98*d := by
  have hp : (0:ℝ) < 4.5 := by norm_num
  have hn := abs_pos.mp (hp.trans_le ha)
  refine abs_le_of_mul hp ha ?_
  rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn,
    show a*x - r - (a*y - s) = -(r - s - a*(x-y)) by ring, abs_neg, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hd)

private theorem initial {a r x : ℝ} (ha : 4.5 ≤ |a|) (h : |r| ≤ 1e-12) :
    |(x - r/a) - x| ≤ 1e-12 := by
  rw [sub_sub_cancel_left, abs_neg, abs_div]
  exact (div_le_self (abs_nonneg _) ((by norm_num : (1:ℝ) ≤ 4.5).trans ha)).trans h

theorem abtri {a b c A B : ℝ} (h : |a-b| ≤ A) (h' : |b-c| ≤ B) : |a-c| ≤ A+B :=
  sub_add_sub_cancel a b c ▸ abadd h h'

/-- Repair a small residual if the operator in the error box differs
from its diagonal by a suitably Lipschitz operator. -/
private theorem repair (x : ι → ℝ) (R : (ι → ℝ) → (ι → ℝ)) (a : ι → ℝ)
    (ha : ∀ i, 4.5 ≤ |a i|)
    (hr : ∀ i, |R x i| ≤ 1e-12)
    (hl : ∀ y z d, Close y x 1e-9 → Close z x 1e-9 → Close y z d →
      ∀ i, |R y i - R z i - a i * (y i - z i)| ≤ 4.4*d) :
    ∃ y, Close y x 1e-9 ∧ ∀ i, R y i = 0 := by
  let F (y) (i) := y i - R y i / a i
  have fl {y z d} (hy : Close y x 1e-9) (hz : Close z x 1e-9) (h : Close y z d) :
      Close (F y) (F z) (0.98*d) :=
    fun i => corrected (ha i) (hl y z d hy hz h i) ((abs_nonneg _).trans (h i))
  have hx : Close x x 1e-9 := by intro i; rw [sub_self, abs_zero]; norm_num
  have fm y (hy : Close y x 1e-9) : Close (F y) x 1e-9 := fun i =>
    (abtri (fl hy hx hy i) (initial (ha i) (hr i))).trans (by norm_num)
  obtain ⟨y, hy, he⟩ := box_fixed (c := 0.98) (x := x) (by norm_num) (by norm_num) F
    (fun i => {t | |t - x i| ≤ 1e-9}) 1e-9
    (fun _ => isClosed_le (continuous_id'.sub continuous_const).abs continuous_const)
    hx (fun _ h => h) fm (fun _ _ _ => fl)
  refine ⟨y, hy, fun i => ?_⟩
  have hn := abs_pos.mp (lt_of_lt_of_le (by norm_num) (ha i))
  exact (div_eq_zero_iff.mp (sub_eq_self.mp (congrFun he i))).resolve_right hn

private theorem x_row {a x y b c e f A B d : ℝ}
    (hx : |x-a| ≤ 1e-9) (hy : |y-a| ≤ 1e-9)
    (hz : |x-y| ≤ d) (hp : |b-c| ≤ d) (hn : |e-f| ≤ d) (hA : |A-B| ≤ 2.36*d) :
    |(x^2+b+e-A) - (y^2+c+f-B) - 2*a*(x-y)| ≤ 4.4*d := by
  rw [show (x^2+b+e-A) - (y^2+c+f-B) - 2*a*(x-y) =
      (x-a + (y-a)) * (x-y) + ((b-c)+(e-f)) - (A-B) by ring]
  exact (absub (abadd (abmul (abadd hx hy) hz) (abadd hp hn)) hA).trans
    (by linarith only [(abs_nonneg _).trans hz])

private theorem v_row {a x y v w b c e f d : ℝ}
    (hx : |x-a| ≤ 1e-9) (hw : |w| ≤ 0.18)
    (hz : |x-y| ≤ d) (hv : |v-w| ≤ d) (hp : |b-c| ≤ d) (hn : |e-f| ≤ d) :
    |(2*x*v+b+e) - (2*y*w+c+f) - 2*a*(v-w)| ≤ 4.4*d := by
  rw [show (2*x*v+b+e) - (2*y*w+c+f) - 2*a*(v-w) =
      2*((x-a)*(v-w) + w*(x-y)) + ((b-c)+(e-f)) by ring]
  exact (abadd (abmul abs_two.le (abadd (abmul hx hv) (abmul hw hz))) (abadd hp hn)).trans
    (by linarith only [(abs_nonneg _).trans hz])

private theorem twice_low {a : ℝ} (ha : 2.25 ≤ |a|) : 4.5 ≤ |2*a| := by
  rw [abs_mul, abs_two]
  exact (show (4.5:ℝ) = 2*2.25 by norm_num).trans_le
    (mul_le_mul_of_nonneg_left ha zero_le_two)

namespace Sample

/-- Approximate noncentral data (controls the central data too). -/
structure Approx (X Y : Sample) (d : ℝ) : Prop where
  xs (b j) : |X.x b (j+1) - Y.x b (j+1)| ≤ d
  vs (b j) : |X.v b (j+1) - Y.v b (j+1)| ≤ d

/-- A solution close to checked data. -/
structure Certified (X : Sample) (asym : Bool) (trial : Sample) : Prop where
  solves : X.Solves
  checked : trial.Checked asym
  approx : X.Approx trial 1e-9

variable {X Y T : Sample} {d : ℝ} {asym : Bool}

private theorem average {x y : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) :
    |(-0.5) * (x + y)| ≤ d := by
  have u : |(-0.5:ℝ)| ≤ 0.5 := by norm_num
  exact (abmul u (abadd hx hy)).trans_eq (by ring)

theorem Approx.q (h : X.Approx Y d) : |X.q - Y.q| ≤ d := by
  rw [Sample.q, Sample.q, ← mul_sub, add_sub_add_comm]
  exact average (h.vs false 0) (h.vs true 0)

theorem Approx.x (h : X.Approx Y d) (b) (j) : |X.x b j - Y.x b j| ≤ d := by
  cases j
  · exact h.q
  · exact h.xs ..

theorem Approx.v (h : X.Approx Y d) (b) (j) : |X.v b j - Y.v b j| ≤ d := by
  cases j
  · rw [v_zero, v_zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans h.q
  · exact h.vs ..

private theorem in_box_v (ht : T.Checked asym) (h : X.Approx T 1e-9) (b j) :
    |X.v b (j+1)| ≤ 0.18 :=
  (abnext (h.vs b j) (ht.v_hi b j)).trans (by norm_num)

private theorem in_box_q (ht : T.Checked asym) (h : X.Approx T 1e-9) : |X.q| ≤ 0.18 :=
  average (in_box_v ht h false 0) (in_box_v ht h true 0)

private theorem Approx_A (h : X.Approx Y d) (hx : |X.q| ≤ 0.18) (hy : |Y.q| ≤ 0.18) :
    |X.A - Y.A| ≤ 2.36*d := by
  rw [A, A, add_sub_add_comm, add_sub_add_comm, sq_sub_sq]
  exact (abadd (abadd (abmul (abadd hx hy) h.q) (h.x false 1)) (h.x true 1)).trans_eq (by ring)

private abbrev Index := Bool × Bool × ℕ

private def data (X : Sample) : Index → ℝ
  | (false, b, j) => X.xs b j
  | (true, b, j) => X.vs b j

private def parse (f : Index → ℝ) : Sample where
  xs b j := f (false, b, j)
  vs b j := f (true, b, j)

private theorem read_error {f g : Index → ℝ} (h : Close f g d) :
    (parse f).Approx (parse g) d :=
  ⟨fun b j => h (false, b, j), fun b j => h (true, b, j)⟩

private def residual (f : Index → ℝ) : Index → ℝ
  | (false, b, j) => (parse f).resX b j
  | (true, b, j) => (parse f).resV b j

theorem Checked.certify (ht : T.Checked asym) : ∃ X : Sample, X.Certified asym T := by
  let a (i : Index) := 2 * T.x i.2.1 (i.2.2 + 1)
  have ha i : 4.5 ≤ |a i| :=
    twice_low ((show (2.25:ℝ) ≤ 2.28 by norm_num).trans (ht.x_lo _ _))
  have hr (i) : |residual (data T) i| ≤ 1e-12 := by
    rcases i with ⟨_|_, b, j⟩
    · exact ht.resX b j
    · exact ht.resV b j
  refine Exists.elim (repair (data T) residual a ha hr ?_) fun f hf =>
    ⟨parse f, fun b j => ⟨hf.2 (false, b, j), hf.2 (true, b, j)⟩, ht, read_error hf.1⟩
  intro f g d hf hg hfg i
  have hx : (parse f).Approx T _ := read_error hf
  have hy : (parse g).Approx T _ := read_error hg
  have h := read_error hfg
  rcases i with ⟨_|_, b, j⟩
  · exact x_row (hx.xs b j) (hy.xs b j) (h.xs b j) (h.x b j) (h.x b (j+2))
      (Approx_A h (in_box_q ht hx) (in_box_q ht hy))
  · exact v_row (hx.xs b j) (in_box_v ht hy b j) (h.xs b j) (h.vs b j)
      (h.v b j) (h.v b (j+2))

theorem Checked.q_hi (ht : T.Checked asym) : |T.q| ≤ 0.18 :=
  (average (ht.v_hi false 0) (ht.v_hi true 0)).trans (by norm_num)

theorem Checked.x_bound (ht : T.Checked asym) (b j) : |T.x b j| ≤ 4 := by
  cases j
  · exact ht.q_hi.trans (by norm_num)
  · exact (ht.x_hi ..).trans (by norm_num)

namespace Certified

variable (h : X.Certified asym T)
include h

theorem q_hi : |X.q| ≤ 0.18 := in_box_q h.checked h.approx

private theorem Aclose : |X.A - T.A| ≤ 2.36 * 1e-9 :=
  Approx_A h.approx h.q_hi h.checked.q_hi

theorem A_lo : 5.5 ≤ X.A := by
  linarith only [h.checked.A_lo, (abs_le.mp h.Aclose).1]

theorem A_hi : X.A ≤ 5.9 := by
  linarith only [h.checked.A_hi, (abs_le.mp h.Aclose).2]

theorem x_lo (b j) : 2.25 ≤ |X.x b (j+1)| := by
  have w := (abs_sub_abs_le_abs_sub ..).trans (absymm (h.approx.xs b j))
  linarith only [w, h.checked.x_lo b j]

theorem x_bound (b j) : |X.x b j| ≤ 4 := by
  cases j
  · exact h.q_hi.trans (by norm_num)
  · exact (abnext (h.approx.xs ..) (h.checked.x_hi ..)).trans (by norm_num)

theorem v_hi (b j) : |X.v b (j+1)| ≤ 0.18 := in_box_v h.checked h.approx b j

theorem v_bound (b j) : |X.v b j| ≤ 1 := by
  cases j
  · exact abs_one.le
  · exact (h.v_hi ..).trans (by norm_num)

theorem tail (b j) (hj : 5 ≤ j) : X.x b (j+1) ≤ -2.25 := by
  linarith only [h.checked.tail b j hj, (abs_le.mp (h.approx.xs b j)).2]

theorem sign (b) : X.v b 5 < 0 := by
  linarith only [h.checked.sign b, (abs_le.mp (h.approx.v b 5)).2]

end Certified
end Sample

/-! ### Diagonal dominance -/

/-- Bounded sequence. -/
def Bounded (x : ℕ → ℝ) : Prop := ∃ K, ∀ j, |x j| ≤ K

section

variable {x y a : ℕ → ℝ}

theorem Bounded.comp (hx : Bounded x) (f : ℕ → ℕ) : Bounded (fun j => x (f j)) := by
  obtain ⟨K, h⟩ := hx
  exact ⟨K, fun _ => h _⟩

theorem Bounded.abs (hx : Bounded x) : Bounded (fun j => |x j|) := by
  simpa only [Bounded, abs_abs] using hx

theorem Bounded.sub (hx : Bounded x) (hy : Bounded y) : Bounded (fun j => x j - y j) := by
  obtain ⟨A, ha⟩ := hx
  obtain ⟨B, hb⟩ := hy
  exact ⟨A+B, fun _ => absub (ha _) (hb _)⟩

theorem bounded_const (c : ℝ) : Bounded (fun _ => c) := ⟨|c|, fun _ => le_rfl⟩

theorem Bounded.maximum {K : ℝ} (hx : Bounded x) (h0 : x 0 ≤ K)
    (h : ∀ j, K < x (j+1) → 4*x (j+1) ≤ x j + x (j+2) + 2*K) (i) :
    x i ≤ K := by
  by_contra! hi
  obtain ⟨A, ha⟩ := hx
  have hb : BddAbove (Set.range x) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact le_of_abs_le (ha j)
  let s := ⨆ j, x j
  have bound j : x j ≤ s := le_ciSup hb j
  have ks : K < s := hi.trans_le (bound i)
  have ku : K < (K+s)/2 := by linarith only [ks]
  have su : s ≤ (K+s)/2 := by
    refine ciSup_le ?_
    rintro (_|j)
    · exact h0.trans ku.le
    rcases le_or_gt (x (j+1)) K with w|w
    · exact w.trans ku.le
    linarith only [h j w, bound j, bound (j+2)]
  exact (by linarith only [su, ks])

def row (a x : ℕ → ℝ) (j : ℕ) : ℝ :=
  a j * x (j+1) + x j + x (j+2)

def Strong (a : ℕ → ℝ) : Prop := ∀ j, 4 ≤ |a j|

private theorem local_bound {x y z c B : ℝ}
    (hc : 4 ≤ |c|) (h : |c*y + x + z| ≤ B) : 4*|y| ≤ |x| + |z| + B := by
  rw [add_assoc] at h
  calc
    _ ≤ |c| * |y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = |(c*y + (x+z)) - (x+z)| := by rw [add_sub_cancel_right, abs_mul]
    _ ≤ B + (|x| + |z|) := absub h (abs_add_le ..)
    _ = _ := add_comm _ _

theorem jacobi_bound {K : ℝ} (hx : Bounded x) (ha : Strong a)
    (h0 : |x 0| ≤ K) (h : ∀ j, |row a x j| ≤ 2*K) : ∀ j, |x j| ≤ K :=
  hx.abs.maximum h0 (fun j _ => local_bound (ha j) (h j))

/-- Bounded solution of a diagonally dominant homogeneous recurrence. -/
structure Jacobi (a x : ℕ → ℝ) : Prop where
  bound : Bounded x
  strong : Strong a
  eqn (j : ℕ) : row a x j = 0

theorem Jacobi.shift (h : Jacobi a x) (k) :
    Jacobi (fun j => a (k+j)) (fun j => x (k+j)) :=
  ⟨h.bound.comp _, fun _ => h.strong _, fun j => h.eqn (k+j)⟩

theorem Jacobi.le (h : Jacobi a x) : ∀ j, |x j| ≤ |x 0| :=
  jacobi_bound h.bound h.strong le_rfl fun j => by
    rw [h.eqn, abs_zero]
    exact mul_nonneg zero_le_two (abs_nonneg _)

theorem Jacobi.decay (h : Jacobi a x) (k) :
    |x k| ≤ (1/2) ^ k * |x 0| := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have w : 4*|x (k+1)| ≤ |x k| + |x (k+2)| + 0 :=
      local_bound (h.strong k) (abs_nonpos_iff.mpr (h.eqn k))
    have z : |x (k+2)| ≤ |x k| := (h.shift k).le 2
    rw [pow_succ', mul_assoc]
    linarith only [w, z, ih]

theorem nonpos_recurrence (hx : Bounded x) (h0 : x 0 ≤ 0)
    (ha : ∀ j, 0 < x (j+1) → a j ≤ -4)
    (h : ∀ j, row a x j = 0) : ∀ j, x j ≤ 0 := by
  apply hx.maximum h0
  intro j w
  have u := h j
  unfold row at u
  linarith only [mul_le_mul_of_nonneg_right (ha j w) w.le, u]

theorem row_inj (hx : Bounded x) (hy : Bounded y) (ha : Strong a)
    (h0 : x 0 = y 0) (h : ∀ j, row a x j = row a y j) : x = y := by
  have w : Jacobi a (fun j => x j - y j) := by
    refine ⟨hx.sub hy, ha, fun j => ?_⟩
    unfold row
    have u := h j
    unfold row at u
    linear_combination u
  funext j
  have v := w.le j
  rw [h0, sub_self, abs_zero] at v
  exact sub_eq_zero.mp (abs_nonpos_iff.mp v)

end

/-! ### Half-orbits -/

def residual (A : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x (j+1) ^ 2 + x j + x (j+2) - A

/-- A bounded half-orbit solving the Hénon equation away from site zero. -/
structure Trail (A q : ℝ) (x : ℕ → ℝ) : Prop where
  center : x 0 = q
  bound : Bounded x
  solves (j : ℕ) : residual A x j = 0

def secant (x y : ℕ → ℝ) (j : ℕ) : ℝ := x (j+1) + y (j+1)

def diagonal (x : ℕ → ℝ) (j : ℕ) : ℝ := 2 * x (j+1)

def start (q : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => q
  | j+1 => u j

theorem Close.start {x y : ℕ → ℝ} {d : ℝ} (h : Close x y d) (q : ℝ) :
    Close (start q x) (start q y) d := by
  rintro (_ | j)
  · rw [Drive.start, Drive.start, sub_self, abs_zero]
    exact (abs_nonneg _).trans (h 0)
  · exact h j

theorem secant_low {a b : ℝ} (hb : 2.25 ≤ |b|) (h : |a - b| ≤ 0.5) :
    4 ≤ |a+b| := by
  have w : |2*b| - |a+b| ≤ 0.5 :=
    (abs_sub_abs_le_abs_sub ..).trans (by rw [show 2*b - (a+b) = b-a by ring]; exact absymm h)
  linarith only [w, twice_low hb]

namespace Trail

variable {A p q : ℝ} {x y : ℕ → ℝ}

theorem shift (hx : Trail A p x) (k : ℕ) : Trail A (x k) (fun j => x (k+j)) :=
  ⟨rfl, hx.bound.comp _, fun j => hx.solves (k+j)⟩

theorem row_sub (hx : Trail A p x) (hy : Trail A q y) (j : ℕ) :
    row (secant x y) (fun i => x i - y i) j = 0 := by
  have u := hx.solves j
  have v := hy.solves j
  unfold residual at u v
  unfold row secant
  linear_combination u - v

theorem jacobi (hx : Trail A p x) (hy : Trail A q y) (ha : Strong (secant x y)) :
    Jacobi (secant x y) (fun i => x i - y i) :=
  ⟨hx.bound.sub hy.bound, ha, hx.row_sub hy⟩

theorem close (hx : Trail A p x) (hy : Trail A q y) (ha : Strong (secant x y)) :
    Close x y |p - q| := by
  rw [← hx.center, ← hy.center]
  exact (hx.jacobi hy ha).le

theorem eq (hx : Trail A p x) (hy : Trail A p y) (ha : Strong (secant x y)) :
    x = y := by
  funext j
  have h := hx.close hy ha j
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- A half-orbit uniformly away from zero (from site 1 on)
can also be solved for small changes of its starting position. -/
theorem perturb (hx : Trail A p x) (hl : ∀ j, 2.25 ≤ |x (j+1)|) :
    ∀ᶠ q in 𝓝 p, ∃ y, Trail A q y ∧ Close y x |q - p| := by
  have ev : ∀ᶠ q in 𝓝 p, |q - p| ≤ 1e-12 :=
    (Metric.eventually_nhds_iff.mpr
      ⟨1e-12, by norm_num, fun _ h => ((Real.dist_eq ..).symm.trans_lt h).le⟩)
  filter_upwards [ev] with q hq

  let x₀ j := x (j+1)
  let R u := residual A (start q u)
  have ha j : 4.5 ≤ |diagonal x j| := twice_low (hl j)
  have hr : ∀ j, |R x₀ j| ≤ 1e-12 := by
    rintro (_ | j)
    · suffices e : R x₀ 0 = q - p by rw [e]; exact hq
      have h := hx.solves 0
      unfold residual at h
      rw [hx.center] at h
      change x _ ^ 2 + q + x _ - A = q - p
      linear_combination h
    · change |residual A x (j+1)| ≤ _
      rw [hx.solves, abs_zero]
      norm_num
  refine Exists.elim (repair x₀ R (diagonal x) ha hr ?_) ?_
  · intro u v d hu hv h j
    have w : |A - A| ≤ 2.36*d := by
      rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (h j))
    exact x_row (hu j) (hv j) (h j) (h.start q j) (h (j+1)) w
  · rintro u ⟨hu, he⟩
    obtain ⟨B, hb⟩ := hx.bound
    have bd : Bounded (start q u) := by
      refine ⟨max |q| (1e-9+B), ?_⟩
      rintro (_ | j)
      · exact le_max_left ..
      · exact le_max_of_le_right (abnext (hu j) (hb (j+1)))
    have hy : Trail A q (start q u) := ⟨rfl, bd, he⟩
    exact ⟨_, hy, hy.close hx (fun j => secant_low (hl j) ((hu j).trans (by norm_num)))⟩

end Trail

namespace Sample.Certified

variable {X T : Sample} {asym : Bool} (h : X.Certified asym T)
include h

theorem trail (b) : Trail X.A X.q (X.x b) :=
  ⟨rfl, ⟨4, h.x_bound b⟩, fun j => (h.solves b j).1⟩

theorem strong (b) : Strong (diagonal (X.x b)) := fun j =>
  (show (4:ℝ) ≤ 4.5 by norm_num).trans (twice_low (h.x_lo b j))

theorem jacobi (b) : Jacobi (diagonal (X.x b)) (X.v b) :=
  ⟨⟨1, h.v_bound b⟩, h.strong b, fun j => (h.solves b j).2⟩

theorem nonpos (b) (j : ℕ) : X.v b (5+j) ≤ 0 :=
  have s := (h.jacobi b).shift 5
  nonpos_recurrence s.bound (h.sign b).le (fun k _ => by
    unfold diagonal; linarith only [h.tail b (5+k) (by omega)]) s.eqn j

theorem symmetric (he : asym = false) : X.x false = X.x true := by
  refine (h.trail false).eq (h.trail true) (fun j => secant_low (h.x_lo true j) ?_)
  have w := h.approx.xs false j
  rw [(h.checked.symmetric he).1] at w
  exact (abtri w (absymm (h.approx.xs true j))).trans (by norm_num)

end Sample.Certified

/-! ### First-order displacement in uncoupled parameter directions

A finite Wronskian estimate gives the displacement in terms of the trial
stencils, up to a small error. We only need to test for vanishing.
-/

/-- Variation of a half-orbit at fixed center, given site
and edge variations (indexed by offset). -/
structure Response (x : ℕ → ℝ) (d : Bool) (a t : ℤ → ℝ) (y : ℕ → ℝ) : Prop where
  center : y 0 = 0
  bound : Bounded y
  eqn (j : ℕ) :
    row (diagonal x) y j =
      a (siteAt d (j+1)) - t (edgeAt d j) * x j - t (edgeAt d (j+1)) * x (j+2)

/-- Contribution of one side to the variation of the gap (excluding site term). -/
def force (x : ℕ → ℝ) (d : Bool) (t : ℤ → ℝ) (y : ℕ → ℝ) : ℝ :=
  y 1 + t (edgeAt d 0) * x 1

namespace Sample.Certified

open Finset

private theorem telescope {C D : ℝ} (f g J : ℕ → ℝ)
    (hj : |J cut| ≤ C)
    (h : ∀ j, |f j - g j - (J (j+1) - J j)| ≤ D) :
    |J 0 + ((∑ j ∈ range cut, f j) - (∑ j ∈ range cut, g j))| ≤ C + 9*D := by
  have w : |∑ j ∈ range cut, (f j - g j - (J (j+1) - J j))| ≤ ∑ _j ∈ range cut, D :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => h j)
  rw [sum_const, card_range, nsmul_eq_mul, show (cut : ℝ) = 9 by norm_num [cut],
      sum_sub_distrib, sum_range_sub, sum_sub_distrib] at w
  have e (s : ℝ) : J 0 + s = J cut + (s - (J cut - J 0)) := by ring
  rw [e]
  exact abadd hj w

variable {X T : Sample} {asym : Bool} (h : X.Certified asym T)

include h in
private theorem w_diff (b j) : |T.w b j - X.w b j| ≤ 1e-8 := by
  let hx := h.approx
  have term i k : |X.v b i * X.x b k - T.v b i * T.x b k| ≤ 5e-9 := by
    rw [show _ - _ = (X.v b i - T.v b i)*T.x b k + X.v b i*(X.x b k - T.x b k) by ring]
    exact (abadd (abmul (hx.v ..) (h.checked.x_bound ..))
      (abmul (h.v_bound ..) (hx.x ..))).trans (by norm_num)
  apply absymm
  rw [w, w, add_sub_add_comm, mul_comm (X.x ..), mul_comm (T.x ..)]
  exact (abadd (term _ _) (term _ _)).trans (by norm_num)

private def J (X : Sample) (b d : Bool) (t : ℤ → ℝ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  X.v b j * (y (j+1) + t (edgeAt d j) * X.x b (j+1)) - X.v b (j+1) * y j

variable {b d rev : Bool} {a t : ℤ → ℝ} {y : ℕ → ℝ}
include h

private theorem diff (hy : Response (X.x b) d a t y) (j : ℕ) :
    J X b d t y (j+1) - J X b d t y j =
      X.v b (j+1) * a (siteAt d (j+1)) - X.w b j * t (edgeAt d j) := by
  have u := hy.eqn j
  have v := (h.jacobi b).eqn j
  unfold row diagonal at u v
  unfold J w
  linear_combination X.v b (j+1) * u - y (j+1) * v

variable {H : ℝ} (hH : 0 ≤ H) (ha : ∀ i, |a i| ≤ H) (ht : ∀ i, |t i| ≤ H)
include hH ha ht

private theorem y_bound (hy : Response (X.x b) d a t y) : ∀ j, |y j| ≤ 5*H := by
  apply jacobi_bound hy.bound (h.strong b)
  · rw [hy.center, abs_zero]
    exact mul_nonneg (by norm_num) hH
  · intro j
    rw [hy.eqn]
    exact (absub (absub (ha _) (abmul (ht _) (h.x_bound ..)))
      (abmul (ht _) (h.x_bound ..))).trans (by linarith only [hH])

private theorem j_bound (hy : Response (X.x b) d a t y) :
    |J X b d t y cut| ≤ 4.3e-6 * H := by
  have yy := h.y_bound hH ha ht hy
  have v1 := abnext (h.approx.v ..) (h.checked.cut_left b)
  have v2 := abnext (h.approx.v ..) (h.checked.cut_right b)
  exact (absub (abmul v1 (abadd (yy _) (abmul (ht _) (h.x_bound ..))))
    (abmul v2 (yy _))).trans (by linarith only [hH])

private theorem leg_error (hy : Response (X.x (rev ^^ d)) d a t y) :
    |force (X.x (rev ^^ d)) d t y + ((T.V rev).leg d a - (T.W rev).leg d t)| ≤ 5e-6*H := by
  let s := rev ^^ d
  have e : J X s d t y 0 = force (X.x (rev ^^ d)) d t y := by
    rw [J, v_zero, one_mul, hy.center, mul_zero, sub_zero]
    rfl
  rw [← e]
  refine (telescope (D := 1e-9*H + 1e-8*H)
    (fun j => T.v s (j+1) * a (siteAt d (j+1)))
    (fun j => T.w s j * t (edgeAt d j)) _ (h.j_bound hH ha ht hy) ?_).trans
      (by linarith only [hH])
  intro j
  rw [h.diff hy j, sub_sub_sub_comm, ← sub_mul, ← sub_mul]
  exact absub (abmul (absymm (h.approx.v ..)) (ha _)) (abmul (h.w_diff ..) (ht _))

theorem reading {y : Bool → ℕ → ℝ}
    (hy : ∀ d, Response (X.x (rev ^^ d)) d a t (y d))
    (zero : force (X.x (rev ^^ false)) false t (y false) +
      force (X.x (rev ^^ true)) true t (y true) = a 0) :
    |(T.V rev).eval a - (T.W rev).eval t| ≤ 1e-5*H := by
  rw [Stencil.eval_apply, Stencil.eval_apply, show (T.V rev).center = 1 from rfl,
    show (T.W rev).center = 0 from rfl, one_mul, zero_mul, zero_add, ← zero,
    add_sub_assoc, add_sub_add_comm, add_add_add_comm]
  exact (abadd (h.leg_error hH ha ht (hy false))
    (h.leg_error hH ha ht (hy true))).trans_eq (by ring)

end Sample.Certified
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
