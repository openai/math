module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Fair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit

/-!
# Estimates on walk patterns

The case of positive drift. We only need the bad endpoint event
to have exponentially small probability (= rank). This is a
Chernoff estimate; for iid trials use the height itself rather
than counts on groups.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack.Fair
open _root_.CategoryTheory CategoryTheory Log Filter Topology

variable {C : Context} {s : Bead.Spec} (f : Fair C s)

/-- Chance of a bit. -/
def chance (b : Bool) : ℝ := if b then 1 - f.fail else f.fail

variable (w : Walk)

/-- Moment generating function of the negative step. -/
def mgf (t : ℝ) := ∑ b : Bool, Real.exp (-t * w.step b) * f.chance b

def Uphill : Prop := 1 < w.n * (1 - f.fail)

def normWalk : Walk where
  n := ⌊2 / (1 - f.fail)⌋₊ + 1
  gt := by
    have : 1 ≤ (2 : ℝ) / (1 - f.fail) :=
      (le_div_iff₀ (sub_pos.mpr f.fail_lt_one)).mpr (by linarith [f.fail_nonneg])
    exact Nat.lt_succ_iff.mpr <| Nat.le_floor <| by simpa

lemma uphill_normWalk : f.Uphill f.normWalk := by
  refine lt_trans (by norm_num : (1 : ℝ) < 2) ?_
  apply (div_lt_iff₀ (sub_pos.mpr f.fail_lt_one)).mp
  simp only [normWalk, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

lemma drift (h : f.Uphill w) : ∃ t > 0, 0 ≤ f.mgf w t ∧ f.mgf w t < 1 := by
  have a : f.mgf w 0 = 1 := by simp [mgf,chance]
  have b : HasDerivAt (f.mgf w) (1 - w.n * (1 - f.fail)) 0 := by
    unfold mgf
    simp only [Fintype.sum_bool]
    have d (b) := (((hasDerivAt_id' (0 : ℝ)).neg.mul_const (w.step b : ℝ)).exp).mul_const
      (f.chance b)
    apply ((d true).add (d false)).congr_deriv
    simp [Walk.step,chance]
    ring
  obtain ⟨t,ht,ht'⟩ := ((b.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (sub_neg.mpr h))).and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  refine ⟨t,ht',Finset.sum_nonneg (fun x _ => mul_nonneg (Real.exp_pos _).le ?_),?_⟩
  · unfold chance; split
    · exact (sub_pos.mpr f.fail_lt_one).le
    · exact f.fail_nonneg
  · simp only [smul_eq_mul,a,zero_add] at ht
    exact sub_neg.mp (neg_of_mul_neg_right ht (by positivity))

end BSD.P4.Pack.Fair

namespace BSD.P4.Pack.Fair
open Log Filter Topology

/-! ## Scalar-rank helpers -/

section
variable {R : Type*} [Ring R] (r : Rank R)

def lone (x : R) : Matrix Unit Unit R := Matrix.of fun _ _ => x

lemma lone_mul (x y : R) : lone (x*y) = lone x * lone y := by
  ext; simp [lone,Matrix.mul_apply]

lemma sum_le {ι : Type*} [Fintype ι] (x : ι → R) :
    r.scalar (∑ i, x i) ≤ ∑ i, r.scalar (x i) := by
  change r.mat (lone _) ≤ _
  rw [show lone (∑ i, x i) = ∑ i, lone (x i) by ext; simp [lone,Matrix.sum_apply]]
  exact r.sum_le ..

lemma mul_le (x y : R) : r.scalar (x*y) ≤ r.scalar x := by
  change r.mat (lone _) ≤ _
  rw [lone_mul]
  exact r.mul_le_left ..

lemma triangle (x y z : R) :
    r.scalar (x-z) ≤ r.scalar (x-y) + r.scalar (y-z) :=
  r.triangle (lone x) (lone y) (lone z)

def Lim (x : ℕ → R) (a : R) := r.Tends (fun n => lone (x n)) atTop (lone a)

namespace Lim
variable {r} {x y : ℕ → R} {a b : R}

lemma const (a : R) : Lim r (fun _ => a) a := Rank.Tends.const _

lemma eq (hx : Lim r x a) (hy : Lim r y b) (e : ∀ᶠ n in atTop, x n = y n) : a = b :=
  congrArg (fun M => M () ()) (Rank.Tends.unique
    (Rank.Tends.congr hx (e.mono fun _ => congrArg lone)) hy)

lemma sub (hx : Lim r x a) (hy : Lim r y b) :
    Lim r (fun n => x n - y n) (a-b) := Rank.Tends.sub hx hy

lemma mul (hx : Lim r x a) (hy : Lim r y b) :
    Lim r (fun n => x n * y n) (a*b) := by
  simp only [Lim,lone_mul]; exact Rank.Tends.mul hx hy

lemma le (hx : Lim r x a) {u : ℝ} (h : ∀ᶠ n in atTop, r.scalar (x n) ≤ u) :
    r.scalar a ≤ u := le_of_tendsto (Rank.Tends.rank hx) h

end Lim
end

/-! ## Finite walk rules -/

open Lottery

variable {C : Context} {s : Bead.Spec} (f : Fair C s) (w : Walk) (P : Pool C)

def low (m : ℕ) := (f.toss P).event m (fun x => ¬ w.High x m)

lemma mgf_sum (t : ℝ) (m : ℕ) :
    f.mgf w t ^ m = ∑ u : Fin m → Bool,
      Real.exp (-t * w.height (fill u) m) * C.R.rankA.scalar (f.pat P (fill u) m) := by
  have h := Fintype.prod_sum (fun _ : Fin m => fun b => Real.exp (-t * w.step b) * f.chance b)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [mgf,h]
  refine Finset.sum_congr rfl fun u _ => ?_
  have stage (x : Bits) (k : ℕ) :
      Real.exp (-t * w.height x k) * C.R.rankA.scalar (f.pat P x k) =
      ∏ i ∈ Finset.range k, Real.exp (-t * w.step (x i)) * f.chance (x i) := by
    rw [scalar,Finset.prod_mul_distrib]
    congr 1
    induction k with
    | zero => simp [Walk.height]
    | succ k ih =>
      rw [Walk.height,Int.cast_add,mul_add,Real.exp_add,Finset.prod_range_succ,ih]
  rw [stage, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun i _ => by simp [fill,i.isLt])

lemma rank_low {t : ℝ} (ht : 0 < t) (m : ℕ) :
    C.R.rankA.scalar (f.low w P m) ≤ Real.exp t * f.mgf w t ^ m := by
  rw [low,event,mgf_sum f w P,Finset.mul_sum]
  refine (sum_le ..).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← mul_assoc,← Real.exp_add]
  have pos := C.R.rankA.scalar_nonneg (f.pat P (fill u) m)
  split
  · rename_i h
    refine le_mul_of_one_le_left pos (Real.one_le_exp ?_)
    have hh : (w.height (fill u) m : ℝ) ≤ 1 := by
      unfold Walk.High at h
      exact_mod_cast le_of_not_gt h
    nlinarith
  · rw [Rank.scalar_zero]
    exact mul_nonneg (Real.exp_pos _).le pos

def slot (t : Tint) (D : Set ℕ) (m : ℕ) :=
  (f.toss P).event m (fun x => w.slot x m t ∈ D)

variable (t : Tint)

open Classical in
lemma evaluate {x : Bits} {m} {v} (h : (f.toss P).Reads x m v) (D : Set ℕ) :
    v * f.slot w P t D m = if w.slot x m t ∈ D then v else 0 :=
  h.value (w.local_slot m t D)

open Classical in
lemma increment (D : Set ℕ) (m : ℕ) :
    f.slot w P t D (m+1) - f.slot w P t D m =
    f.low w P m * (f.slot w P t D (m+1) - f.slot w P t D m) := by
  apply (f.toss P).detect (m+1)
  intro x
  have a := (f.toss P).reads_pat x (m+1)
  have b := a.mono (Nat.le_succ m)
  rw [← mul_assoc,low,b.value (fun _ _ e => not_congr (w.high_local _ _ _ e))]
  split
  · rfl
  · rename_i h
    rw [zero_mul,mul_sub, f.evaluate w P t a, f.evaluate w P t b]
    simp only [w.slot_stable (not_not.mp h), sub_self]

lemma slot_mem (D : Set ℕ) (m) : f.slot w P t D m ∈ pal C P.supp :=
  event_mem _ _ _ _ fun i _ => (pal C).mono (P.sub_supp i) (f.area_b.mem (P,i))

lemma slot_out (m n) :
    f.slot w P (some (w.hue n)) {n} m ∈ pal C (P.supp \ area (P,n)) := by
  apply event_mem_skip _ _ n (w.local_slot m (some (w.hue n)) {n}) (fun x => w.slot_free x m n)
  intro i _ hne
  exact (pal C).mono (show area (P,i) ⊆ P.supp \ area (P,n) from fun _ hx => ⟨P.sub_supp i hx, Set.disjoint_left.mp (P.sub_disjoint hne) hx⟩)
    (f.area_b.mem (P,i))

lemma slot_mul (m i j) :
    f.slot w P t {i} m * f.slot w P t {j} m =
      if i = j then f.slot w P t {i} m else 0 := by
  apply (f.toss P).detect m
  intro x
  have a := f.evaluate w P t ((f.toss P).reads_pat x m)
  rw [← mul_assoc, a]
  by_cases hi : w.slot x m t = i
  · subst i; by_cases hj : w.slot x m t = j <;> simp [a,hj]
  · by_cases h : i = j
    · subst j; simp [hi,a]
    · simp [hi,h]

lemma slot_source {m n : ℕ} (h : n < m) :
    f.slot w P none {n} m =
      f.slot w P (some (w.hue n)) {n} m * (f.toss P).b n := by
  apply (f.toss P).detect m
  intro x
  have a := (f.toss P).reads_pat x m
  rw [← mul_assoc,f.evaluate w P _ a,f.evaluate w P _ a]
  simp only [Set.mem_singleton_iff,w.slot_source x h]
  by_cases hi : w.slot x m (some (w.hue n)) = n <;> simp [hi,a n h]

lemma initial (m) : f.slot w P t (Set.Ici 0) m = 1 := by
  apply (f.toss P).detect m
  intro x
  simp [f.evaluate w P t ((f.toss P).reads_pat x m)]

lemma drop_step (n m) :
    f.slot w P t (Set.Ici (n+1)) m =
      f.slot w P t (Set.Ici n) m - f.slot w P t {n} m := by
  apply (f.toss P).detect m
  intro x
  simp only [mul_sub,f.evaluate w P t ((f.toss P).reads_pat x m),
    Set.mem_Ici,Set.mem_singleton_iff]
  split_ifs <;> first | omega | simp

lemma empty_slot {n m : ℕ} (pos : 1 ≤ m) (lt : m < n) :
    f.slot w P t (Set.Ici n) m = 0 := by
  apply (f.toss P).detect m
  intro x
  rw [f.evaluate w P t ((f.toss P).reads_pat x m),mul_zero]
  exact ite_eq_right (not_le.mpr ((w.slot_le x m pos t).trans_lt lt))

end BSD.P4.Pack.Fair

namespace BSD.P4.Pack.Fair
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology
variable {C : Context} {s : Bead.Spec} (f : Fair C s) (w : Walk)
variable {I : Type} {b : Budget I}

lemma tame_pat (P : I → Pool C) (x : I → Bits) (m : I → ℕ)
    (hb : (Budget.basic 0).Le b) (hm : Poly b.v (fun i => (m i : ℝ))) :
    C.R.plot.Tame b (fun i => f.pat (P i) (x i) (m i)) := by
  apply C.R.plot.prod _ hm
  have h := f.area_b.tame.reindex (fun j : Σ i, Fin (m i) => (P j.1, j.2.val)) (hb.comp Sigma.fst)
  exact Plot.Tame.ite _ h (.sub .one h)

lemma tame_slot (P : I → Pool C) (t : I → Tint) (D : I → Set ℕ) (m : I → ℕ)
    (hb : (Budget.basic 0).Le b) (hm : Poly b.v (fun i => (m i : ℝ))) :
    C.R.plot.Tame b (fun i => f.slot w (P i) (t i) (D i) (m i)) := by
  apply C.R.plot.sum
  · apply Moderate.scaled
    refine (hm.mul (Poly.const _ (Real.log 2))).exp.congr fun i => ?_
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    simp
  · classical
    exact Plot.Tame.ite _ (f.tame_pat _ _ _ (hb.comp Sigma.fst) (hm.comp Sigma.fst)) .zero

/-- Pass to linear speed for rank-completion. -/
lemma speed (hu : f.Uphill w) :
    ∃ k : ℕ, 0 < k ∧ ∀ P t D (n m : ℕ), k*(n+1) ≤ m →
      C.R.rankA.scalar (f.slot w P t D m - f.slot w P t D (k*(n+1))) ≤ Real.exp (-n) := by
  obtain ⟨z,hz,hp0,hp⟩ := f.drift w hu
  let p := f.mgf w z
  let A := Real.exp z / (1 - p)
  have a : 0 < A := div_pos (Real.exp_pos _) (sub_pos.mpr hp)
  obtain ⟨k,hk,hk₁,hk₂⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp).eventually
      (ge_mem_nhds (Real.exp_pos (-1)))).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp).eventually
      (ge_mem_nhds (show 0 < 1/A by positivity))))).exists
  refine ⟨k,hk, fun P t D n m hm => ?_⟩
  let x := f.slot w P t D
  let r := k*(n+1)
  have bound : C.R.rankA.scalar (x m - x r) ≤ A * p^r - A * p^m := by
    change r ≤ m at hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have err : C.R.rankA.scalar (x (m+1) - x m) ≤ Real.exp z * p^m := by
        unfold x
        rw [increment]
        exact (mul_le ..).trans (f.rank_low w P hz m)
      refine (triangle _ _ (x m) _).trans ((add_le_add err ih).trans (le_of_eq ?_))
      have den : A * (1-p) = Real.exp z := div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
      rw [← den,pow_succ]
      ring
  refine bound.trans ((sub_le_self _ (mul_nonneg a.le (pow_nonneg hp0 m))).trans ?_)
  rw [show r = k*(n+1) from rfl,pow_mul,pow_succ', ← mul_assoc]
  conv_rhs => rw [show -(n:ℝ) = n*(-1:ℝ) by simp, Real.exp_nat_mul, ← one_mul (_ ^ _)]
  exact mul_le_mul ((le_div_iff₀' a).mp hk₂)
    (pow_le_pow_left₀ (pow_nonneg hp0 _) hk₁ n)
    (pow_nonneg (pow_nonneg hp0 _) _) zero_le_one

end BSD.P4.Pack.Fair

end OAI.NumberTheory.BirchSwinnertonDyer
