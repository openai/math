module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Trial.Condition

/-!
# Conditioning and the expectation over bins
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Trial

variable {P : Setup} (t : Trial P) {X Y Z : P.R}

/-- Scale applied to lengths and degrees on a trial. -/
def w := t.m⁻¹

theorem wpos : 0 < t.w := inv_pos.mpr t.pos
theorem wnn : 0 ≤ t.w := t.wpos.le
theorem wm : t.w * t.m = 1 := inv_mul_cancel₀ t.pos.ne'
theorem w_mul (r : ℝ) : t.w * (t.m * r) = r := by rw [← mul_assoc, t.wm, one_mul]

theorem scaled_top (X : P.R) : t.w * size (⊤ : t.Cut X) = P.m X := by
  rw [t.top_size, t.w_mul]

/-- A conditioning experiment on a trial: pick an axis and an extra
tilt, then subdivide by slopes. -/
structure Draw {B : P.R} (b : P.Mark B) (p : Tilt (t.Cut B)) where
  bins : ((t.d b).tilt p).Bins
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  fine : bins.Fine lo hi t.err

namespace Draw

variable {t} {B : P.R} {b : P.Mark B} {p : Tilt (t.Cut B)} (d : Draw t b p)

abbrev Ix := Fin d.bins.n

def step (j : d.Ix) : Step t b p where
  low := d.bins.p j
  high := d.bins.p (j.val + 1)
  lt := d.bins.lt j.isLt
  r := d.bins.mid j
  band := d.fine.band j.isLt

abbrev atStep (j : d.Ix) := (d.step j).new
abbrev r (j : d.Ix) := (d.step j).r

theorem lower (j : d.Ix) : d.lo ≤ d.r j := d.fine.lower j.isLt
theorem upper (j : d.Ix) : d.r j ≤ d.hi := d.fine.upper j.isLt

theorem exists_draw {a c : ℝ} (le : a ≤ c) (h : ((t.d b).tilt p).Supported a c) (s : ℝ) :
    ∃ d : Draw t b p, d.lo = a ∧ d.hi = c ∧
      ∃ j ≤ d.bins.n, d.bins.p j = ((t.d b).tilt p).level s := by
  obtain ⟨bins, fine, hj⟩ := h.bins s t.err_pos
  exact ⟨⟨bins,a,c,le,fine⟩, rfl, rfl, hj⟩

/-- Outcome weight. Not probabilities; sum to the axis mass.
This keeps zero axes admissible. -/
def μ (j : d.Ix) := t.w * (d.atStep j).m

theorem nneg (j : d.Ix) : 0 ≤ d.μ j := mul_nonneg t.wnn (d.atStep j).pos.le

theorem μw (j : d.Ix) : d.μ j * (d.atStep j).w = t.w := by
  rw [μ, mul_assoc, mul_comm _ (d.atStep j).w, wm, mul_one]

theorem μw_mul (j : d.Ix) (a : ℝ) : d.μ j * ((d.atStep j).w * a) = t.w * a := by
  rw [← mul_assoc, μw]

theorem μ_len (j : d.Ix) : d.μ j = t.w * d.bins.len j := by
  rw [μ, Step.mass]; rfl

theorem sum : ∑ j, d.μ j = P.m B := by
  simp only [d.μ_len, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range, Degree.Bins.sum_len, d.bins.top, scaled_top]

private theorem sum_mid_comp (f : ℝ → ℝ) :
    ∑ j, d.μ j * f (d.r j) =
      t.w * ∑ i ∈ Finset.range d.bins.n, d.bins.len i * f (d.bins.mid i) := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [μ_len, mul_assoc]
  rfl

theorem sum_r :
    ∑ j, d.μ j * d.r j = (P.d b).val ⊤ + t.w * p.score ⊤ := by
  rw [sum_mid_comp d (fun z ↦ z), d.bins.sum_len_mid le_rfl, d.bins.top,
    Degree.tilt_val _ _ (t.d b).rat_top, t.top, mul_add, t.w_mul]

theorem conv {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
    [CompleteSpace L] (E : Degree L) (s : ℝ) :
    ∑ j, d.μ j * E.call (s-d.r j) ≤ t.w * ((t.d b).tilt p).conv E s := by
  rw [sum_mid_comp d (fun z ↦ E.call (s-z))]
  exact mul_le_mul_of_nonneg_left (d.bins.le_conv E s) t.wnn

/-- Mass telescopes over the grades. Raw form. -/
theorem size_grades (z : t.Cut (B ⊗ X)) :
    ∑ j, size ((d.step j).grade z) = size z := by
  let f (n : ℕ) := size (t.c.left X (d.bins.p n) ⊓ z)
  simp only [Step.size_grade]
  change ∑ j : d.Ix, (f (j.val+1) - f j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1) - f n), Finset.sum_range_sub]
  simp [f, d.bins.bot, d.bins.top]

/-- Conditioning estimate on the degree. Raw form. -/
theorem degree_grades (x : P.Mark X) {z} (h : (t.axis b p x).Rat z) :
    (t.axis b p x).val z ≤ ∑ j,
      (((d.atStep j).d x).val ((d.step j).grade z) + d.r j * size ((d.step j).grade z)) := by
  apply le_trans _ (Finset.sum_le_sum fun j _ ↦ (d.step j).increment x h)
  let f (n : ℕ) := (t.axis b p x).val (t.c.left X (d.bins.p n) ⊓ z)
  change _ ≤ ∑ j : d.Ix, (f (j.val+1) - f j.val)
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1) - f n), Finset.sum_range_sub]
  simp [f, d.bins.bot, d.bins.top]

theorem tilt_grades (q : Tilt (t.Cut X)) (z : t.Cut (B ⊗ X)) :
    (q.via (t.c.right B)).score z ≤
      ∑ j, (q.via (d.step j).dot).score ((d.step j).grade z) := by
  induction q with
  | nil => simp
  | cons i q ih =>
    simp only [Tilt.via_cons, Tilt.score_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ i.2.coe_nonneg) ih
    rw [← d.size_grades]
    refine Finset.sum_le_sum fun j _ ↦ size_mono ?_
    exact le_inf ((d.step j).grade_mono inf_le_left) ((d.step j).grade_mono inf_le_right)

abbrev outDeg (x : P.Mark X) (q : Tilt (t.Cut X)) (j : d.Ix) :=
  ((d.atStep j).d x).tilt (q.via (d.step j).dot)

theorem out_rat (x : P.Mark X) (q : Tilt (t.Cut X)) {z}
    (h : (t.axis b p x).Rat z) (j : d.Ix) :
    (d.outDeg x q j).Rat ((d.step j).grade z) :=
  ((d.step j).grade_rat x h).tilt _

theorem grades (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) {z}
    (h : (t.axis b p x).Rat z) :
    t.w * (((t.axis b p x).tilt (q.via (t.c.right B))).val z - s * size z) ≤
      ∑ j, d.μ j * ((d.atStep j).w *
        ((d.outDeg x q j).val ((d.step j).grade z) - (s-d.r j) * size ((d.step j).grade z))) := by
  simp only [μw_mul]
  rw [Degree.tilt_val _ _ h, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ t.wnn
  refine (sub_le_sub (add_le_add (d.degree_grades x h) (d.tilt_grades q z)) le_rfl).trans ?_
  rw [← Finset.sum_add_distrib, ← d.size_grades, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [outDeg, Degree.tilt_val _ _ ((d.step j).grade_rat x h)]
  ring

/-- Product call bound via conditioning. -/
theorem product (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) :
    t.w * ((t.axis b p x).tilt (q.via (t.c.right B))).call s ≤
      ∑ j, d.μ j * ((d.atStep j).w * (d.outDeg x q j).call (s - d.r j)) := by
  have h := ((t.axis b p x).tilt (q.via (t.c.right B))).wins_level s
  have hz := (Degree.tilt_rat ..).mp h.rat
  rw [← h.2]
  refine (d.grades x q s hz).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Degree.le_call (d.out_rat x q hz j) _) (d.atStep j).wnn) (d.nneg j)

end Draw

/-! ## Covariance with bin prefixes -/

/-- Normalized size of a trial cut. -/
def Q (a : t.Cut X) := t.w * size a

theorem Q_nn (a : t.Cut X) : 0 ≤ t.Q a := mul_nonneg t.wnn (size_nonneg _)

theorem Q_le (a : t.Cut X) : t.Q a ≤ P.m X := by
  rw [Q, ← t.scaled_top]
  exact mul_le_mul_of_nonneg_left (size_mono le_top) t.wnn

def gap (a : t.Cut X) (b : t.Cut Y) := t.Q (t.c.rect a b) - t.Q a * t.Q b

/-- Weighted discrepancy with references of a tilt. -/
def bias (p : Tilt (t.Cut X)) (b : t.Cut Y) :=
  t.w * (p.via (t.c.left Y)).score (t.c.right X b) - t.w * p.score ⊤ * t.Q b

theorem Q_right (X : P.R) (a : t.Cut Y) : t.Q (t.c.right X a) = P.m X * t.Q a := by
  rw [Q, right, Q]; ring

theorem gap_top (X : P.R) (b : t.Cut Y) : t.gap (⊤ : t.Cut X) b = 0 := by
  rw [gap, Cyl.top_rect, Q_right, show t.Q (⊤ : t.Cut X) = _ from t.scaled_top X, sub_self]

theorem gap_bot (X : P.R) (b : t.Cut Y) : t.gap (⊥ : t.Cut X) b = 0 := by
  rw [gap, Cyl.bot_rect, Q, Q]
  simp

namespace Draw

private theorem partial_bound (c r : ℕ → ℝ) (n : ℕ) (G l h : ℝ)
    (le : l ≤ h) (cz : c 0 = 0) (cn : c n = 0) (bound : ∀ i ≤ n, c i ≤ G)
    (hr : ∀ i < n, l ≤ r i ∧ r i ≤ h)
    (anti : ∀ i, i+1 < n → r (i+1) ≤ r i) :
    ∑ i ∈ Finset.range n, r i * (c (i+1) - c i) ≤ (h-l) * G := by
  let u (i : ℕ) := if i < n then r i else l
  let f (i : ℕ) := u i * (c i - G)
  have step (i : ℕ) (hi : i < n) : u (i+1) ≤ r i := by
    unfold u
    split
    · exact anti i ‹_›
    · exact (hr i hi).1
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f (i+1) - f i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have g := mul_le_mul_of_nonpos_right (step i hi) (sub_nonpos.mpr (bound _ hi))
      unfold f
      rw [show u i = _ from _root_.ite_eq_left hi]
      linarith only [g]
    _ ≤ _ := by
      rw [Finset.sum_range_sub]
      have z : u 0 ≤ h := by
        unfold u
        split
        · exact (hr _ ‹_›).2
        · exact le
      unfold f
      rw [cn, cz, show u n = _ from _root_.ite_eq_right (lt_irrefl n)]
      have nn : 0 ≤ G := cn ▸ bound n le_rfl
      linarith only [mul_le_mul_of_nonneg_right z nn]

variable {t} {B : P.R} {b : P.Mark B} {p : Tilt (t.Cut B)} (d : Draw t b p)

def nextQ (a : t.Cut X) (j : d.Ix) := (d.atStep j).Q ((d.step j).dot a)

theorem meanQ (a : t.Cut X) :
    ∑ j, d.μ j * d.nextQ a j = P.m B * t.Q a := by
  simp only [nextQ, Q, μw_mul, Step.dot]
  rw [← Finset.mul_sum, d.size_grades, t.right]
  ring

theorem gap_step (a : t.Cut X) (j : d.Ix) :
    t.gap (d.bins.p (j.val+1)) a - t.gap (d.bins.p j.val) a =
      d.μ j * (d.nextQ a j - t.Q a) := by
  rw [nextQ, Q, Step.dot, mul_sub, μw_mul, Step.size_grade, μ, Step.mass]
  change t.gap (d.step j).high a - t.gap (d.step j).low a = _
  simp only [gap, Q, Cyl.rect, Step.U, Step.L]
  ring

/-- Every prefix gap is bounded by rank oscillation. -/
theorem gap_bound (a : t.Cut X) (i : ℕ) (hi : i ≤ d.bins.n) :
    |t.gap (d.bins.p i) a| ≤ ∑ j, d.μ j * |d.nextQ a j - t.Q a| := by
  let f (n : ℕ) := t.gap (d.bins.p n) a
  have z : f 0 = 0 := by simp [f, d.bins.bot, t.gap_bot]
  calc
    _ = |∑ k ∈ Finset.range i, (f (k+1) - f k)| := by
      rw [Finset.sum_range_sub, z, sub_zero]
    _ ≤ ∑ k ∈ Finset.range i, |f (k+1) - f k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ Finset.range d.bins.n, |f (k+1) - f k| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ ↦ abs_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold f
      rw [gap_step d a j, abs_mul, abs_of_nonneg (d.nneg _)]

def maxId (a : t.Cut X) :=
  (Finset.exists_max_image (Finset.range (d.bins.n + 1)) (fun i ↦ t.gap (d.bins.p i) a)
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).choose

def peak (a : t.Cut X) := t.gap (d.bins.p (d.maxId a)) a

theorem peak_max (a : t.Cut X) :
    d.maxId a ≤ d.bins.n ∧ ∀ i ≤ d.bins.n, t.gap (d.bins.p i) a ≤ d.peak a := by
  simpa only [peak, maxId, Finset.mem_range, Nat.lt_succ_iff] using
    (Finset.exists_max_image (Finset.range (d.bins.n + 1)) (fun i ↦ t.gap (d.bins.p i) a)
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).choose_spec

theorem peak_nn (a : t.Cut X) : 0 ≤ d.peak a := by
  simpa [d.bins.bot, t.gap_bot] using (d.peak_max a).2 0 (Nat.zero_le _)

/-- Partial summation bound on covariance of slope with rank. -/
theorem cov_bound (a : t.Cut X) :
    ∑ j, d.r j * (d.μ j * (d.nextQ a j - t.Q a)) ≤ (d.hi - d.lo) * d.peak a := by
  let c (i : ℕ) := t.gap (d.bins.p i) a
  simp only [← gap_step]
  change ∑ j : d.Ix, d.bins.mid j * (c (j.val+1) - c j) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ d.bins.mid i * (c (i+1) - c i))]
  refine partial_bound _ _ _ _ _ _ d.le ?_ ?_ (d.peak_max a).2
    (fun _ h ↦ ⟨d.fine.lower h,d.fine.upper h⟩) ?_
  · simp [c, d.bins.bot, gap_bot]
  · simp [c, d.bins.top, gap_top]
  · exact fun i h ↦ d.bins.mid_anti i.le_succ h

end Draw

/-! ## Request scores -/

def score (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) (a : t.Cut X) :=
  t.w * (((t.d x).tilt q).val a - s * size a)

/-- Primary score for a cut, clipped below at -1. Never need to maximize
this at an irrational cut (since bot gets score zero). -/
def pay (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) (a : t.Cut X) : ℝ := by
  classical
  exact if (t.d x).Rat a then max (t.score x q s a) (-1) else -1

theorem pay_ge (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) (a : t.Cut X) :
    -1 ≤ t.pay x q s a := by
  unfold pay
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem score_le {x : P.Mark X} (q : Tilt (t.Cut X)) (s : ℝ) {a} (ha : (t.d x).Rat a) :
    t.score x q s a ≤ t.pay x q s a := by
  rw [pay, _root_.ite_eq_left ha]
  exact le_max_left _ _

theorem good_pay {x : P.Mark X} {q : Tilt (t.Cut X)} {s : ℝ} {a}
    (ha : -1 < t.pay x q s a) :
    (t.d x).Rat a ∧ t.pay x q s a = t.score x q s a := by
  unfold pay at *
  split at ha
  · rename_i h
    rw [_root_.ite_eq_left h]
    exact ⟨h, max_eq_left ((lt_max_iff.mp ha).resolve_right (lt_irrefl _)).le⟩
  · exact absurd ha (lt_irrefl _)

def call (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) :=
  t.w * ((t.d x).tilt q).call s

theorem call_nn (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) :
    0 ≤ t.call x q s :=
  mul_nonneg t.wnn (Degree.call_nonneg ..)

theorem pay_le (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) (a) :
    t.pay x q s a ≤ t.call x q s := by
  have h : -1 ≤ t.call x q s := (by norm_num : (-1:ℝ) ≤ 0).trans (t.call_nn ..)
  unfold pay
  split
  · rename_i ha
    exact max_le (mul_le_mul_of_nonneg_left (Degree.le_call (ha.tilt q) s) t.wnn) h
  · exact h

theorem best (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) :
    t.pay x q s (((t.d x).tilt q).level s) = t.call x q s := by
  apply le_antisymm (t.pay_le ..)
  have h := ((t.d x).tilt q).wins_level s
  rw [call, ← h.2]
  exact t.score_le q s ((Degree.tilt_rat ..).mp h.rat)

theorem call_dist (x : P.Mark X) (q : Tilt (t.Cut X)) (s r : ℝ) :
    dist (t.call x q s) (t.call x q r) ≤ P.m X * dist s r := by
  rw [call, call, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg t.wnn,
    ← t.scaled_top, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((t.d x).tilt q).call_lipschitz.dist_le_mul s r) t.wnn

theorem call_bound (x : P.Mark X) (u s : ℝ) :
    ∃ K, ∀ (t : Trial P) (q : Tilt (t.Cut X)), q.weight = u → t.call x q s ≤ K := by
  obtain ⟨r,-,h⟩ := bounds x
  refine ⟨P.m X * dist s (r + u), fun t q e ↦ ?_⟩
  have hz : t.call x q (r+u) = 0 := by
    rw [call, ← e, ((h t).tilt q).call, mul_zero]
  simpa [hz, abs_of_nonneg (t.call_nn _ _ _)] using t.call_dist x q s (r+u)

private theorem tilt_right (Z : P.R) (q : Tilt (t.Cut X)) (a : t.Cut X) :
    (q.via (t.c.right Z)).score (t.c.right Z a) = P.m Z * q.score a := by
  induction q with
  | nil => simp
  | cons i q ih =>
    simp only [Tilt.via_cons, Tilt.score_cons, ih]
    rw [← Cyl.right_inf, right]
    ring

private theorem axis_score {B : P.R} (b : P.Mark B) (p : Tilt (t.Cut B))
    (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) {a} (ha : (t.d x).Rat a) :
    t.w * (((t.axis b p x).tilt (q.via (t.c.right B))).val (t.c.right B a) -
        s * size (t.c.right B a)) =
      P.m B * t.score x q s a + t.bias p a +
        ((P.d b).val ⊤ + t.w * p.score ⊤) * t.Q a := by
  have h := t.rat_right b x ha
  rw [axis, Degree.tilt_val _ _ (h.tilt _), Degree.tilt_val _ _ h, t.val_right b x ha,
    tilt_right, right, score, bias, Q, Degree.tilt_val _ _ ha]
  ring

namespace Draw

variable {t} {B : P.R} {b : P.Mark B} {p : Tilt (t.Cut B)} (d : Draw t b p)

def nextPay (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ) (a : t.Cut X) (j : d.Ix) :=
  (d.atStep j).pay x (q.via (d.step j).dot) s ((d.step j).dot a)

private theorem nextPay_bound (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ)
    {a} (ha : (t.d x).Rat a) (j : d.Ix) :
    (d.atStep j).w *
        ((d.outDeg x q j).val ((d.step j).dot a) - (s-d.r j) * size ((d.step j).dot a)) ≤
      d.nextPay x q s a j + d.r j * d.nextQ a j := by
  have h : ((d.atStep j).d x).Rat ((d.step j).dot a) :=
    (d.step j).grade_rat x ((t.rat_right b x ha).tilt _)
  rw [nextPay]
  apply le_trans _ (add_le_add ((d.atStep j).score_le _ _ h) le_rfl)
  rw [outDeg, score, nextQ, Q]
  exact le_of_eq (by ring)

/-- Conditioning inequality for a request score. This uses covariance
of rank with slope instead of the weaker span-times-peak bound; once
rank concentrates the covariance pays nothing. -/
theorem bias_le (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ)
    {a} (ha : -1 < t.pay x q s a) :
    P.m B * t.pay x q s a + t.bias p a ≤
      (∑ j, d.μ j * d.nextPay x q s a j) +
      ∑ j, d.r j * (d.μ j * (d.nextQ a j - t.Q a)) := by
  obtain ⟨ha,e⟩ := t.good_pay ha
  have k := d.grades x q s ((t.rat_right b x ha).tilt _)
  rw [t.axis_score b p x q s ha, ← d.sum_r, Finset.sum_mul] at k
  rw [e]
  refine (le_sub_iff_add_le.mpr k).trans ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← Step.dot]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (d.nextPay_bound x q s ha j) (d.nneg j))
    le_rfl).trans ?_
  exact le_of_eq (by ring)

/-- Conditioning inequality, bounding covariance by range times peak. -/
theorem mean_pay (x : P.Mark X) (q : Tilt (t.Cut X)) (s : ℝ)
    {a} (ha : -1 < t.pay x q s a) :
    P.m B * t.pay x q s a + t.bias p a - (d.hi - d.lo) * d.peak a ≤
      ∑ j, d.μ j * d.nextPay x q s a j :=
  sub_le_iff_le_add.mpr ((d.bias_le x q s ha).trans (add_le_add le_rfl (d.cov_bound a)))

end Draw
end Trial
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
