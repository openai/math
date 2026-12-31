module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Uniqueness
public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Displacement tests on valuation space

Affine tests given by displacement means (differences of values) divided
by positive integers. These are closed under rational linear combinations
thanks to tensoring. A positive-part test has a majorant by joining on a
tensor power; here we isolate a "concentration" hypothesis under which
these majorants are tight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays

open Filter Topology

variable {C : Ac} [Tensor C] [Rows C]
variable {R : Arrays C} {S : LMS C}

structure Move (R : Arrays C) (S : LMS C) where
  i : R.ι
  x : R.Pt S i
  y : R.Pt S i

namespace Move

variable (m p : R.Move S)

def mean : C(R.vals S, ℝ) :=
  coord _ ⟨m.i, m.x⟩ - coord _ ⟨m.i, m.y⟩

theorem mean_apply (v : R.vals S) :
    m.mean v = v.val ⟨m.i, m.x⟩ - v.val ⟨m.i, m.y⟩ := rfl

def k : R.ι := (R.products m.i p.i).choose

def τ : (R.row m.i * R.row p.i).Iso (R.row (m.k p)) :=
  (R.products m.i p.i).choose_spec.choose

def tensor : R.Move S :=
  ⟨m.k p, (m.x.mul p.x).act (m.τ p), (m.y.mul p.y).act (m.τ p)⟩

def join : R.Move S := ⟨m.i, m.x.join m.y, m.y⟩

/-- Tensor power with an extra zero move. -/
def rep : ℕ → R.Move S
  | 0 => ⟨m.i, m.x, m.x⟩
  | n + 1 => (rep n).tensor m

lemma mean_tensor (v : R.vals S) :
    (m.tensor p).mean v = m.mean v + p.mean v := by
  have hv : R.IsVal S _ := v.2
  have ht : R.mul (m.τ p) := (R.products m.i p.i).choose_spec.choose_spec
  simp only [mean_apply, tensor, hv.mul _ _ _ ht]
  ring

lemma mean_rep (v : R.vals S) (n : ℕ) :
    (m.rep n).mean v = n * m.mean v := by
  induction n with
  | zero => simp [rep, mean_apply]
  | succ n ih => rw [rep, mean_tensor, ih, Nat.cast_succ, add_mul, one_mul]

lemma le_join (v : R.vals S) :
    max (m.mean v) 0 ≤ m.join.mean v := by
  have hv : R.IsVal S _ := v.2
  rw [mean_apply, mean_apply]
  exact max_le (sub_le_sub (hv.mono _ _ le_sup_left) le_rfl)
    (sub_nonneg.mpr (hv.mono _ _ le_sup_right))

end Move

lemma test_const (R : Arrays C) (S : LMS C) (t : ℝ) :
    ∃ (m : R.Move S) (k : ℕ), 0 < k ∧ ∀ v, k * t = m.mean v := by
  obtain ⟨i⟩ := R.nonempty
  refine ⟨⟨i, (BPt.origin ..).tr t, BPt.origin ..⟩, 1, by decide, fun v => ?_⟩
  have hv : R.IsVal S _ := v.2
  simp [Move.mean_apply, hv.tr]

def tests (R : Arrays C) (S : LMS C) : AddSubgroup C(R.vals S, ℝ) where
  carrier := {f | ∃ (m : R.Move S) (k : ℕ), 0 < k ∧ ∀ v, k * f v = m.mean v}
  zero_mem' := test_const R S 0
  add_mem' := by
    rintro f g ⟨m, k, hk, hf⟩ ⟨p, l, hl, hg⟩
    refine ⟨(m.rep l).tensor (p.rep k), k*l, by positivity, fun v => ?_⟩
    rw [ContinuousMap.add_apply, Move.mean_tensor, Move.mean_rep, Move.mean_rep,
      ← hf, ← hg, Nat.cast_mul]
    ring
  neg_mem' := by
    rintro f ⟨m, k, hk, hf⟩
    refine ⟨⟨m.i, m.y, m.x⟩, k, hk, fun v => ?_⟩
    rw [ContinuousMap.neg_apply, mul_neg, hf, Move.mean_apply, Move.mean_apply, neg_sub]

theorem test_formula (f) (hf : f ∈ R.tests S) :
    ∃ (i j : R.Col S) (r : ℝ), ∀ v, f v = r * (coord _ i v - coord _ j v) := by
  obtain ⟨m, k, hk, hf⟩ := hf
  refine ⟨⟨m.i, m.x⟩, ⟨m.i, m.y⟩, (k : ℝ)⁻¹, fun v => ?_⟩
  exact (eq_inv_mul_iff_mul_eq₀ (by positivity)).mpr (hf v)

/-- On X, the join majorants from tensor amplification can be made
arbitrarily tight, uniformly. -/
def Concentrates (X : Set (R.vals S)) : Prop :=
  ∀ (m : R.Move S) (ε : ℝ), 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ v ∈ X,
    (m.rep n).join.mean v ≤ max ((m.rep n).mean v) 0 + n * ε

lemma Concentrates.majorants {X} (hx : Concentrates X) :
    Majorants X (R.tests S) where
  coord_mem := by
    rintro ⟨i, x⟩
    refine ⟨⟨i, x, BPt.origin ..⟩, 1, by decide, fun v => ?_⟩
    have hv : R.IsVal S _ := v.2
    simp [Move.mean_apply, hv.origin, coord]
  const_mem := test_const R S
  div_mem := by
    rintro f ⟨m, k, hk, hf⟩ l hl
    refine ⟨m, k*l, by positivity, fun v => ?_⟩
    rw [ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc,
      mul_inv_cancel_left₀ (by positivity), hf]
  affine := by
    intro f hf x y z a b _ h
    obtain ⟨i, j, r, rep⟩ := test_formula f hf
    rw [rep, rep, rep]
    simp only [coord, ContinuousMap.coe_mk, ← h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  majorant := by
    rintro f ⟨m, k, hk, hf⟩ ε hε
    obtain ⟨n, hn, hi⟩ := hx m (k * ε) (by positivity)
    let p := m.rep n
    have hpos : 0 < (n : ℝ) * k := by positivity
    let g := ((n : ℝ) * k)⁻¹ • p.join.mean
    have hg (v) : (n : ℝ) * k * g v = p.join.mean v :=
      mul_inv_cancel_left₀ hpos.ne' _
    have hp (v) : (n : ℝ) * k * max (f v) 0 = max (p.mean v) 0 := by
      rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, mul_assoc, hf, ← m.mean_rep]
    refine ⟨g, ⟨_, n*k, by positivity, fun v => by rw [Nat.cast_mul]; exact hg v⟩, ?_, ?_⟩
    · intro v
      rw [← mul_le_mul_iff_right₀ hpos, hg, hp]
      exact p.le_join v
    intro v hv
    rw [← mul_le_mul_iff_right₀ hpos, hg, mul_add, hp, mul_assoc]
    exact hi v hv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays

/-!
# Restriction of evaluations to arrays

Given a disintegration with good sections covering bounded points, each
evaluation induces a valuation on arrays. If the fibers are pure and the
parameter is compact with full-support Radon probability, we show this map onto
its image is a cover of SP's evaluation base. The key majorants property for
the displacement tests follows via concentration: the evaluated displacement
variance grows only linearly under tensor amplification (uniformly).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays

open Filter Topology

open _root_.MeasureTheory

variable {C : Ac} [Tensor C] [Rows C]
variable {R : Arrays C} {S : LMS C}
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {L : Ω → LMS C} {s : LMS.Sections S P L} (hs : s.AllBounded)

variable (R) in
/-- Each evaluation gives a valuation on the arrays. -/
def eval (ω : Ω) : R.vals S :=
  ⟨fun c => rk (s.rep c.2.val ω), {
    mono := fun x y h => rk_mono ((hs x.bd).le (hs y.bd) h ω)
    lattice := fun x y => by
      dsimp only [BPt.join, BPt.meet]
      rw [(hs x.bd).rep_sup (hs y.bd),
        (hs x.bd).rep_inf (hs y.bd), rk_sup_add_rk_inf]
    origin := fun _ => by simp [BPt.origin, s.rep_zero_exact]
    tr := fun x t => by
      dsimp only [BPt.tr]
      rw [(hs x.bd).rep_shift, rk_shift, (L ω).mass, one_mul]
    sym := fun e x _ => by
      dsimp only [BPt.act]
      rw [(hs x.bd).rep_act, (L ω).rk_act]
    sum := fun h e x y _ => by
      dsimp only [BPt.act, BPt.sum]
      rw [((hs x.bd).sum (hs y.bd) h).rep_act, (L ω).rk_act,
        (hs x.bd).rep_sum (hs y.bd), (L ω).rk_sum]
    mul := fun e x y _ => by
      dsimp only [BPt.act, BPt.mul]
      rw [((hs x.bd).mul (hs y.bd)).rep_act, (L ω).rk_act,
        (hs x.bd).rep_mul (hs y.bd), (L ω).rk_mul]
  }⟩

lemma continuous_eval : Continuous (R.eval hs) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun c => s.continuous_rk (hs c.2.bd)

section Concentration

private lemma mean_eval (m : R.Move S) (ω : Ω) :
    m.mean (R.eval hs ω) = rk (s.rep m.x.val ω) - rk (s.rep m.y.val ω) := rfl

/-- Evaluated variance. -/
private def variance (m : R.Move S) (ω : Ω) :=
  dist (s.rep m.x.val ω) (s.rep m.y.val ω) ^ 2 - m.mean (R.eval hs ω) ^ 2

private lemma continuous_variance (m : R.Move S) : Continuous (variance hs m) :=
  ((s.continuous_dist (hs m.x.bd) (hs m.y.bd)).pow _).sub
    ((m.mean.continuous.comp (continuous_eval hs)).pow _)

private lemma gap_bound {A} (x y : S A) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : dist x y ^ 2 - (rk x - rk y) ^ 2 ≤ δ ^ 2) :
    gap x y ≤ max (rk x - rk y) 0 + δ := by
  have gd (x y : S A) : gap x y ≤ dist x y := by simpa using BTMetric.gap_le_dist x y
  have hd : dist x y ≤ |rk x - rk y| + δ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (rk x - rk y), abs_nonneg (rk x - rk y)]
  rcases le_total 0 (rk x - rk y) with h'|h'
  · rw [abs_of_nonneg h'] at hd
    rw [max_eq_left h']
    exact (gd ..).trans hd
  · rw [abs_of_nonpos h'] at hd
    rw [max_eq_right h']
    linarith [gap_sub_gap_swap x y, gd y x, dist_comm x y]

private lemma join_bound (m : R.Move S) (ω : Ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : variance hs m ω ≤ δ ^ 2) :
    m.join.mean (R.eval hs ω) ≤ max (m.mean (R.eval hs ω)) 0 + δ := by
  rw [mean_eval, mean_eval]
  dsimp +instances only [Move.join, BPt.join]
  rw [(hs m.x.bd).rep_sup (hs m.y.bd), ← gap_eq]
  exact gap_bound _ _ hδ h

variable [∀ ω, (L ω).Pure]

private lemma variance_tensor (m p : R.Move S) (ω : Ω) :
    variance hs (m.tensor p) ω = variance hs m ω + variance hs p ω := by
  unfold variance
  rw [Move.mean_tensor, mean_eval, mean_eval]
  dsimp +instances only [Move.tensor, BPt.act, BPt.mul]
  rw [((hs m.x.bd).mul (hs p.x.bd)).rep_act,
    ((hs m.y.bd).mul (hs p.y.bd)).rep_act, (L ω).dist_act,
    (hs m.x.bd).rep_mul (hs p.x.bd), (hs m.y.bd).rep_mul (hs p.y.bd),
    (L ω).dist_mul_sq_of_pure]
  ring

private lemma variance_rep (m : R.Move S) (ω : Ω) (n : ℕ) :
    variance hs (m.rep n) ω = n * variance hs m ω := by
  induction n with
  | zero => simp +instances [Move.rep, variance, mean_eval]
  | succ n ih => rw [Move.rep, variance_tensor, ih, Nat.cast_succ, add_mul, one_mul]

private lemma concentrates [CompactSpace Ω] : Concentrates (Set.range (R.eval hs)) := by
  intro m ε hε
  obtain ⟨b, hb⟩ := (isCompact_range (continuous_variance hs m)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max (b / ε ^ 2) 0)
  have hp := (le_max_right ..).trans_lt hn
  refine ⟨n, by exact_mod_cast hp, ?_⟩
  rintro _ ⟨ω, rfl⟩
  apply join_bound hs _ _ (by positivity)
  have bd : variance hs m ω ≤ n * ε ^ 2 :=
    (hb (Set.mem_range_self ω)).trans ((div_le_iff₀ (by positivity)).mp
      ((le_max_left ..).trans hn.le))
  rw [variance_rep]
  exact (mul_le_mul_of_nonneg_left bd hp.le).trans_eq (by ring)

end Concentration

/-- On any array presentation these evaluations cover the evaluation base.
Use the Borel σ-algebra for the pointwise convergence topology. -/
theorem covers_eval (R : Arrays C)
    [CompactSpace Ω] [BorelSpace Ω] [P.IsOpenPosMeasure] [P.InnerRegular]
    [∀ ω, (L ω).Pure] :
    letI := borel (R.vals S)
    Covers (R.eval hs) P (R.rank S) := by
  let := borel (R.vals S)
  have : BorelSpace (R.vals S) := ⟨rfl⟩
  have := isCompact_iff_compactSpace.mp (R.compact_vals S)
  refine covers (R.convex_vals S) (concentrates hs).majorants test_formula
    (continuous_eval hs) ?_
  exact fun i => (s.avg_rk i.2.val).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays
