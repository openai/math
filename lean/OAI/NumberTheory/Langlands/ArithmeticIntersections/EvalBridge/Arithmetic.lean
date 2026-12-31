module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arrays.Evaluation
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.Paste
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# A concrete array presentation for bare neutral registers

Registers: all neutral dimension-one rows.
Arrays: copies of a register.
Symmetries: all integral (bundle) isomorphisms of array rows.
Blocks: arrays on one register.
Tensor products: arrays on the product register.

The presentation may use **all** isomorphisms to the result array
for each operation. This does not change the valuation conditions
compared with using one chosen reindexing: any two such isomorphisms
differ by an allowed symmetry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Bare

open Filter _root_.Topology

open Arith

/-- Rank-one neutral register. -/
structure Reg (R : Arith) where
  row : Row R.B
  dim : row.dim = 1
  neutral : row.bdl.Neutral

variable {R : Arith}

instance [NeutralTensor R] : One (Reg R) :=
  ⟨⟨1, Row.dim_one, NeutralTensor.unit⟩⟩

instance [NeutralTensor R] : Mul (Reg R) :=
  ⟨fun A B => ⟨A.row * B.row, by rw [Row.dim_mul, A.dim, B.dim, one_mul],
    A.neutral.tensor B.neutral⟩⟩

def plus (A B : Row R.B) : Row R.B := (A.bdl_same B).sum

/-- Array of n+1 copies of register A. -/
def copies (A : Reg R) : ℕ → Row R.B
  | 0 => A.row
  | n+1 => plus A.row (copies A n)

theorem dim_copies (A : Reg R) (n : ℕ) :
    (copies A n).dim = (n : ℝ) + 1 := by
  induction n with
  | zero => simpa [copies] using A.dim
  | succ n ih =>
    rw [copies, plus, Row.dim_sum, A.dim, ih, Nat.cast_succ]
    ring

theorem neutral_copies (A : Reg R) (n : ℕ) : (copies A n).bdl.Neutral := by
  induction n with
  | zero => exact A.neutral
  | succ n ih => exact A.neutral.bip ih

def block (A : Reg R) (n m : ℕ) :
    (plus (copies A n) (copies A m)).Iso (copies A (m+1+n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact (Row.Iso.sumAssoc (A.row.bdl_same (copies A n))
      ((copies A n).bdl_same (copies A m))).trans
        ((Row.Iso.refl A.row).sum ih (A.row.bdl_same _))

variable [NeutralTensor R]

private def tensorRight (A B : Reg R) (m : ℕ) :
    (A.row * copies B m).Iso (copies (A * B) m) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    exact (Row.Iso.mulSum A.row (B.row.bdl_same (copies B m))).trans
      ((Row.Iso.refl (A.row * B.row)).sum ih ((A.row * B.row).bdl_same _))

theorem products (A B : Reg R) (n m : ℕ) :
    ∃ k, Nonempty ((copies A n * copies B m).Iso (copies (A * B) k)) := by
  induction n with
  | zero => exact ⟨m, ⟨tensorRight A B m⟩⟩
  | succ n ih =>
    obtain ⟨k, ⟨e⟩⟩ := ih
    exact ⟨k+1+m, ⟨(Row.Iso.sumMul (A.row.bdl_same (copies A n)) (copies B m)).trans
      (((tensorRight A B m).sum e (Row.bdl_same ..)).trans (block ..))⟩⟩

/-- Concrete presentation (arrays indexed by register and number-of-copies minus one).
Copy counts in symmetries, sums and tensors are automatic by dimension. -/
def arrays (R : Arith) [NeutralTensor R] : Arrays R.B where
  ι := Reg R × ℕ
  nonempty := ⟨(1, 0)⟩
  row i := copies i.1 i.2
  sym _ := True
  sum {i j k} _ _ := i.1 = k.1 ∧ j.1 = k.1
  mul {i j k} _ := i.1 * j.1 = k.1
  products := by
    rintro ⟨A, n⟩ ⟨B, m⟩
    obtain ⟨k, ⟨e⟩⟩ := Bare.products A B n m
    exact ⟨(A * B, k), e, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Bare

/-!
# Arithmetic evaluations and SP's evaluation base

Supplement for Paper 1 realization RP and En (restriction argument
near start of "The state criterion"). Two parts:

* `bridge` applies the cover theorem: Restriction to arrays maps
  arithmetic evaluations onto the evaluation base.
* Using arithmetic evaluations to realize points of the base:
  completed evaluated spaces, sampling good points (in particular
  specializations) there. Evaluated displacement law and squared
  distance of any pair of good points are independent of the choice
  of arithmetic evaluation above a given base point.

Cf. SP, "Evaluation of local lengths", "Common Gaussian lift".
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arithmetic

open Geometry.Langlands

open Filter _root_.Topology

open Arith _root_.MeasureTheory

variable {R : Arith} [HaveSun] [Full R]
variable (v : R.Place) (A : Arrays R.B)

/-- Restriction to bounded points on arrays. -/
def restrict : v.Eval → A.vals v.system :=
  A.eval v.allBounded

/-- Arithmetic evaluations cover the evaluation base.
For the fiber purity premise use `Place.Eval.pure`. -/
theorem bridge [∀ e : v.Eval, e.system.Pure] :
    letI := borel (A.vals v.system)
    Covers (restrict v A) v.law (A.rank v.system) :=
  A.covers_eval v.allBounded

theorem coord_restrict (e : v.Eval) {i} (x : A.Pt v.system i) :
    (restrict v A e).val ⟨i, x⟩ = rk (v.sections.rep x.val e) := rfl

omit [Full R] in
/-- Bounded points map densely into the complete evaluated metric space. -/
theorem dense (e : v.Eval) (i) :
    DenseRange (fun x : A.Pt v.system i => v.sections.rep x.val e) := by
  refine Dense.mono ?_ (e.denseRange_pt (A.row i))
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.pt, x.isScalarBound_pt⟩, x.rep_pt e⟩

/-- Directed gap in the evaluated system is given by the valuation. -/
theorem gap_rep (e : v.Eval) {i} (x y : A.Pt v.system i) (t : ℝ) :
    gap (v.sections.rep y.val e) (shift (v.sections.rep x.val e) t) =
      (restrict v A e).val ⟨i, y.join (x.tr t)⟩ - (restrict v A e).val ⟨i, x.tr t⟩ := by
  rw [gap_eq, coord_restrict, coord_restrict]
  have hx := v.allBounded x.bd
  have hy := v.allBounded y.bd
  rw [← hx.rep_shift t, ← hy.rep_sup (hx.shift t)]
  rfl

omit [Full R] in
/-- A good point is sampled in the evaluated space as the limit from bounded clippings. -/
theorem clip (e : v.Eval) {B : Row R.B} {x : v.system B} (hx : v.sections.Good x) :
    Tendsto (fun t => v.sections.rep (chop 0 x t) e) atTop
      (𝓝 (v.sections.rep x e)) := by
  simp_rw [(v.sections.good_zero _).rep_chop hx]
  exact tendsto_chop ..

section Congr

variable {e e' : v.Eval} (h : restrict v A e = restrict v A e')
  {i : A.ι} {x y : v.system (A.row i)}
include h

private lemma rank_congr (hx : v.sections.Good x) :
    rk (v.sections.rep x e) = rk (v.sections.rep x e') := by
  refine tendsto_nhds_unique_of_frequently_eq
    ((BTMetric.continuous_rk.tendsto _).comp (clip v e hx))
    ((BTMetric.continuous_rk.tendsto _).comp (clip v e' hx)) ?_
  apply Eventually.frequently
  exact .of_forall fun t => congrArg
    (fun z => z.val ⟨i, ⟨chop 0 x t, isScalarBound_chop ..⟩⟩) h

theorem law_congr (hx : v.sections.Good x) (hy : v.sections.Good y) :
    displacement (v.sections.rep x e) (v.sections.rep y e) =
    displacement (v.sections.rep x e') (v.sections.rep y e') := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro t
  rw [callPayoff_displacement]
  simp_rw [← hx.rep_shift, gap, ← hy.rep_inf (hx.shift t)]
  rw [rank_congr v A h hy, rank_congr v A h (hy.inf (hx.shift t))]

theorem dist_sq_congr (hx : v.sections.Good x) (hy : v.sections.Good y) :
    dist (v.sections.rep x e) (v.sections.rep y e) ^ 2 =
    dist (v.sections.rep x e') (v.sections.rep y e') ^ 2 := by
  simp_rw [dist_eq_d₂, ← integral_sq_displacement, law_congr v A h hx hy]

end Congr

variable [EvalRank]

/-- Compatibility with specialization: good, samples to evaluated specialization,
which is the limit in the evaluated space of the samples of specializations
of the generic clippings (these specializations are bounded). -/
theorem specialization (e : v.Eval) {B : Row R.B} (x : R.generic B) :
    v.sections.Good (v.canSun x) ∧
    v.sections.rep (v.canSun x) e = e.canSun x ∧
    (∀ t, IsScalarBound 0 (v.canSun (chop 0 x t))) ∧
    Tendsto (fun t => v.sections.rep (v.canSun (chop 0 x t)) e) atTop
      (𝓝 (e.canSun x)) := by
  have rep (x : R.generic B) : v.sections.rep (v.canSun x) e = e.canSun x :=
    v.canSpec.rep_app e x
  refine ⟨v.canSpec.good_app x, rep x, fun t => ?_, ?_⟩
  · obtain ⟨r, l, u⟩ := isScalarBound_chop 0 x t
    have lo := v.canSun.monotone _ l
    have hi := v.canSun.monotone _ u
    rw [v.canSun.map_shift, v.canSun.map_zero] at lo hi
    exact ⟨r, lo, hi⟩
  · simp_rw [rep]
    have lip := LipschitzWith.of_dist_le_mul (K := 1) (f := fun z : R.generic B => e.canSun z)
      (fun x y => by simpa using e.canSun.dist_le x y)
    exact (lip.continuous.tendsto _).comp (tendsto_chop 0 x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge.Arithmetic
