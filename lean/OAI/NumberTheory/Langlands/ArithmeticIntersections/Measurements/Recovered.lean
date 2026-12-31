module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Star
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Recovered families

Recovery conclusions on a frame. The Star recursion specifies products,
weights, controlled gates, and external sums of flags without an arbitrary
fold convention. Leaves are any nonempty subfamily, in order. (Reordering
merely relabels by a permutation, carried by the symmetric frame structure;
an empty family would give zero on both sides.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped NNReal

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] {F : Frame c K}

def Frame.Law.control (h : F.Law) {C X : PureWire c} (g : Control C X) :
    F.Iso (C.tensor X) (C.tensor X) :=
  h.moveIso (.refl _) g.perm

variable [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]

/-- Squared movement of a right active flag under a controlled gate. -/
def motion (h : F.Law) {C X : PureWire c} (g : Control C X) (f : F.Flag X) : ℝ :=
  let r := F.right C X f
  dist r (carry (h.control g).toIsoA r) ^ 2

/-- Cost at one leaf (rank-one bit wires). -/
def Assignment.cost (x : Assignment F) (h : F.Law) : ℝ :=
  motion h (Control.add c) (x.flag c.bit)

/-- Star test flag, using one bit flag at each leaf. -/
def Star.score (F : Frame c K) :
    ∀ {m} (s : Star m), (Fin m → F.Flag c.bit) → F.Flag (s.wire c)
  | _, .skip s, f => score F s (f ∘ Fin.succ)
  | _, .one a, f => (f 0).scale a
  | _, .cons a s, f => F.pack _ _ ((f 0).scale a) (score F s (f ∘ Fin.succ))

/-- Exact weighted motion for any star. -/
def MotionLaw (h : F.Law) {m : ℕ} (f : Fin m → F.Flag c.bit) : Prop :=
  ∀ s : Star m, motion h (s.gate c) (s.score F f) =
    s.cost (fun i => motion h (Control.add c) (f i))

/-- Conclusions of recovery on a frame. -/
structure Recovered (h : F.Law) {m : ℕ} (x : Fin m → Assignment F) : Prop where
  gaussian (i : Fin m) : (x i).Gaussian 1
  injective : Function.Injective (fun i => (x i).flag c.bit)
  bound (i : Fin m) : Real.log 2 ≤ (x i).cost h
  motionLaw : MotionLaw h (fun i => (x i).flag c.bit)

variable {h : F.Law} {m : ℕ}

theorem MotionLaw.tail {f : Fin (m+1) → F.Flag c.bit} (hf : MotionLaw h f) :
    MotionLaw h (f ∘ Fin.succ) :=
  fun s => hf (.skip s)

/-- Specialize a star statement to one leaf. -/
theorem Star.single
    (P : (X : PureWire c) → Control c.bit X → F.Flag X → ℝ → Prop)
    (b : ℝ≥0) (f : Fin m → F.Flag c.bit) (k : Fin m → ℝ)
    (hp : ∀ s : Star m, P _ (s.gate c) (s.score F f) (s.cost k)) (i : Fin m) :
    P _ (Control.add c) ((f i).scale b) ((b : ℝ)^2 * k i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases (hp (.one b)) (fun j => ?_) i
    exact ih (f ∘ Fin.succ) (k ∘ Fin.succ) (fun s => hp (.skip s)) j

theorem MotionLaw.two {f : Fin m → F.Flag c.bit} (hf : MotionLaw h f)
    (a b : ℝ≥0) {i j : Fin m} (hij : i < j) :
    motion h ((Control.add c).both (Control.add c))
      (F.pack c.bit c.bit ((f i).scale a) ((f j).scale b)) =
      (a : ℝ)^2 * motion h (Control.add c) (f i) +
      (b : ℝ)^2 * motion h (Control.add c) (f j) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        exact Star.single
          (fun X g r v =>
            motion h ((Control.add c).both g) (F.pack c.bit X ((f 0).scale a) r) =
              (a : ℝ)^2 * motion h (Control.add c) (f 0) + v)
          b (f ∘ Fin.succ) (fun s => motion h (Control.add c) (f s.succ))
          (fun s => hf (.cons a s)) j
      | succ i => exact ih hf.tail (Fin.succ_lt_succ_iff.mp hij)

theorem MotionLaw.two_one {f : Fin m → F.Flag c.bit} (hf : MotionLaw h f)
    {i j : Fin m} (hij : i < j) :
    motion h ((Control.add c).both (Control.add c)) (F.pack c.bit c.bit (f i) (f j)) =
      motion h (Control.add c) (f i) + motion h (Control.add c) (f j) := by
  have e (z : F.Flag c.bit) : z.scale 1 = z := Score2.toScore_injective (Score.scale_one _)
  simpa only [NNReal.coe_one, e, one_pow, one_mul] using hf.two 1 1 hij

variable {x : Fin m → Assignment F}

theorem Recovered.motion_bound (hx : Recovered h x) (s : Star m) :
    s.cost (fun _ => Real.log 2) ≤
      motion h (s.gate c) (s.score F (fun i => (x i).flag c.bit)) := by
  rw [hx.motionLaw s]
  exact s.cost_mono hx.bound

theorem Recovered.two (hx : Recovered h x) {i j : Fin m} (hij : i < j) :
    2 * Real.log 2 ≤ motion h ((Control.add c).both (Control.add c))
      (F.pack c.bit c.bit ((x i).flag c.bit) ((x j).flag c.bit)) := by
  rw [two_mul, hx.motionLaw.two_one hij]
  exact add_le_add (hx.bound i) (hx.bound j)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
