module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! The star law written with leaves indexed explicitly.

In this module `s : Star m` determines a shape (ignore its weights).
`total f s a`, `a` variable weights, is ∑ᵢ aᵢRᵢ. We make sense of
this without assuming associativity of arbitrary flag addition:
the weighted external sum distributes over addition
of coefficient vectors. For a coordinate vector it is the cylinder
`Rᵢ` from leaf i. Thus also unambiguous as addition of scaled Rᵢ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Star

open scoped NNReal

variable {m : ℕ}

def Leaf : ∀ {m}, Star m → Type
  | _, .skip s => s.Leaf
  | _, .one _ => Unit
  | _, .cons _ s => Option s.Leaf

instance leaves : ∀ {m} (s : Star m), Fintype s.Leaf
  | _, .skip s => leaves s
  | _, .one _ => inferInstanceAs (Fintype Unit)
  | _, .cons _ s => letI := leaves s; inferInstanceAs (Fintype (Option s.Leaf))

def index : ∀ {m} (s : Star m), s.Leaf → Fin m
  | _, .skip s => Fin.succ ∘ s.index
  | _, .one _ => fun _ => 0
  | _, .cons _ s => fun p => Option.elim p 0 (Fin.succ ∘ s.index)

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K]
  [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]
  {F : Frame c K} (f : Fin m → F.Flag c.bit) (s : Star m)

/-- Add the scaled leaves on the leaves product. -/
def blend : ∀ {m} (_ : Fin m → F.Flag c.bit) (s : Star m),
    (s.Leaf → ℝ≥0) → F.Flag (s.wire c)
  | _, f, .skip s => blend (f ∘ Fin.succ) s
  | _, f, .one _ => fun a => (f 0).scale (a ())
  | _, f, .cons _ s => fun a => F.pack _ _ ((f 0).scale (a none))
      (blend (f ∘ Fin.succ) s (a ∘ some))

/-- Similarly the cylinder from leaf i. -/
def stem : ∀ {m} (_ : Fin m → F.Flag c.bit) (s : Star m),
    s.Leaf → F.Flag (s.wire c)
  | _, f, .skip s => stem (f ∘ Fin.succ) s
  | _, f, .one _ => fun _ => f 0
  | _, f, .cons _ s => fun i =>
      Option.elim i (F.left _ _ (f 0))
        (fun j => F.right _ _ (stem (f ∘ Fin.succ) s j))

variable (a b : s.Leaf → ℝ≥0)

/-- Weighted external sum, on center × leaves. -/
def total := F.right c.bit _ (blend f s a)

/-- Rᵢ: cylinder on center × leaves. -/
def sprig (i : s.Leaf) := F.right c.bit _ (stem f s i)

theorem blend_add : blend f s (a+b) = blend f s a + blend f s b := by
  have e (x : F.Flag c.bit) (u v : ℝ≥0) :
      x.scale (↑(u+v) : ℝ) = x.scale u + x.scale v :=
    Score2.toScore_injective (Score.scale_add _ u.2 v.2)
  induction s with
  | skip _ ih => exact ih ..
  | one => exact e ..
  | cons w s ih =>
    exact (congrArg₂ (F.pack c.bit (s.wire c))
      (e (f 0) (a none) (b none)) (ih (f ∘ Fin.succ) (a ∘ some) (b ∘ some))).trans
      (Frame.pack_add ..)

theorem blend_zero : blend f s 0 = 0 := by
  have e (x : F.Flag c.bit) : x.scale 0 = 0 := Score2.toScore_injective (Score.scale_zero _)
  induction s with
  | skip _ ih => exact ih ..
  | one => exact e ..
  | cons w s ih =>
    change F.pack _ _ ((f 0).scale 0) (blend _ _ 0) = _
    erw [ih, e, F.pack_zero_zero]
    rfl

theorem total_add : total f s (a+b) = total f s a + total f s b := by
  unfold total
  simp only [← Frame.zero_pack, ← Frame.pack_add, blend_add]
  have z : (0 : F.Flag c.bit) + 0 = 0 := Score2.toScore_injective (zero_add _)
  rw [z]

omit [TensorMeasured K] in
private theorem bare {X : PureWire c} (a : ℝ) : (0 : F.Flag X).scale a = 0 :=
  Score2.toScore_injective (Score.zero_scale a)

variable {X Y : PureWire c}

private theorem west (x : F.Flag X) (r : ℝ) :
    F.pack X Y (x.scale r) 0 = (F.left X Y x).scale r := by
  rw [← Frame.pack_zero, ← Frame.pack_scale, bare]

private theorem east (y : F.Flag Y) (r : ℝ) :
    F.pack X Y 0 (y.scale r) = (F.right X Y y).scale r := by
  rw [← Frame.zero_pack, ← Frame.pack_scale, bare]

theorem blend_at (i : s.Leaf) (h : ∀ j, j ≠ i → a j = 0) :
    blend f s a = (stem f s i).scale (a i) := by
  induction s with
  | skip _ ih => exact ih _ _ _ h
  | one => cases i; rfl
  | cons w s ih =>
    simp only [blend]
    cases i with
    | none =>
      have z : a ∘ some = 0 := funext fun j => h _ (by intro he; cases he)
      erw [z, blend_zero]
      exact west _ _
    | some i =>
      erw [h none (by intro he; cases he),
        ih (f ∘ Fin.succ) (a ∘ some) i (fun j ne => h _ (fun e => ne (Option.some.inj e)))]
      have z : (f 0).scale 0 = 0 := Score2.toScore_injective (Score.scale_zero _)
      rw [NNReal.coe_zero, z]
      exact east _ _

theorem total_at (i : s.Leaf) (h : ∀ j, j ≠ i → a j = 0) :
    total f s a = (sprig f s i).scale (a i) := by
  rw [total, blend_at _ _ _ i h, ← Frame.zero_pack]
  exact east ..

private theorem useWeights
    (P : (X : PureWire c) → Control c.bit X → F.Flag X → ℝ → Prop)
    (v : Fin m → ℝ)
    (h : ∀ t : Star m, P _ (t.gate c) (t.score F f) (t.cost v)) :
    P _ (s.gate c) (blend f s a) (∑ i, (a i : ℝ)^2 * v (s.index i)) := by
  induction s generalizing P with
  | skip s ih => exact ih (f ∘ Fin.succ) a P (v ∘ Fin.succ) fun t => h (.skip t)
  | one =>
    change P _ _ _ (∑ _ : Unit, (a () : ℝ)^2 * v 0)
    erw [Fintype.sum_unique]
    exact h (.one (a ()))
  | cons w s ih =>
    let g (i : Option s.Leaf) := (a i : ℝ)^2 * v ((cons w s).index i)
    change P _ _ _ (∑ i, g i)
    erw [Fintype.sum_option]
    exact ih (f ∘ Fin.succ) (a ∘ some)
      (fun X k x z => P _ ((Control.add c).both k)
        (F.pack _ _ ((f 0).scale (a none)) x) (g none + z))
      (v ∘ Fin.succ) (fun t => h (.cons (a none) t))

variable {f} {h : F.Law}

def turn (s : Star m) (h : F.Law) :=
  carry (h.control (s.gate c)).toIsoA

theorem moves (r : MotionLaw h f) :
    dist (total f s a) (turn s h (total f s a)) ^ 2 =
    ∑ i, (a i : ℝ)^2 * motion h (Control.add c) (f (s.index i)) :=
  useWeights f s a (fun _ k x z => motion h k x = z) _ r

theorem sprig_moves (r : MotionLaw h f) (i : s.Leaf) :
    dist (sprig f s i) (turn s h (sprig f s i)) ^ 2 =
    motion h (Control.add c) (f (s.index i)) := by
  classical
  let a : s.Leaf → ℝ≥0 := Pi.single i (1 : ℝ≥0)
  have one : a i = 1 := Pi.single_eq_same ..
  have e : total f s a = sprig f s i := by
    rw [total_at _ _ _ i (fun _ ne => Pi.single_eq_of_ne ne _),
      one, NNReal.coe_one]
    exact Score2.toScore_injective (Score.scale_one _)
  rw [← e, moves s a r, Finset.sum_eq_single i]
  · rw [one, NNReal.coe_one, one_pow, one_mul]
  · intro j _ ne; simp [a, Pi.single_eq_of_ne ne]
  · simp

/-- The weighted motion assertion in Recovery of charges. -/
theorem recovery_motion {x : Fin m → Assignment F} (r : Recovered h x) :
    let flags := fun i => (x i).flag c.bit
    let W := total flags s a
    let R := sprig flags s
    let T := turn s h
    dist W (T W) ^ 2 = (∑ i, (a i : ℝ)^2 * dist (R i) (T (R i)) ^ 2) ∧
    Real.log 2 * (∑ i, (a i : ℝ)^2) ≤ dist W (T W) ^ 2 := by
  dsimp only
  rw [moves s a r.motionLaw]
  refine ⟨by simp only [sprig_moves s r.motionLaw], ?_⟩
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (r.bound (s.index i)) (sq_nonneg _)

theorem star_mass : (s.wire c).mass = 1 := by
  induction s with
  | one => exact c.mass_bit
  | skip _ ih => exact ih
  | cons _ s ih => simp [wire, ih]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Star
