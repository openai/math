module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.FullSub.FullSubExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalComplete
public import OAI.CategoryTheory.Langlands.Skew.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Starting window model from a place

No centrality assumption.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open Skew Depths MeasureTheory Filter
open scoped Ac Topology


variable {R : Arith} (v : Place R)

theorem Eval.skew_profile {v : Place R} (e : v.Eval) (X : v.Tors) (t : ℝ) :
    e.length.profile X t = e.slope (v.forget X) t := by
  have := SlopeWork.bound e
  rw [Eval.slope, ← SlopeWork.compat e X]
  rw [((e.length.hasDerivWithinAt_h X (le_max_right t 0)).mono
    Set.Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi _)]
  unfold Length.profile
  rw [max_assoc, max_self]

variable [SlopeTensor R]

def skewData : ModelData v.Tors where
  Ω := v.Eval
  μ := v.law
  ev := Eval.length
  continuous X := Eval.continuous_len v (v.forget X)
  mean X := by exact v.integral_len (v.forget_local X)
  torsion X := by
    obtain ⟨t, ht⟩ := v.forget_local X
    exact ⟨t, (v.killed_forget ht.1 X).mp ht⟩
  balanced e := (SlopeWork.bound e).toBalanced
  bound X := by
    obtain ⟨A, _, ha, hf⟩ := R.cover' (v.forget X)
    let : IsBundle A := ⟨ha⟩
    refine ⟨(Bundle.of A).rank, fun e t => ?_⟩
    rw [SlopeWork.compat, mul_comm, ← e.trace_bundle]
    exact e.trace_le_of_epic hf _
  product e X Y t := by
    simp only [e.skew_profile]
    exact e.slope_tensor _ _ _
  I d := ⟨v.tail d (tUnit R.C), v.isLocal_reduce ..⟩
  i_len e d := by
    change e.len (v.reduce (-d) 0 (tUnit R.C)) = _
    simp [width]
  drop h := v.tailDrop h _
  drop_seq h k := v.tailDrop_trans h k _
  drop_epic h := v.tailDrop_epic h _
  drop_ker h := by
    ext x
    exact v.tailDrop_exact h _ x
  χ d X := v.tailUnit d (v.forget X)
  χ_epic d X := (v.isTail_unit d (v.forget X)).epic
  χ_ker d X := by
    ext x
    exact (v.isTail_unit d (v.forget X)).exact x
  χ_nat d _ _ f := v.tailUnit_nat d (v.forget.map f)
  χ_triangle d X Y := v.tailUnit_triangle d (v.forget X) (v.forget Y)
  χ_drop h X := v.tailUnit_drop h (v.forget X)

def skewModel : Model where
  C := v.Tors
  w := v.skewData

theorem skew_rational : QLinear v.skewModel.C :=
  inferInstanceAs (QLinear v.Tors)

theorem skew_complete [Complete R] : LengthComplete v.skewModel.C :=
  inferInstanceAs (LengthComplete v.Tors)

def skewShift (t : ℝ) : Shift v.skewModel where
  F := v.shiftT t
  eqv := by
    constructor
    · intro X Y h
      exact (v.shift_isEquiv t).full (X := v.forget X) (Y := v.forget Y) h
    · intro X Y
      exact (v.shift_isEquiv t).faithful (X := v.forget X) (Y := v.forget Y)
    · intro X
      exact ⟨v.shiftT (-t) X, ⟨v.torsSub.liftIso
        ((v.shiftMul (neg_add_cancel t) (v.forget X)).trans (v.shiftUnit _))⟩⟩
  length e X := by
    change v.Eval at e
    let L := v.lineBundle t
    let Y : v.Tors := ⟨L.obj ⊗ₒ v.forget X, (v.forget_local X).tensor_left _⟩
    calc
      _ = e.length Y := e.length.iso (v.torsSub.liftIso (tBraid _ _))
      _ = L.rank * _ := e.len_tensor L (v.forget_local X)
      _ = _ := by rw [show L.rank = 1 from R.rank_unit, one_mul]; rfl
  swap X Y := v.torsSub.liftIso (tSwapRight _ _ _)
  natural f g := tSwapRight_nat (v.forget.map f) (aid _) (v.forget.map g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
