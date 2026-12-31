module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Parse

/-! # Checking the driver equations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

open Spec.Word

private theorem allSniff {P V ι : Type} [Fintype ι] (F : Token P V → Prop)
    (i : ℕ) (v w z : V) (d e f : ℚ)
    (a b c : ι → Torsion.P → K0) :
    (∀ t ∈ (sniffWord i v w z d e f a b c).vars, F t) ↔
    ∀ j, F (.eval i v d (a j)) ∧ F (.eval i w e (b j)) ∧ F (.eval i z f (c j)) := by
  simp [sniffWord, vars_termsSum, mem_listOf]
  rw [forall_comm]
  simp [or_imp, forall_and]

private theorem all_nil {T : Type} (F : T → Prop) :
    (∀ t ∈ [], F t) ↔ True := by simp

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ}

variable {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  [AddCommGroup V] {b : Board C (Fin n) P V} {D : Desk b}
  {s : Setup P V} {m : Motor D s.h n}
variable {d : Ruler} {r : Token P V → Stencil (Fin n) D.R}

theorem driver_cab {q : Doc P V} (hq : DriverEq q) : ∀ t ∈ q.vars, t.cab := by
  cases hq <;>
    simp only [vars_diff, vars, List.forall_mem_append, List.forall_mem_singleton,
      all_nil, allSniff, Token.cab, and_self, implies_true]

namespace Trip

variable (tr : Trip s m d r)
include tr

private theorem valid_driver {q : Doc P V} (hq : DriverEq q)
    (hl : ∀ t ∈ q.vars, t.level ≤ n) :
    q.eval (fun t => (r t).total) = 0 := by
  cases hq <;>
    simp only [vars_diff, vars, List.forall_mem_append, List.forall_mem_singleton,
      all_nil, allSniff, Token.level, and_self, and_true,
      Nat.zero_le, true_and, forall_const, max_le_iff] at hl
  all_goals simp only [eval_diff_zero, eval_sniffWord, Spec.Word.eval, tr.scalar, Int.cast_one]
  case one => exact map_one _
  case add => exact map_add _ _ _
  case mul => exact map_mul _ _ _
  case identity => rw [tr.move _ hl]; exact Desk.Carriage.t_zero _
  case offset =>
    simp only [tr.move _ hl]
    exact Desk.Carriage.t_offset _ _
  case inverse =>
    simp only [tr.move _ hl]
    exact Desk.Carriage.t_inv _ _
  case correction =>
    simp only [tr.move _ hl, tr.correction _ hl]
    exact Desk.Carriage.t_comp _ _ _
  case tag => rw [tr.tag _ hl.1.1, tr.move _ hl.1.1, tr.eval _ hl.1.1, Motor.tag, mul_comm]
  case eval_add =>
    simp only [tr.eval _ hl.1]
    exact map_add _ _ _
  case eval_smul =>
    simp only [tr.eval _ hl.1]
    rw [map_smul, Algebra.smul_def]
  case eval_zero => rw [tr.eval _ hl.1]; exact Desk.Evaluator.zero _ _ _
  case eval_one => rw [tr.eval _ hl.1]; exact Desk.Evaluator.one _ _
  case eval_mul hf hg =>
    obtain ⟨⟨hi,_⟩,⟨_,hd⟩,_,he⟩ := hl
    simp only [tr.eval _ hi]
    exact Desk.Evaluator.mul _ _ hd he hf hg
  case sniff ha hb hc hm =>
    obtain ⟨⟨hi,hd⟩,⟨_,he⟩,_,hf⟩ := hl
    simp only [tr.eval _ hi]
    exact Desk.Evaluator.sniff _ _ _ hd he hf ha hb hc hm

theorem driver {q} (hq : DriverEq q) (hl : ∀ t ∈ q.vars, t.level ≤ n) :
    Checked r q :=
  .exact q (fun t ht => (tr.ticket t).thin (driver_cab hq t ht))
    (tr.valid_driver hq hl)
