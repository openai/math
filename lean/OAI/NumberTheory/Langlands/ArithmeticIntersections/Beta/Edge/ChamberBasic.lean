module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.ChamberDefs
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.JointJensenOnCurves

/-!
# Prescriptions and collars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open Rack Jensen BLine Filter Set Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype V] [IsAlgClosed K] {E : Edge K V}
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {g : Gens S (Parts K V)} {A : Row C} {i : Side}

lemma prescribe_const (E : Edge K V) (c : ℝ) : E.Prescribe (fun _ => c) :=
  ⟨fun _ => harmOn_const _, by
    simp only [mean, Function.comp_def, extend_const, ← Finset.sum_mul, E.sum, one_mul]⟩

variable {f h : Parts K V → ℝ}

lemma Prescribe.add (hf : E.Prescribe f) (hh : E.Prescribe h) :
    E.Prescribe (fun z => f z + h z) :=
  ⟨fun v => (hf.harm v).add (hh.harm v), by
    rw [hf.center, hh.center, mean, mean, mean, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_add, ← (hf.harm v _ (E.mem v)).extend_add (hh.harm v _ (E.mem v))]
    rfl⟩

lemma Prescribe.mul (hf : E.Prescribe f) (c : ℝ) :
    E.Prescribe (fun z => c * f z) :=
  ⟨fun v => (hf.harm v).const_mul c, by
    rw [hf.center, mean, mean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm, ← (hf.harm v _ (E.mem v)).extend_const_mul]
    rfl⟩

def split (E : Edge K V) (a : V → ℝ) : Parts K V → ℝ
  | none => ∑ v, E.weight v * a v
  | some (v, _) => a v

lemma prescribe_split (E : Edge K V) (a : V → ℝ) :
    E.Prescribe (E.split a) :=
  ⟨fun v => harmOn_const (a v), by
    simp only [mean, Function.comp_def, split, extend_const]⟩

omit [IsAlgClosed K] in
lemma expr_read {x : Parts K V → S A} (hx : Expr S E.Prescribe g x) (v : V) :
    Expr S (HarmOn (E.U v)) (pull g (read v)) (x ∘ read v) :=
  hx.restrict _ (fun h => h.harm v) (fun h => .var ⟨_, h, rfl⟩)

lemma collar_wpsh [CompleteSpace K] {U : Set (BLine K)} {G : Gens S K} (h : On S U G)
    {x : K → S A} (hx : Expr S (HarmOn U) G x) (i : Side) (y : S A) :
    WPSHOn U (fun z => i.gap (x z) y) := by
  have w := h.wpshOn hx y
  cases i
  · exact w
  · have eq z : Side.neg.gap z y = gap z y + (rk y - rk z) := by
      simp only [Side.neg_gap, gap, inf_comm]
      ring
    simp_rw [eq]
    intro p hp
    have hr := (hx.of_shift_imp (fun hf => hf p hp)).harmAt (fun hg => h.rank hg p hp)
    exact (w p hp).add ((harmAt_const _).sub hr).wpshAt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
