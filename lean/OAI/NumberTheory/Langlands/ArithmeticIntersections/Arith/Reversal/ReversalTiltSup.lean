module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Reflection formula for finite intersection tilts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

open scoped NNReal

variable (A : R.Bundle) (J : List (ℝ≥0 × A.Cut))

private theorem bonus (U : A.Cut) :
    (J.map (fun p => (p.1 : ℝ) * S.rank (r.cut p.2 ⊓ r.cut U).obj)).sum =
    (J.map (fun p => (p.1 : ℝ))).sum * (A.rank - R.rank U.obj) +
      (J.map (fun p => (p.1 : ℝ) * R.rank (p.2 ⊓ U).obj)).sum -
      (J.map (fun p => (p.1 : ℝ) * R.rank p.2.obj)).sum := by
  induction J with
  | nil => simp
  | cons p J ih =>
    simp only [List.map_cons, List.sum_cons]
    have e : R.rank (p.2 ⊔ U).obj =
        R.rank p.2.obj + R.rank U.obj - R.rank (p.2 ⊓ U).obj :=
      eq_sub_of_add_eq (rk_sup_add_rk_inf p.2 U)
    rw [ih, ← cut_sup, rank_cut, e, show R.rank A.gen = A.rank from rfl]
    ring

private theorem sub_iSup {ι : Type} (f : ι → EReal) (a : ℝ) :
    (⨆ i, f i) - ↑a = ⨆ i, f i - ↑a := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [EReal.sub_le_iff_le_add (by simp) (by simp), iSup_le_iff, iSup_le_iff]
  exact forall_congr' (fun i => (EReal.sub_le_iff_le_add (by simp) (by simp)).symm)

theorem tiltSup (x : ℝ) :
    let y := (J.map (fun p => (p.1 : ℝ))).sum - x
    (r.bundle A).tiltSup (J.map (fun p => (p.1, r.cut p.2))) x =
      A.tiltSup J y -
        ↑(A.deg + (J.map (fun p => (p.1 : ℝ) * R.rank p.2.obj)).sum - y * A.rank) := by
  dsimp only
  unfold Bundle.tiltSup
  erw [sub_iSup, ← (r.cut_surjective (P := A.gen)).iSup_comp]
  refine iSup_congr fun U => ?_
  simp only [List.map_map, Function.comp_def]
  erw [d_cut, r.bonus A J U, rank_cut, show R.rank A.gen = A.rank from rfl]
  simp only [show ∀ (x : EReal) (a : ℝ), x - ↑a = x + ↑(-a) from
    fun x a => by rw [EReal.coe_neg]; rfl, add_assoc, ← EReal.coe_add]
  congr 2
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
