module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import Mathlib.Tactic.LinearCombination

/-!
# Reversal preserves evaluated gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

namespace Matches

open Place

variable {h} {e : v.Eval} {f : w.Eval} (m : h.Matches e f)
include m

variable {X : R.C} [IsTorsion X]

theorem len_torCut (hx : v.IsLocal X) (U : Sb X) :
    f.len (r.torCut U).obj = e.len X - e.len U.obj := by
  rw [← f.isState.iso (r.torCutObjIso U), m.len, e.len_exact hx U.short]
  abel

theorem gap_torCut (hx : v.IsLocal X) (U V : Sb X) :
    f.gap (r.torCut U) (r.torCut V) = e.gap V U := by
  rw [f.gap_eq ((h.local_tor X).mpr hx), ← torCut_inf,
    m.len_torCut hx, m.len_torCut hx, Eval.gap, inf_comm]
  abel

variable {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
  (A : R.Bundle) (U V : Sb (v.reduce a b A.obj))

theorem len_windowCut :
    f.len (h.windowCut had hbc A U).obj = A.rank * width a b - e.len U.obj := by
  have t := e.len_exact (v.isLocal_reduce ..) U.short
  rw [e.isState.reduce _ _ A] at t
  rw [← f.isState.iso (h.windowCutObjIso had hbc A U), m.len, t]
  abel

theorem gap_windowCut :
    f.gap (h.windowCut had hbc A U) (h.windowCut had hbc A V) = e.gap V U := by
  rw [f.gap_eq (w.isLocal_reduce ..), ← windowCut_inf, m.len_windowCut,
    m.len_windowCut, Eval.gap, inf_comm]
  abel

variable {A}

theorem value_lat (x : v.Lat A) :
    f.value (h.lat x) = -e.value x := by
  have k {x y : v.Lat A} (t : x ≤ y) :
      f.value (h.lat x) - f.value (h.lat y) = e.value y - e.value x := by
    have p := Lat.edge_difference t
    have := p.isLocal.isTorsion
    rw [e.value_sub p, f.value_sub ((h.lat_edge_iff x y).mpr p), m.len]
  have hx := k (show x ≤ x ⊔ 0 from le_sup_left)
  have hz := k (show 0 ≤ x ⊔ 0 from le_sup_right)
  rw [lat_zero, Eval.value_zero, Eval.value_zero] at hz
  linear_combination hx - hz

theorem disp_lat (x y : v.Lat A) :
    f.disp (h.lat x) (h.lat y) = e.disp y x := by
  apply Eval.disp_eq _ _ _ (e.integrable_disp ..)
  intro t
  have p : h.lat (BT.shift x (-t)) = BT.shift (h.lat x) t := by rw [lat_shift, neg_neg]
  have q : BT.shift (BT.shift x (-t) ⊓ y) t = BT.shift y t ⊓ x := by
    rw [shift_inf, inf_comm]; simp
  rw [e.call_disp, ← p, ← lat_sup, m.value_lat, m.value_lat, ← q, e.value_shift]
  have g := e.value_modular (BT.shift x (-t)) y
  rw [e.value_shift] at g
  linear_combination -g

end Matches

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
