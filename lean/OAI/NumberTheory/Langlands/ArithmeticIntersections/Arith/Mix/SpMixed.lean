module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpAxes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Mixed cylinder estimates from sheets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open scoped Ac

variable {R : Arith} {v : R.Place}

variable {a b : ℝ} {C S : R.Bundle}

theorem killed_gap (U V : Sb (v.reduce a b S.obj)) :
    v.Killed (width a b) (V.proj.push U).obj :=
  ((v.killed_reduce ..).of_epic V.proj_epic).of_monic (V.proj.push U).incl_monic

theorem trace_gap [TraceKit R] (e : v.Eval) (U V : Sb (v.reduce a b S.obj)) {d}
    (hd : 0 ≤ d) :
    e.trace (V.proj.push U).obj d ≤ S.rank * d := by
  refine (e.trace_le_of_monic (V.proj.push U).incl_monic d).trans
    ((e.trace_le_of_epic V.proj_epic d).trans ?_)
  rw [e.trace_reduce]
  refine (e.trace_mono _ (min_le_left ..)).trans ?_
  rw [e.trace_bundle S, max_eq_left hd]

variable {s : Specialization v} [s.Good] [SlopeTensor R] [EvalRank]

namespace Axes

variable {W : R.C} {c : C.Cut → Sb W} {r : Sb (v.reduce a b S.obj) → Sb W}
  (f : Axes s a b C S c r)
variable (h : Sheets s) (e : v.Eval)

include f h

theorem of_ge {Y Z} (hle : Z ≤ Y) (U V) :
    e.gap (c Y ⊓ r U) (c Z ⊔ r V) = (rk Y - rk Z) * e.gap U V := by
  obtain ⟨p⟩ := h C (width a b + 1)
  rw [f.model_gap p (lt_add_one _), p.of_ge e (killed_gap U V) (lt_add_one _) hle,
    e.gap_length (v.isLocal_reduce ..) U]

theorem upper (Y Z U V) :
    e.gap (c Y ⊓ r U) (c Z ⊔ r V) ≤ gap Y Z * e.gap U V := by
  obtain ⟨p⟩ := h C (width a b + 1)
  rw [f.model_gap p (lt_add_one _), e.gap_length (v.isLocal_reduce ..) U]
  exact p.upper e (killed_gap U V) (lt_add_one _) Y Z

theorem win {d} (hd : 0 < d) (Y Z U V) :
    e.winGap s C d Y Z * e.gap U V - d * C.rank * S.rank ≤
      e.gap (c Y ⊓ r U) (c Z ⊔ r V) := by
  obtain ⟨D, hD⟩ := exists_gt (max d (width a b))
  obtain ⟨p⟩ := h C D
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hD
  rw [f.model_gap p h₂, e.gap_length (v.isLocal_reduce ..) U]
  refine (sub_le_sub_left ?_ _).trans (p.lower e (killed_gap U V) h₂ hd h₁.le Y Z)
  rw [mul_comm d, mul_assoc, mul_comm d]
  exact mul_le_mul_of_nonneg_left (trace_gap e U V hd.le) (R.rank_nonneg _)

open Filter Topology

theorem lower (Y Z U V) :
    e.tanGap s C Y Z * e.gap U V ≤ e.gap (c Y ⊓ r U) (c Z ⊔ r V) := by
  have ht : Tendsto (fun d => e.tanGap s C Y Z * e.gap U V - d * C.rank * S.rank)
      (𝓝[>] 0) (𝓝 (e.tanGap s C Y Z * e.gap U V)) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := e.tanGap s C Y Z * e.gap U V)).sub
      ((hid.mul_const C.rank).mul_const S.rank)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  refine le_trans (sub_le_sub ?_ le_rfl) (f.win h e hd Y Z U V)
  exact mul_le_mul_of_nonneg_right (e.tanGap_le_win s C hd ..)
    (e.gap_nonneg (v.isLocal_reduce ..) ..)

theorem laws : SpCylLaws s a b C S c r where
  isLocal := f.is_local
  col_mono := f.col_mono
  col_bot := f.col_bot
  col_top := f.col_top
  row_mono := f.row_mono
  row_bot := f.row_bot
  row_top := f.row_top
  lower := f.lower h
  upper := f.upper h
  win := f.win h
  specialized e Y Z U V hle := by
    rw [f.mixed, ← (h.left a b C S).mixed, inf_comm, sup_comm]
    exact (h.right a b S C).of_ge h e hle (s.sp a b C Y) (s.sp a b C Z)

end Axes

theorem Sheets.family (h : Sheets s) (a b) (C S : R.Bundle) : SpCylFamily s a b C S where
  col := (stdAxes s a b C S).laws h
  natural := h.natural C S
  left := (h.left a b C S).laws h
  right := (h.right a b C S).laws h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix
