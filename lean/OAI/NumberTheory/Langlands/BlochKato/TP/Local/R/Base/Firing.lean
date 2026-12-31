module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Fired
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Wrap
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Linear

/-!
# Wrapping spectator widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


def firing : B.Firing where
  high a := B.S.bed.Wrap {a.x,a.y}
  hot := Bed.Wrap.hot
  sub := by
    intro a d hd
    exact hd.sub_seam (B.loom 1).ok (by simp) (by simp)

theorem linear : B.Linear := by
  intro a e he d hd
  have tr : JS.Track (B.F 1) (B.tick a.x) {a.cut e} d :=
    ⟨B.tick_reg a he _ _,B.pos 1,fun _ _ ht => B.finite a he _ _ ht,
     fun u _ ht => B.warm a he _ ht (B.hot_sub_tick a hd u) _ zero_lt_one⟩
  refine ⟨(B.E.length (B.H a e 1 1 d)).toReal,ENNReal.toReal_nonneg,fun u _ ht => ?_⟩
  have h := tr.len_shift ((B.g.clock 1).speed _) ht (-u)
  rw [map_neg,sub_neg_eq_add] at h
  rw [mul_comm,← ENNReal.ofReal_toReal (B.finite a he _ _ ht)]
  exact le_of_eq (congrArg ENNReal.ofReal h)

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
