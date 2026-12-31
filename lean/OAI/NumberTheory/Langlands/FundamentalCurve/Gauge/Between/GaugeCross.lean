module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq

/-!
# Detecting crossed gauges

A shortcut for O10 rigidity. The probe using gauge `g` on the torsion quotient
of gauge `h` distinguishes tangents where `h` has strictly larger depth from
those where `g` has at least as large depth.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith

variable {R S : Arith} [SlopeTensor S] {g h : Gauge R}
    {i : TMap R S} {v : S.Place} {e : v.Eval} {s t u w : ℝ}
    (hi : ∀ A, S.rank (i.g A) = R.rank A)

include hi

theorem Between.probe_pos (hg : g.Between i e s t) (hh : h.Between i e u w)
    (ht : 0 ≤ t) (htu : t < u) :
    0 < e.slope (i.c (g.probe h.U.quot)) 0 := by
  obtain ⟨a, hta, hau⟩ := exists_between htu
  have ha := ht.trans_lt hta
  have hs := hg.le_probe hi h.U.quot ht hta.le
  rw [hh.slope_quot hi ha.le hau] at hs
  exact pos_of_mul_pos_left
    ((mul_pos (mul_pos g.pos h.pos) (sub_pos.mpr hta)).trans_le hs) ha.le

theorem Between.probe_le_zero (hg : g.Between i e s t) (hh : h.Between i e u w)
    (hs : 0 ≤ s) (hws : w ≤ s) :
    e.slope (i.c (g.probe h.U.quot)) 0 ≤ 0 :=
  (hg.probe_le hi h.U.quot hs).trans (mul_nonpos_of_nonneg_of_nonpos g.pos.le
    ((e.slope_anti _ hws).trans ((e.done_iff ..).mp hh.upper).le))

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
