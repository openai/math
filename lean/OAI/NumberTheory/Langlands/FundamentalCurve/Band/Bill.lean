module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Burn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-! # Width test for sum quotients -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [Abel C] {X Y : C} {p : Sb X} {q : Sb Y} {f : Mor X Y}

private theorem mono (h : f.Sends p q) :
    h.onQuot.Monic ↔ f.pull q = p := by
  rw [Mor.monic_iff_ker, ← p.proj_epic.pull_injective.eq_iff, ← Mor.ker_seq,
    h.proj_onQuot,Mor.ker_seq,Sb.ker_proj,Mor.pull_bot,Sb.ker_proj]

private theorem epi (h : f.Sends p q) :
    h.onQuot.Epic ↔ f.push ⊤ ⊔ q = ⊤ := by
  rw [Mor.epic_iff_range, ← p.proj_epic.range_seq,h.proj_onQuot,
    Mor.range_seq, ← q.proj_epic.pull_injective.eq_iff,Mor.pull_push,Sb.ker_proj,
    Mor.pull_top,Mor.push_top]

end

variable {R : Arith} {X Y : R.Bundle} {x a : X.Cut} {y b : Y.Cut}

private theorem clear_cost (hX : X.Neutral) (hx : X.Clear x) :
    R.rk (X.sat x).quot = X.rank - R.rank x.obj ∧ R.deg (X.sat x).quot = 0 := by
  have h := hx.asRat
  have e := h.d_eq.symm.trans hx
  rw [R.rk_quot,R.deg_quot,show R.deg X.obj = 0 from hX.deg,EReal.coe_eq_zero.mp e,
    ← X.rank_eq_rk, ← X.rank_fiber,h.fiber_sat, sub_self]
  exact ⟨rfl,rfl⟩

public theorem bill (f : Mor X.obj Y.obj)
    (hX : X.Neutral) (hY : Y.Neutral)
    (hx : X.Clear x) (hy : Y.Clear y) (hb : Y.Rational b)
    (hr : X.rank - R.rank x.obj = Y.rank - R.rank y.obj)
    (h : (X.map Y f).pull y = x) (k : (X.map Y f).pull b = a)
    (ht : R.rk (X.sat x ⊔ X.sat a).quot = 0)
    (hd : R.deg (X.sat x ⊔ X.sat a).quot = R.deg (Y.sat y ⊔ Y.sat b).quot) :
    f.pull (Y.sat y ⊔ Y.sat b) = X.sat x ⊔ X.sat a ∧
    f.push ⊤ ⊔ (Y.sat y ⊔ Y.sat b) = ⊤ := by
  subst x a
  obtain ⟨rx,dx⟩ := clear_cost hX hx
  obtain ⟨ry,dy⟩ := clear_cost hY hy
  rw [hy.asRat.sat_pull] at rx dx hd ht ⊢
  rw [hb.sat_pull] at hd ht ⊢
  have s : f.Sends (f.pull (Y.sat y)) (Y.sat y) := fun _ h => h
  have e := R.isIso_of_deg ((mono s).mpr rfl) (rx.trans (hr.trans ry.symm))
    (dy.trans dx.symm).le
  have w := (epi s).mp e.epic
  rw [← sup_assoc,w,top_sup_eq]
  have t : f.Sends (f.pull (Y.sat y) ⊔ f.pull (Y.sat b)) (Y.sat y ⊔ Y.sat b) := by
    suffices w : f.pull (Y.sat y) ⊔ f.pull (Y.sat b) ≤ f.pull (Y.sat y ⊔ Y.sat b) from
      fun _ h => w h
    exact sup_le (f.gc.monotone_u le_sup_left) (f.gc.monotone_u le_sup_right)
  have := R.rk_eq_zero.mp ht
  exact ⟨(mono t).mp (torsion_test ((epi t).mpr (by rw [← sup_assoc,w,top_sup_eq])) hd.symm),rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
