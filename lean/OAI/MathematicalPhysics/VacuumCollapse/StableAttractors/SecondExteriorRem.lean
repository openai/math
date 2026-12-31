module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Soft Hessian anchoring estimates

In `Station.soft`, near the marked ray we want to compare second spatial
jets of the (aligned metric) **Taylor remainders** of two solutions.
High-order control of metric differences gives low-order control of
remainder differences with a power gain in distance from the ray
(`rem_gain` for Dom, `Station.softRem_close` for convergence).

In Carve we only appeal to this on a tiny inner ball! Elsewhere we
use a trivial estimate by bounding separately metric and Taylor
polynomial differences (`rem_pointwise`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Surgery

open Set Filter
open scoped Topology

open Cyl ER

lemma eval_sub {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {N : ℕ} (s t : Tape ι F N) : (s-t).eval = s.eval - t.eval := by
  funext y
  simp only [Tape.eval, HTape.eval, Tape.part, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

variable {c : Source.Config}
local notation "q" => (4*c.N+2 : ℕ)

lemma anchors (S : Station c) (t) (hg : CAt q (S.softG t) 0) :
    CAt q (S.softRem t) 0 ∧ tape q (S.softRem t) 0 = 0 := by
  have he := (S.softJet t).cAt_eval (k := q) 0
  refine ⟨hg.sub he, (tape_sub hg he).trans ?_⟩
  unfold Station.softJet
  rw [Tape.tape_eval (tape_symm hg), sub_self]

variable {S T : ℋ (Station c)} {t : ℋ ℝ} {s : ℋ ℝ} {x : ℋ (X 3)}

lemma rem_pointwise {k : ℕ∞} (hx : Ev (‖x‖ ≤ 0.01))
    (hj : ordinary.Dom (S.softJet t - T.softJet t) s)
    (hd : ordinary.Sym k (S.softG t - T.softG t) x 1 s) :
    ordinary.Sym k (S.softRem t - T.softRem t) x 1 s := by
  have hb : ordinary.Dom x 1 := by
    apply Gauge.Dom.of_le; evt [hx]; exact hx.trans (by norm_num)
  apply (hd.sub (hj.sym_eval hb)).congr
  evt []
  rw [eval_sub]
  unfold Station.softRem
  exact .of_forall fun _ => sub_sub_sub_comm ..

lemma rem_gain (hx : Ev (‖x‖ ≤ 0.01)) (h0 : Ev (CAt q (T.softG t) 0))
    (hd : ∀ y : ℋ (X 3), Ev (‖y‖ ≤ ‖x‖) → ordinary.Sym q (S.softG t - T.softG t) y 1 s) :
    ordinary.Sym 2 (S.softRem t - T.softRem t) x 1 (s * ‖x‖ ^ (3*c.N)) := by
  have hc := hd 0 (by evt []; simp)
  have hp (y : ℋ (X 3)) (hy : Ev (‖y‖ ≤ ‖x‖)) :=
    rem_pointwise (by evt [hx, hy]; exact hy.trans hx) (hc.tape_difference h0) (hd y hy)
  have g : ordinary.Savings q (S.softRem t - T.softRem t) 0 s ‖x‖ := by
    apply Gauge.Savings.tape_zero
    evt [hc.uc.ev_nat, h0] with hc h0
    have ha : CAt q (S.softG t) 0 := by
      simpa only [Pi.sub_apply, sub_add_cancel] using hc.add h0
    obtain ⟨ra, ea⟩ := anchors _ _ ha
    obtain ⟨rb, eb⟩ := anchors _ _ h0
    exact ⟨ra.sub rb, (tape_sub ra rb).trans (by rw [ea, eb, sub_self])⟩
  refine g.move (y := x) (.of_le (by evt []; simp)) (fun z hz => hp z ?_) _ _ (by norm_cast; omega)
  evt [hz]
  simpa only [sub_zero] using norm_sub_le_of_mem_segment hz

/-- Uniform remainder estimate at bounded offsets from the ray when the aligned metric
is close through high order there. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.softRem_close (hx : Ev (‖x‖ ≤ 0.01))
    (h : ∀ y : ℋ (X 3), Ev (‖y‖ ≤ 0.01) → ∀ l : List (Fin 3), l.length ≤ q →
      Ev (CAt q (S.softG t) y ∧ CAt q (T.softG t) y) ∧
      Cv (pds l (S.softG t) y - pds l (T.softG t) y) 0)
    {ε : ℝ} (he : 0 < ε) :
    Ev (dist (tape 2 (S.softRem t) x) (tape 2 (T.softRem t) x) ≤ ε * ‖x‖ ^ (3*c.N)) := by
  obtain ⟨s, cv, hb⟩ := Spillover.tiny
    (fun s => ∀ y, ‖y‖ ≤ 0.01 → ‖tape q (S.softG t) y - tape q (T.softG t) y‖ ≤ |s|)
    (fun b pos => Ev.forall_imp.mpr fun y hy => by
      have c : Cv (tape q (S.softG t) y - tape q (T.softG t) y) 0 :=
        tendsto_pi_nhds.mpr (fun l => (h y hy l.val l.property).2)
      exact c.ev (continuous_norm.continuousAt (ge_mem_nhds (by simpa [abs_of_pos pos]))))
  have reg (y : ℋ (X 3)) hy := (h y hy [] (Nat.zero_le _)).1
  have h0 : Ev (CAt q (T.softG t) 0) := by
    evt [reg 0 (by evt []; norm_num)] with r; exact r.2
  have hd (y : ℋ (X 3)) (hy : Ev (‖y‖ ≤ ‖x‖)) :
      ordinary.Sym q (S.softG t - T.softG t) y 1 s := by
    have hn : Ev (‖y‖ ≤ 0.01) := by evt [hy, hx]; exact hy.trans hx
    refine .of_tape_dom ((reg y hn).mono fun r => r.1.sub r.2) (.of_le ?_)
    evt [reg y hn, hb, hn] with r b n
    exact le_of_eq_of_le (congrArg norm (tape_sub r.1 r.2)) (b _ n)
  have hr : Ev (CAt (2:ℕ) (T.softRem t) x) := by
    evt [reg x hx] with r
    exact (r.2.lower (by norm_cast; omega)).sub (Tape.cAt_eval _ _)
  obtain ⟨C, hc⟩ := (rem_gain hx h0 hd).tape_difference hr
  evt [hc, cv.ev (continuousAt_const.mul continuous_abs.continuousAt
    (ge_mem_nhds (show C * |(0 : ℝ)| < ε by simpa)))] with hc hs
  rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) _), ← mul_assoc] at hc
  rw [dist_eq_norm]
  exact hc.trans (mul_le_mul_of_nonneg_right hs (by positivity))

end Surgery

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
