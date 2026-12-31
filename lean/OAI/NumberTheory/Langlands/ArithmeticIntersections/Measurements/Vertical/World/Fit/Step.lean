module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GaugeFit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldSteps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Better
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails.Fare

/-!
# Landing a moving-step request

* Uniform fits on rows ⇒ arbitrarily affordable moving step at low
  intercept (use a fixed step on each row).
* Strict covered readings ⇒ each standard step free.
* Thus the moving step is free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {D : Stage p N (.fixed L)} {w : World D}
variable {X Y : FixedRaw p L}

variable [Engine]
variable (hU : D.U = Wind.mix) (pave : Wind.Route)
include hU

lemma Fit.low_step (hx : w.Fit X) (a : Apt N) (z : Plane) (r : ℝ) (hr : 0 < r) :
    ∃ b, w.Afford (D.varStep (a.site z) X b pave.m) r := by
  obtain ⟨l,u,d,hx⟩ := hx
  obtain ⟨b,hb,hb'⟩ := (((toll_low l u (z,0)).eventually (ge_mem_nhds hr)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨d + (0-b), fun s hs => (route_rule hU).mpr ?_⟩
  filter_upwards [hx,w.row_exists hU] with i hi k
  obtain ⟨v,hv⟩ := k
  obtain ⟨j,hj⟩ := pave.fixed i
  have neg : ((z,0) - vert 0 b).2 < 0 := sub_neg.mpr hb'
  filter_upwards [(hi v hv).buy_step (.inr neg) a (fine j) s (lt_of_le_of_lt hb hs),hj]
    with n hn he
  rw [hv] at hn
  unfold Stage.varStep
  rw [he]
  simpa [vert] using! hn

lemma Fit.step (hx : w.Fit X) {a : Apt N} {z b}
    (h : w.Read (a.site z) X b)
    (hs : ∃ g, w.Secured a X g ∧ b < g.2) :
    w.Has (D.varStep (a.site z) X b pave.m) := by
  refine Firm.varStep_of_slow (has_step_strict (f := (z,b)) hs h) ?_
    (hx.low_step hU pave a z)
  rw [hU]
  exact pave.step

lemma Fit.better_step (hx : w.Fit X) {a : Apt N} {z b}
    (h : w.Read (a.site z) X b)
    (hb : w.Better (0,0) X b) :
    w.Has (D.varStep (a.site z) X b pave.m) :=
  hx.step hU pave h <| by
    obtain ⟨c,hc,h⟩ := hb
    exact ⟨vert 0 c,(Data.secured_vert ..).mpr h.read,hc⟩

lemma Fit.step_rails (hx : w.Fit X) {a : Apt N} {z b l u d}
    (h : w.Read (a.site z) X b) (hr : w.Rails X l u d)
    (ho : 0 < l ∨ u < 0) :
    w.Has (D.varStep (a.site z) X b pave.m) :=
  hx.step hU pave h (hr.high ho ..)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
