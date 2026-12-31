module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Absorb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Harvest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Savings

/-!
Lower bound one on the net probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {c : ℕ → LocalScene p N}
variable (X : Reel r t a rte c)
open Wind

variable [Engine] [Nontrivial N]

private lemma lower {c : LocalScene p N} {m n} (x : Run r t a c m n)
    {B b e : ℝ} (hB : 0 ≤ B) (ht : r.Tall B n)
    (hd : Charge c 1 x.kit (Set.range (x.head 0)) b)
    (hu : Charge c 1 (x.soaked B) x.harvest (r.budget B + b))
    (he : r.maskFee + r.budget B + 2*b - r.profit B n ≤ e) :
    1 ≤ x.net.shift e := by
  have hh := hd.local_bound Stamp.legal_one
  have hg := hu.local_bound Stamp.legal_one
  rw [total_one_bg,total_one_bg] at hh hg
  have h := (Probe.shift_le_iff _).mp
    (((x.collect ht).trans hg).trans (Probe.shift_mono ((x.soak hB).trans hh) le_rfl))
  refine h.trans ?_
  rw [Probe.shift_shift,Probe.shift_shift,Run.net,Probe.shift_shift,Run.fare,Config.fare]
  apply Probe.shift_mono le_rfl
  simp only [← EReal.coe_neg,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith

variable [ProfileAPI] [Nonempty J]

lemma net_lower : Probe.WeakLE mix 1 X.net := by
  intro e he
  have hb : 0 < e/4 := by positivity
  obtain ⟨B,hs,hB⟩ := (((X.hr.savings.eventually_const_le (sub_lt_self _ hb)).and
    (eventually_ge_atTop 0))).exists
  have hd := X.kit_heads (D := plain L c) rfl _ hb
  have hu := X.harvest (D := plain L c) rfl B _ (lt_add_of_pos_right _ hb)
  change r.maskFee - e/4 ≤ r.base B - r.budget B at hs
  filter_upwards [hd,hu,rte.span.eventually (X.hr.tall B),
    rte.span.eventually ((X.hr.profit B).eventually_const_le (sub_lt_self _ hb))]
    with k hd hu ht hp
  exact lower (X.x k) hB ht hd hu (by linarith)

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
