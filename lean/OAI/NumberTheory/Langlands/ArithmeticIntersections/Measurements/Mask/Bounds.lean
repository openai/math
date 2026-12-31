module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Round

/-!
Uniform bounds for the price of the realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [VerticalSystem] [Nontrivial N] [Finite L]

/-- State used to define the target. -/
def sensor (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N) (c : LocalScene p N) :=
  PF.sense c a t.y r.w r.trunc

open Wind

variable [Engine]

/-- Semantic criterion on state sequences. -/
def Calibrated (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N) : Prop :=
  ∀ (c : ℕ → LocalScene p N) (s : ∀ k, State (c k).D.data L),
    Goal r t a (⊥ : World (stateStage tail_mix c s)) ↔ State.Free mix s (fun k => sensor r t a (c k))

variable [Fintype I] [Fintype J] [Fintype W]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}

def Bounds {c : LocalScene p N} {m n} (x : Run r t a c m n) (b : ℝ) : Prop :=
  bill c x.kit .one ≤ (sensor r t a c).val.shift ↑(r.fee c.frame.m n + b) ∧
  (sensor r t a c).val ≤ (bill c x.kit .one).shift ↑(-r.fee c.frame.m n + b)

variable [Nonempty J] [ProfileAPI]

lemma Reel.bounds {rte : Route} {c : ℕ → LocalScene p N} (X : Reel r t a rte c)
    (h : Calibrated r t a) {b} (hb : 0 < b) :
    ∀ᶠ k in mix, Bounds (X.x k) b := by
  have hh := X.compare _ (fun _ => le_sup_left) (h c)
  have small := (Config.tendsto_error X.hr).eventually
    (Icc_mem_nhds (neg_neg_of_pos (half_pos hb)) (half_pos hb))
  filter_upwards [hh.le _ (half_pos hb),hh.ge _ (half_pos hb), rte.span.eventually small]
    with k hup hlo he
  have eq := Config.fare_eq X.hr (Nat.cast_pos.mpr (c k).frame.m_pos) (X.x k).long
  obtain ⟨hm,hp⟩ := he
  rw [net,Run.net,Run.fare,eq] at hup hlo
  rw [Probe.shift_le_iff,Probe.shift_shift, ← EReal.coe_neg, ← EReal.coe_add] at hup
  rw [Probe.shift_shift, ← EReal.coe_add] at hlo
  refine ⟨hup.trans (Probe.shift_mono le_rfl ?_),hlo.trans (Probe.shift_mono le_rfl ?_)⟩
  all_goals rw [EReal.coe_le_coe_iff]; linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
