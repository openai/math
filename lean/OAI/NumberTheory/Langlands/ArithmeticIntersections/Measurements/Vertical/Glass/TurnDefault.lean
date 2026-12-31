module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.CutUpper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Memory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Maximum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Hop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Extend

/-!
Default-grade version of the power shift for realized memory states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

omit [Finite L] in
theorem ready {K : Kit s p N L} {o} {r : Port} {Z} (h : K.Good) (ho : o ∉ K.osc.dom)
    (live : K.Live r.cut Z) (g : (K.insert o r Z).Good) : K.Ready r Z := by
  have v : (K.osc.insert o r Z).Valid := g.toValid
  have sub : K.osc.Sub (K.osc.insert o r Z) := Osc.sub_union_left
  have uses l := (live.here l).dom h.toValid
  refine ⟨insert_port_good ho v, fun l ↦ ?_, fun l ↦ ?_, live⟩
  · have hp := v.prior o l
    rw [Osc.insert_delta ho] at hp
    refine ((uses l).inter hp).mono ?_
    rintro a ⟨ha,_,hlt⟩
    rw [sub.port _ ha,Osc.insert_port ho] at hlt
    exact ⟨ha,hlt⟩
  · have hp := v.gauss o l
    rw [Osc.insert_delta ho, Osc.base, Osc.insert_port ho] at hp
    exact hp.mono_on (uses l) (fun a ha ↦ by simp [Osc.base,sub.port _ ha])

private theorem fit {G : Gate c.s p L} {Q : Script G Unit} {Z : Unit → Signal p L}
    {b : Unit → ℝ} (h : Fed K G Z Q) (paid : PaidScript c.frame G Q b)
    (hg : ∀ j l, Gauss K.osc.base (Z j l) (b j)) :
    Fit K.osc G c.frame (K.RelV G.time) 0 := by
  refine ⟨h.legal,fun ε he ↦ ?_,Eventually.of_forall fun i _ _ e t y x ↦
    (h.live_val t i y x).control e⟩
  filter_upwards [paid ε he] with i hi l t y x
  rw [h.val]
  exact (hi l t y x).bind (fun j ↦ hg j l)

theorem Rotation.power [Process] [Helpers] [Nontrivial N] {o r Z Z' D} {d : Penalty}
    (h : Rotation .power K o r Z Z' D) (hd : d o = none)
    (hg : ∀ l, Gauss K.osc.base (D l) r.bPower)
    (ht : T.Legal (K.insert o r Z').osc) {A} (ha : Realized A)
    (keys : ∀ t ∈ insert r.power (cuts (K.insert o r Z').osc), Keeps c A t (K.RelV t)) :
    allSafe c (K.insert o r Z).osc d T ∧
    A.val * c.frame.damp c.reader (K.insert o r Z).osc d T ≤
      A.val * c.frame.damp c.reader (K.insert o r Z').osc d T := by
  have step := fun q ↦ h.turn hd q ht
  rw [show End.power.transStamp o D T = T from rfl] at step
  rw [Frame.damp,Probe.mul_iSup]
  refine ⟨fun q ↦ (step q).1,iSup_le fun q ↦ ?_⟩
  obtain ⟨_,G,Q,e,fed,paid,le⟩ := step q
  have fit := fit fed paid (fun _ l ↦ Osc.sub_union_left.gauss
    ((h.live.here l).dom h.good.toValid) (hg l))
  have bound := at_default h.ready.toGood ht d fit ha
    (keys _ (Finset.mem_insert.mpr (.inl e)))
    (fun t ht ↦ keys t (Finset.mem_insert_of_mem ht))
  rw [EReal.coe_zero,Probe.shift_zero] at bound
  exact (mul_le_mul_right le A.val).trans bound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
