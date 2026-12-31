module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Balanced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Balanced.Reconstruct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Replica.Trace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Project
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Supports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Multiply

/-!
# Meet an estimate by amplification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

private lemma encompass (τ : J → ℝ) :
    ∃ s t, s < t ∧ ∀ j, τ j ∈ Set.Ioo s t := by
  obtain ⟨l,hl⟩ := (Set.finite_range τ).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range τ).bddAbove
  exact ⟨l - 1, max l u + 1, by linarith [le_max_left l u], fun j =>
    ⟨(sub_one_lt _).trans_le (hl (Set.mem_range_self j)),
     ((hu (Set.mem_range_self j)).trans (le_max_right l u)).trans_lt (lt_add_one _)⟩⟩

theorem Challenges.bound [Process] [Helpers] [Mosaic.API] [Amir] [Nontrivial N]
    {x : Snapshot c B τ L} {a : B} {goal : ℝ}
    (h : x.Challenges a goal) (hx : x.WF) (width : Stature c)
    (atom : ∃ f, x.cash = .atom f) :
    (x.target a).price ≤ goal := by
  obtain ⟨r,D,h⟩ := h
  obtain ⟨s,t,lt,sites⟩ := encompass τ
  obtain ⟨C,toll⟩ := acquire c B r lt sites
  obtain ⟨W,fst,snd,hw⟩ := x.finite a s t
  obtain ⟨f,hf⟩ := atom
  obtain ⟨R,hr⟩ := width f W
  let k := 1 + Fintype.card J * 2
  refine Amir.amplifier c (T₀ := x.tag a) (wire := Mosaic.seats)
    (C := R) (D := C) (coef := D * k) fst snd lt rfl (.of_forall fun i => ?_) ?_
  · simpa [Mosaic.seats, Salon.Chair] using c.frame.k_le i
  intro n hn
  obtain ⟨P,b,w,hp,size,balanced⟩ := h (k*n) (by unfold k; positivity)
  obtain ⟨M,_,z,rep,funds,targets⟩ := amplify hx n hn
  obtain ⟨see,locality,hs⟩ := rep.histories a
  have bal := balanced.power see hs funds (rep.predicts hx balanced.predicts)
  rw [← targets a]
  refine bal.recovery hp ?_ (size.trans (by apply le_of_eq; ring)) (rep.wf hx)
    (rep.on hx hw) (hr _ ?_) toll see locality hs
  · dsimp [k]
    nlinarith
  · rw [← hf]
    exact rep.revenue

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
