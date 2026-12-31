module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Know

/-!
# Lens: channel saturation criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens Filter

variable {R M D : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommMonoid D]
  {s : Score D} {p : D → Submodule R M}

/-- Membership forces the saturated test on each channel of an earlier representative. -/
lemma know_burst (hp : s.Ramp p) {n} (x : Dot n → M)
    (hx : burst R M n x ∈ (s.lift p).space) (i) : s.Know (fun d => x i ∈ p d) (s.bill i) := by
  obtain ⟨m,hm,y,e,hy⟩ := ((eventually_ge_atTop n).and (s.late_repr hp hx)).exists
  clear hx
  induction hm using Nat.decreasingInduction with
  | self =>
    cases burst_inj _ _ _ e
    exact .of (hy i)
  | of_succ n hn ih =>
    specialize ih ((step R M n).f x)
    have e' : burst R M m y = burst R M (n+1) ((step R M n).f x) := by rw [burst_step,e]
    exact .fork n (by simpa [bill] using ih i.l e') (by simpa [bill] using ih i.r e')

/-- With a recurring schedule, membership is tested on each channel. -/
lemma burst_know (hp : s.Ramp p) (hs : s.Recurs) {n} (x : Dot n → M) :
    burst R M n x ∈ (s.lift p).space ↔
      ∀ i, s.Know (fun d => x i ∈ p d) (s.bill i) := by
  refine ⟨know_burst hp x, fun h => ?_⟩
  rw [burst_taps]
  refine Submodule.sum_mem _ fun i _ => (h i).wait hs (hp.mem (x i)) (s.can_bill i)
    (need := fun j => tap R M j (x i) ∈ (s.lift p).space)
    (fun j => s.tap_mem_lift p j) ?_ i 0 .zero (by simp)
  intro m j hl hr
  rw [tap_fork]; exact Submodule.add_mem _ hl hr

lemma eta_know (hp : s.Ramp p) (hs : s.Recurs) (x) :
    eta R M x ∈ (s.lift p).space ↔ s.Know (fun d => x ∈ p d) 0 := by
  rw [←burst_seed _ _ 0, burst_know hp hs]
  constructor
  · intro h; simpa [seed,Dot.wt,bill] using h .root
  · intro h i; cases i; simpa [seed,Dot.wt,bill]

lemma burst_eta (hp : s.Ramp p) (hs : s.Recurs) {n} (x : Dot n → M) :
    burst R M n x ∈ (s.lift p).space ↔
      ∀ i, eta R M (x i) ∈ (s.lift (fun d => p (s.bill i+d))).space := by
  rw [burst_know hp hs]; apply forall_congr'; intro i
  rw [eta_know (hp.shift (s.can_bill i)) hs]
  simpa using s.know_shift (fun d => x i ∈ p d) (s.bill i) 0

/-- If the binary meets are exact, no saturation is needed, even without recurrence. -/
lemma Tight.burst (ht : s.Tight p) (hp : s.Ramp p) {n} (x : Dot n → M) :
    burst R M n x ∈ (s.lift p).space ↔ ∀ i, x i ∈ p (s.bill i) := by
  refine ⟨fun hx i => ?_, s.burst_mem_lift p x⟩
  have h : s.Tight (fun d => x i ∈ p d) := fun d k hd e => ht d k hd ⟨e.1,e.2⟩
  exact (h.know (s.can_bill i)).mp (know_burst hp x hx i)

lemma Tight.eta (ht : s.Tight p) (hp : s.Ramp p) (x) :
    eta R M x ∈ (s.lift p).space ↔ x ∈ p 0 := by
  refine ⟨?_,s.eta_mem_lift p⟩
  rw [←burst_seed _ _ 0, ht.burst hp]
  intro h; simpa [bill,seed,Dot.wt] using h .root

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
