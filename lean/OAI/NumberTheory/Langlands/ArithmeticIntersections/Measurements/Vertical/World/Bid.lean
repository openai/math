module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Budgeted acquisitions

A small monad for bidding with arbitrary slack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {w : World D} {b c : ℝ}

/-- A bid to obtain a world with given property. -/
def Bid (w : World D) (b : ℝ) (P : ∀ v : World D, w ≤ v → Prop) : Prop :=
  ∀ r > b, ∃ v, ∃ h : w.Cost v r, P v h.le

namespace Bid

variable {P Q : ∀ v : World D, w ≤ v → Prop}

lemma mono (h : w.Bid b P) (hle : b ≤ c) : w.Bid c P :=
  fun _ hr => h _ (hle.trans_lt hr)

lemma pure (h : P w le_rfl) : w.Bid 0 P :=
  fun _ hr => ⟨w, Cost.refl.mono hr.le, h⟩

lemma map (h : w.Bid b P) (k : ∀ v hv, P v hv → Q v hv) : w.Bid b Q := by
  intro r hr
  obtain ⟨v,hv,h⟩ := h r hr
  exact ⟨v,hv,k v _ h⟩

lemma bind (h : w.Bid b P)
    (k : ∀ v hv, P v hv → v.Bid c (fun u hu => Q u (hv.trans hu))) :
    w.Bid (b+c) Q := by
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between (show b < r-c by linarith)
  obtain ⟨v,hv,h⟩ := h s hs
  obtain ⟨u,hu,k⟩ := k v _ h (r-s) (by linarith)
  exact ⟨u,(hv.trans hu).mono (by linarith),k⟩

variable {ι : Type*} {R : ι → World D → Prop} {f : ι → ℝ}

/-- For monotone goals that can each be achieved over any extension. -/
lemma finset {s : Finset ι}
    (hm : ∀ i, ∀ v u : World D, w ≤ v → v ≤ u → R i v → R i u)
    (h : ∀ i, ∀ v : World D, w ≤ v → v.Bid (f i) (fun u _ => R i u)) :
    w.Bid (∑ i ∈ s, f i) (fun v _ => ∀ i ∈ s, R i v) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact pure (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    refine ih.bind fun v hv hs => (h i v hv).map fun u hu hi => ?_
    rw [Finset.forall_mem_insert]
    exact ⟨hi,fun j hj => hm _ _ _ hv hu (hs j hj)⟩

lemma family [Fintype ι]
    (hm : ∀ i, ∀ v u : World D, w ≤ v → v ≤ u → R i v → R i u)
    (h : ∀ i, ∀ v : World D, w ≤ v → v.Bid (f i) (fun u _ => R i u)) :
    w.Bid (∑ i, f i) (fun v _ => ∀ i, R i v) := by
  simpa using finset (s := Finset.univ) hm h

end Bid

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
