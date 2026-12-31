module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

/-!
# Lens saturation

Reachable binary closure, for the characterisation of `Score.lift`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens

variable {D : Type} [AddCommMonoid D] (s : Score D) (p : D → Prop)

/-- Closure of a test under binary descent via any schedule label pair. -/
inductive Know : D → Prop
  | of {d} (h : p d) : Know d
  | fork {d} (n : ℕ) (hl : Know (d+s.l n)) (hr : Know (d+s.r n)) : Know d

variable {s p}

lemma Know.adjust {q : D → Prop} {d} (h : s.Know p d) (a b:D)
    (g : ∀ e, s.Can e → p (a+e) → q (b+e))
    (eq : d = a) : s.Know q b := by
  induction h generalizing a b with
  | of h => exact .of (by simpa using g 0 .zero (by simpa [←eq]))
  | fork n _ _ hl hr =>
    subst a
    exact .fork n (hl _ _ (by
      intro e he; simpa [add_assoc] using g _ (.add (.l n) he)) rfl) (hr _ _ (by
      intro e he; simpa [add_assoc] using g _ (.add (.r n) he)) rfl)

lemma know_shift (s : Score D) (p : D → Prop) (a d : D) :
    s.Know p (a+d) ↔ s.Know (fun x => p (a+x)) d :=
  ⟨fun h => h.adjust _ _ (by simp [add_assoc]) rfl, fun h => h.adjust _ _ (by simp [add_assoc]) rfl⟩

lemma Know.wait (hs : s.Recurs) (hp : s.Ramp p) {d} (hd : s.Can d) (h : s.Know p d)
    {need : ∀ {n}, Dot n → Prop} (direct : ∀ {n} (i : Dot n), p (s.bill i) → need i)
    (fork : ∀ {n} (i : Dot n), need i.l → need i.r → need i)
    {n} (i : Dot n) (e) (he : s.Can e) (hi : s.bill i = d + e) : need i := by
  induction h generalizing n i e with
  | of h => exact direct i (hi.symm ▸ hp hd he h)
  | @fork d k _ _ hl hr =>
    obtain ⟨m,hm,hml,hmr⟩ := hs k n
    -- Wait for layer m matching the desired fork.
    induction hm using Nat.decreasingInduction generalizing e with
    | self =>
      exact fork i (hl (.add hd (.l k)) _ _ he (by rw [bill,hi,hml,add_right_comm]))
        (hr (.add hd (.r k)) _ _ he (by rw [bill,hi,hmr,add_right_comm]))
    | of_succ n hn ih =>
      exact fork i (ih i.l _ (.add he (.l n)) (by rw [bill,hi,add_assoc]))
        (ih i.r _ (.add he (.r n)) (by rw [bill,hi,add_assoc]))

variable (s)

/-- Binary meets for each reachable cost. -/
def Tight {α : Type} [SemilatticeInf α] (p : D → α) : Prop :=
  ∀ d n, s.Can d → p (d+s.l n) ⊓ p (d+s.r n) ≤ p d

lemma Tight.shift {α : Type} [SemilatticeInf α] {s : Score D} {p : D → α} (h : s.Tight p)
    {d} (hd : s.Can d) : s.Tight (fun e => p (d+e)) := by
  intro e n he
  simpa [add_assoc] using h (d+e) n (.add hd he)

lemma tight_know : s.Tight (s.Know p) :=
  fun _ n _ h => .fork n h.1 h.2

variable {s}

lemma Tight.know (h : s.Tight p) {d} (hd : s.Can d) : s.Know p d ↔ p d := by
  refine ⟨fun t => ?_, fun t => .of t⟩
  induction t with
  | of a => exact a
  | fork n _ _ hl hr => exact h _ n hd ⟨hl (.add hd (.l n)), hr (.add hd (.r n))⟩

lemma Tight.of_late (h : s.Tight p) (g : ∀ᶠ d in s.late, p d) : p 0 := by
  obtain ⟨n,hn⟩ := s.late_iff.mp g
  specialize hn n le_rfl
  clear g
  induction n with
  | zero => simpa [bill] using hn .root
  | succ n ih =>
    apply ih
    intro i
    exact h _ n (s.can_bill i) ⟨by simpa [bill] using hn i.l, by simpa [bill] using hn i.r⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
