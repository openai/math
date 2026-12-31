module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub

/-!
# Finite snapshots on a submodule family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens DC

variable {D : Type} [AddCommMonoid D] (s : Score D)
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
variable {p : D → Submodule R M}

lemma d_safe (hp : s.Ramp p) {n} (x : Dot n → M)
    (hx : ∀ i, x i ∈ p (s.bill i)) (i) :
    delta R M n x i ∈ p (s.bill i) := by
  induction n generalizing p with
  | zero => simp [delta_zero]
  | succ n ih =>
    have tail (f : Dot n → Dot (n+1)) (a : D) (ha : s.Can a)
        (he : ∀ i, s.bill (f i) = s.bill i + a) (i) :
        delta R M n (fun j => x (f j)) i ∈ p (s.bill (f i)) := by
      rw [he, add_comm _ a]
      exact ih (hp.shift ha) _ (fun j => by rw [add_comm, ←he]; exact hx _) i
    rw [delta_succ]
    cases i with
    | l i => exact tail .l _ (.l n) (by simp [bill]) _
    | r i => exact tail .r _ (.r n) (by simp [bill]) _
    | b i =>
      apply (p _).sub_mem _ (tail .b _ (.add (.l n) (.r n)) (by simp [bill]) _)
      rw [bill]
      apply (p _).sub_mem
      · rw [← add_assoc, ← bill]
        exact hp (s.can_bill _) (.r n) (hx (.l i))
      · rw [add_comm (s.l _), ← add_assoc, ← bill]
        exact hp (s.can_bill _) (.l n) (hx (.r i))

/-- Snapshot channels containing `p` entries at costs. -/
def crate (hp : s.Ramp p) (n) : (stage R M n).Sub where
  space := {
    carrier := {x | ∀ i, x i ∈ p (s.bill i)}
    zero_mem' := fun _ => (p _).zero_mem
    add_mem' := fun hx hy i => (p _).add_mem (hx i) (hy i)
    smul_mem' := fun c _ hx i => (p _).smul_mem c (hx i) }
  d_mem hx := s.d_safe hp _ hx
  p_mem k x hx := by
    intro i; rw [p_stage, project_apply]
    split
    · exact hx i
    · exact (p _).zero_mem

lemma mem_crate (hp : s.Ramp p) {n} (x : Dot n → M) :
    x ∈ (s.crate hp n).space ↔ ∀ i, x i ∈ p (s.bill i) := Iff.rfl

lemma step_crate (hp : s.Ramp p) {n} (x : stage R M n) (hx : x ∈ (s.crate hp n).space) :
    (step R M n).f x ∈ (s.crate hp (n+1)).space := by
  rw [mem_crate] at hx ⊢
  rw [step_f]
  rintro (i|i|i)
  · rw [bill]; exact hp (s.can_bill i) (.l n) (hx i)
  · rw [bill]; exact hp (s.can_bill i) (.r n) (hx i)
  · exact (p _).zero_mem

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
