module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Counter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Coins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
# Recording symbols: the cash criterion on counters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L X : Type}

namespace Counter

variable {c : LocalScene p N} (s : Counter c L) (b : Book N) (x : L → X)

/-- Bill before addition to the slate. -/
def before := s.socket.load.price

/-- Bill with the new record on the slate. -/
def after := (total c s.bg (s.H.add (slate b (x ∘ s.key))) s.T).price

variable [Finite L] [Finite X] [Process] [Literal.Helpers]

theorem after_eq (l : s.Legal) : s.after b x = s.socket.cash (c.D.record b x).val := by
  rw [after, total_add_slate l.1 l.2, mul_comm,
    Socket.cash, ← State.val_pull, Scene.pull_record]
  rfl

theorem le_after (l : s.Legal) : s.before ≤ s.after b x := by
  rw [after_eq s b x l, before, ← Socket.cash_one]
  exact s.socket.cash_mono (State.one_le _)

omit [Finite L] in
theorem controlled (l : s.Legal) (h : s.H.Control b (x ∘ s.key)) :
    s.after b x = s.before := by
  rw [after, total_add_slate l.1 l.2, record_mul_total l.1 l.2 h]
  rfl

end Counter

variable {w : Window p N}

/-- All legal counters in the given range. -/
structure Audit (w : Window p N) (L : Type) where
  sees : ∀ n, Counter (w.c n) L → Prop

namespace Audit

variable (a : Audit w L)

def lens : Lens w L := fun n => outlet (a.sees n)

/-- Adding the record is free in all contexts. -/
def Can (b : Book N) (x : L → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.U, ∀ s, s.Legal → a.sees n s → s.after b x ≤ s.before + ε

variable [Finite L] [Finite X] [Process] [Literal.Helpers]
variable (b : Book N) (x : L → X)

theorem can_iff (h : a.lens.Shops) :
    a.Can b x ↔ w.Held a.lens.till b x := by
  rw [h.held]
  constructor <;> intro g ε hε <;> refine (g ε hε).mono fun n p => ?_
  · rintro _ ⟨s,⟨l,v⟩,rfl⟩
    have q := p s l v
    rw [s.after_eq b x l] at q
    exact q
  · intro s l v
    rw [s.after_eq b x l]
    exact p _ ⟨s,⟨l,v⟩,rfl⟩

omit [Finite L] in
theorem can
    (r : ∀ᶠ n in w.U, ∀ s, s.Legal → a.sees n s → s.H.Control b (x ∘ s.key)) :
    a.Can b x := by
  intro ε hε
  refine r.mono fun n p s l v => ?_
  rw [s.controlled b x l (p _ l v)]
  exact le_add_of_nonneg_right (by positivity)

end Audit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
