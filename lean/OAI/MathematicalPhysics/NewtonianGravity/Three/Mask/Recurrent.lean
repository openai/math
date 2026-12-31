module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

open NC

variable {A ι : Type}

/-- Uniform NC access to a family of functions. -/
@[nc_pred 0 2 intro]
def Access {X Y : Type} [Encode X] [Encode Y] (C : Ctx ι) (f : ι → X → Y) : Prop :=
  ∀ ⦃ι' : Type⦄ ⦃D : Ctx ι'⦄ ⦃p⦄, Ext C D p → ∀ {x}, Runs .nc D x →
    Runs .nc D (fun i => f (p i) (x i))

/-- Top-level program. -/
structure Recurrent (A : Type) where
  fwd : ℕ → ℕ
  bwd : ℕ → ℕ
  emit : ℕ → A
  /-- Auxiliary input emitting a given command. -/
  sample : A → ℕ

namespace Recurrent
variable (R : Recurrent A)

structure OK (cap : ℕ) : Prop where
  size_fwd : ∀ ⦃x : ℕ⦄, x.size ≤ cap → (R.fwd x).size ≤ cap
  size_bwd : ∀ ⦃x : ℕ⦄, x.size ≤ cap → (R.bwd x).size ≤ cap
  bwd_fwd : ∀ ⦃x : ℕ⦄, x.size ≤ cap → R.bwd (R.fwd x) = x
  fwd_bwd : ∀ ⦃x : ℕ⦄, x.size ≤ cap → R.fwd (R.bwd x) = x
  size_sample : ∀ a, (R.sample a).size ≤ cap
  emit_sample : ∀ a, R.emit (R.sample a) = a

structure Easy [Encode A] (C : Ctx ι) (R : ι → Recurrent A) : Prop where
  fwd : Access C (fun i => (R i).fwd)
  bwd : Access C (fun i => (R i).bwd)
  emit : Access C (fun i => (R i).emit)
  sample : Access C (fun i => (R i).sample)

/-- Emits the given commands in order and finishes in state `y`. -/
def Trace : ℕ → List A → ℕ → Prop
  | x, [], y => x = y
  | x, a :: l, y => R.emit x = a ∧ Trace (R.fwd x) l y

variable {R} {l m : List A} {x y z : ℕ} {a : A}

@[simp] theorem trace_nil : R.Trace x [] y ↔ x = y := by rw [Trace]

@[simp] theorem trace_cons : R.Trace x (a :: l) y ↔ R.emit x = a ∧ R.Trace (R.fwd x) l y := by
  rw [Trace]

theorem trace_append : R.Trace x (l ++ m) z ↔ ∃ y, R.Trace x l y ∧ R.Trace y m z := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, trace_cons, ih, and_assoc, exists_and_left]

theorem Trace.append (h : R.Trace x l y) (h' : R.Trace y m z) : R.Trace x (l ++ m) z :=
  trace_append.mpr ⟨y, h, h'⟩

theorem Trace.valid {c : ℕ} (h : R.Trace x l y) (ok : R.OK c) (hx : x.size ≤ c) : y.size ≤ c := by
  induction l generalizing x with
  | nil => exact trace_nil.mp h ▸ hx
  | cons _ _ ih => exact ih (trace_cons.mp h).2 (ok.size_fwd hx)

end Recurrent

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
