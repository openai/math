module

public import OAI.CategoryTheory.Langlands.FreeAc.Free
public import Mathlib.Basic.Countable.Basic

/-! # Countability of a presented additive category -/

noncomputable section

namespace OAI.CategoryTheory.Langlands.FreeAc

open NumberTheory.Langlands
open scoped Ac
universe u
variable {V : Type u} [Countable V] {G : Signature V} [∀ X Y, Countable (G X Y)]

private def pack (α : Type*) [Countable α] : α ↪ ℕ :=
  (nonempty_embedding_nat _).some

private def wc : Word V → ℕ :=
  let p := pack (Option (V ⊕ (ℕ × ℕ)))
  Word.rec (p none) (fun v => p (some (.inl v))) (fun _ _ m n => p (some (.inr (m,n))))

public instance : Countable (Word V) := by
  refine ⟨wc, fun {X} => ?_⟩
  induction X <;> intro Y h <;> cases Y <;> simp [wc] at h
  case zero.zero => rfl
  case leaf.leaf => rw [h]
  case pair.pair a b _ _ => exact congrArg₂ Word.pair (a h.1) (b h.2)

private def tc {X Y : Word V} : Term G X Y → ℕ :=
  let p := pack (ℕ × ℕ)
  let s := pack (Word V × ℕ × ℕ)
  Term.rec (fun g => p (0, pack _ g)) (fun _ => p (1,0))
    (fun {_ Y _} _ _ m n => p (2, s (Y,m,n))) (p (3,0))
    (fun _ _ m n => p (4,p (m,n))) (fun _ m => p (5,m))
    (fun _ _ => p (6,0)) (fun _ _ => p (7,0)) (fun _ _ => p (8,0)) (fun _ _ => p (9,0))

public instance (X Y : Word V) : Countable (Term G X Y) := by
  refine ⟨tc, fun {f} => ?_⟩
  induction f <;> intro g h <;> cases g <;> simp [tc] at h
  case gen.gen => rw [h]
  case seq.seq a b _ _ _ =>
    obtain ⟨rfl, u, v⟩ := h
    exact congrArg₂ Term.seq (a u) (b v)
  case add.add a b _ _ => exact congrArg₂ Term.add (a h.1) (b h.2)
  case neg.neg a _ => exact congrArg Term.neg (a h)
  all_goals rfl

variable (E : Equations G)

public instance : Countable (cat E) := inferInstanceAs (Countable (Word V))

set_option backward.isDefEq.respectTransparency.types false in
public instance (X Y : cat E) : Countable (Mor X Y) :=
  Function.Surjective.countable (realize_surjective E (X := X) (Y := Y))

end OAI.CategoryTheory.Langlands.FreeAc
