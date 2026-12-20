module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Countably many good widths in a given scope

Used notably for diagonal choices on sets of lines or pencils in an ultralimit.
-/

public section

namespace OAI.NumberTheory.BSD

instance : Countable QI := by
  let f : ℚ × ℚ → QI := fun p => ⟨⟨p.1, p.2⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine Function.Surjective.countable (f := f) ?_
  rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨(a, b), Subtype.ext (Complex.ext ha.symm hb.symm)⟩

theorem RatBlock.countable (S T : Scope) {p : Width → Prop}
    (h : ∀ W, p W → RatBlock W ∧ W.On S T) : Countable (Subtype p) := by
  let f : Subtype p → S → T → QI := fun W i j => ⟨W.val i j, (h _ W.property).1.rat i j⟩
  refine Function.Injective.countable (f := f) ?_
  intro u v huv
  refine Subtype.ext ((h _ u.property).2.ext (h _ v.property).2 ?_)
  intro i hi j hj
  exact congrArg (fun a => (a (⟨i, hi⟩ : S) (⟨j, hj⟩ : T)).val) huv

instance (J : Scope) : Countable {W // GoodWidthIn J W} :=
  RatBlock.countable J J fun _ h => ⟨h.1.toRatBlock, h.2⟩

theorem GoodWidthIn.countable (J : Scope) : Set.Countable {W | GoodWidthIn J W} :=
  inferInstanceAs (Countable {W // GoodWidthIn J W})

end OAI.NumberTheory.BSD
