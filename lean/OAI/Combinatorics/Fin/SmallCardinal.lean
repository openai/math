module

/-!
# Case splits for triples and pairs

Tiny shared helpers (both the `Base` and `Scales` vector APIs).
-/

namespace OAI.Combinatorics

public section

namespace Fin

@[elab_as_elim]
theorem cases_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 (fun i => i.elim0))

/-- Use `cases_fin_three p q r` when a proof `∀ i : Fin 3, ...` is expected,
or `cases_fin_three p q r i` when `i` is given. Also useful with `cases i using cases_fin_three`. -/
@[elab_as_elim]
theorem cases_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  Fin.cases h0 (cases_fin_two h1 h2)

theorem ext2 {X : Sort _} {v w : Fin 2 → X} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w :=
  funext (cases_fin_two h0 h1)

/-- Extensionality for a triple. -/
theorem ext3 {X : Sort _} {v w : Fin 3 → X} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w :=
  funext (cases_fin_three h0 h1 h2)

end Fin

end

end OAI.Combinatorics
