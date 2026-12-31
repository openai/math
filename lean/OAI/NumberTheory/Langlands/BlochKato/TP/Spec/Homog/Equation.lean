module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr

/-!
# Homomorphisms on equation numerators
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

variable {T R S : Type} [Ring R] [Ring S]

theorem eval_map (f : R →+* S) (a : T → R) (q : Word T) :
    f (q.eval a) = q.eval (fun t => f (a t)) := by
  induction q <;> simp_all

theorem cleared (f : R →+* S) (d : R) (a : T → R) (b : T → S)
    (hc : ∀ x, Commute (f d) x)
    (q : Word T) (h : ∀ t ∈ q.vars, f (a t) = f d * b t) :
    f (Word.numer d a q) = f d ^ q.weight * q.eval b := by
  induction q with
  | atom => simpa using h
  | int => simp
  | add q r ih jh =>
    simp only [Word.vars,List.mem_append] at h
    rw [Word.numer,map_add,map_mul,map_mul,map_pow,map_pow,
      ih (fun t ht => h t (.inl ht)), jh (fun t ht => h t (.inr ht)),
      ← mul_assoc, ← mul_assoc _ _ (r.eval b), ← pow_add, ← pow_add,
      Nat.add_comm, ← mul_add, Word.weight, Word.eval]
  | mul q r ih jh =>
    simp only [Word.vars,List.mem_append] at h
    rw [Word.numer,map_mul, ih (fun t ht => h t (.inl ht)),
      jh (fun t ht => h t (.inr ht)),
      ((hc _).pow_left _).symm.mul_mul_mul_comm, ← pow_add,
      Word.weight, Word.eval]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
