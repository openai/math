module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.SignatureReduction

/-!
# Binary entailment problems on numeral inputs
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

universe v w

structure Question (S : Type v) where
  zero : S
  succ : S
  test : S

namespace Question

variable {S : Type v} {T : Type w} (q : Question S)

def num : ℕ → Tm S
  | 0 => .act q.zero .unit
  | n+1 => .act q.succ (num n)

def term (n k : ℕ) : Tm S :=
  .act q.test (.pair (q.num n) (q.num k))

/-- Negate the target atomic statement. -/
def deny (n k : ℕ) : Clause S :=
  ([(q.term n k,.unit)],[])

/-- Can we establish the target atomic statement from the axioms `cs`? -/
def Yes (cs : List (Clause S)) (n k : ℕ) : Prop :=
  ¬ Consistent.{0} (q.deny n k :: cs)

def map (f : S → T) : Question T :=
  ⟨f q.zero, f q.succ, f q.test⟩

lemma num_map (f : S → T) (n : ℕ) :
    (q.map f).num n = (q.num n).map f := by
  induction n <;> simp only [num, Tm.map, *] <;> rfl

lemma deny_map (f : S → T) (n k : ℕ) :
    (q.map f).deny n k = (q.deny n k).map f := by
  simp only [deny, term, num_map]; rfl

lemma num_keys (n : ℕ) (s : S) (h : s ∈ (q.num n).keys) :
    s = q.zero ∨ s = q.succ := by
  induction n with
  | zero => left; simpa [num, Tm.keys] using h
  | succ n ih => exact (List.mem_cons.mp h).elim .inr ih

lemma relabel (cs : List (Clause S)) :
    ∃ (q' : Question ℕ) (cs' : List (Clause ℕ)), q'.Yes cs' = q.Yes cs := by
  have : Nonempty S := ⟨q.zero⟩
  obtain ⟨f,g,h⟩ := codes (q.test :: q.zero :: q.succ :: cs.flatMap Clause.keys)
  refine ⟨q.map f, cs.map (Clause.map f), ?_⟩
  funext n k
  rw [Yes, Yes, deny_map, ← List.map_cons, consistent_map f g]
  intro s hs
  rw [List.flatMap_cons, List.mem_append] at hs
  apply h
  simp only [List.mem_cons]
  rcases hs with hs|hs
  · simp [Clause.keys, deny, term, Tm.keys] at hs
    exact hs.imp_right fun h => (h.elim (q.num_keys _ _) (q.num_keys _ _)).imp_right .inl
  · exact .inr (.inr (.inr hs))

end Question
end Raw
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
