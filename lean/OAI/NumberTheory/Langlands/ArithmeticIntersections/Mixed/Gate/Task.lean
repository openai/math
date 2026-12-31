module

public import OAI.NumberTheory.Langlands.PrimeFact

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Widen

/-!
# Request geometry and scopes for a dock trial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

structure Task (p : Nat.Primes) (F : GField) where
  r : Request F
  ι : F →+* Cp p
  S : ℕ
  t : ℝ
  a : Scope
  b : Scope

namespace Task

variable {p : Nat.Primes} {F : GField} (q : Task p F)

def plan : StairPlan F p :=
  ⟨q.r, q.ι, q.S, q.t, q.b.δ, q.b.H, q.b.ks⟩

def u : Taper := .stair q.S q.t

structure Valid (w : ℝ) : Prop where
  plan : q.plan.Good
  fits : q.u.Fits q.r p w
  widen : Widen q.r q.ι q.a q.b
  origin : ∃ y, ∀ t ∈ q.b.J, q.b.Touch q.r q.ι 0 q.r.g y t

end Task
end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
