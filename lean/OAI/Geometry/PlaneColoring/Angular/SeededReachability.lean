module

public import OAI.Geometry.PlaneColoring.Angular.RecurrentKeys

/-!
# Seeded reachability

Positive and negative reachability in a graph with seed arcs. Positive reach
starts with a seed arc and follows finitely many nonseed arcs; negative reach
goes the other way. Reach can be challenged for justification by another arc;
there is a decreasing measure as we challenge, so that we have to get back
to a seed.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Angular

variable {A K : Type} (ok : A → Prop) (seed : A → Bool)
  (key : A → Bool → K) (forward : Bool)

inductive SeedPath : K → Nat → Prop where
| start {a : A} : ok a → seed a → SeedPath (key a forward) 0
| step {a : A} {n : Nat} :
    ok a → ¬ seed a → SeedPath (key a (!forward)) n → SeedPath (key a forward) (n+1)

def Reach (k : K) : Prop := ∃ n, SeedPath ok seed key forward k n

/-- Least path length (excluding the seed). -/
noncomputable def μ (k : K) : Nat :=
  sInf {n | SeedPath ok seed key forward k n}

namespace Reach

variable {ok seed key forward}

theorem start {a} (h : ok a) (hs : seed a) :
    Reach ok seed key forward (key a forward) :=
  ⟨_, .start h hs⟩

theorem step {a} (h : ok a)
    (r : Reach ok seed key forward (key a (!forward))) :
    Reach ok seed key forward (key a forward) := by
  by_cases hs : seed a
  · exact start h hs
  · obtain ⟨_, p⟩ := r
    exact ⟨_, .step h hs p⟩

theorem descend {k} (r : Reach ok seed key forward k) :
    ∃ a, ok a ∧ key a forward = k ∧
      (seed a ∨ Reach ok seed key forward (key a (!forward)) ∧
        μ ok seed key forward (key a (!forward)) < μ ok seed key forward k) := by
  have p : SeedPath ok seed key forward k (μ ok seed key forward k) :=
    Nat.sInf_mem (s := {n | SeedPath ok seed key forward k n}) r
  generalize μ ok seed key forward k = n at p ⊢
  cases p with
  | start h hs => exact ⟨_, h, rfl, .inl hs⟩
  | step h _ p =>
    refine ⟨_, h, rfl, .inr ⟨⟨_, p⟩, Nat.lt_succ_of_le ?_⟩⟩
    exact Nat.sInf_le (show _ ∈ {m | SeedPath ok seed key forward _ m} from p)

end Reach
end OAI.Geometry.PlaneColoring.Angular
