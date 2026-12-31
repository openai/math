module

public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.PerfModuleDefs

/-!
# Regular coherence over perfected smooth schemes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k]

/-- Regular coherence of smooth algebras over perfected smooth schemes. -/
class RegSmoothAPI : Prop where
  regCoh {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [PerfectLocal p X] {d : ℕ} (h : SmoothModel p X d)
    {A : CommAlgCat.{0} k} {f : Spec A ⟶ X} (hf : Smooth f) : RegCoh A

end OAI.NumberTheory.Langlands.AG
