module

public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.CategoryTheory.Langlands.FreeAc.FreeCountable

/-! # The additive category on a countable quiver is countable -/

namespace OAI.NumberTheory.Langlands.Ac.Quiver

open CategoryTheory.Langlands.FreeAc
variable (Q : Quiver) [Countable Q.Edge]

private instance : Countable (Σ X Y, Q.Sign X Y) := by
  let f (e : Q.Edge) : Σ X Y, Q.Sign X Y := ⟨_,_,.edge e⟩
  apply Function.Surjective.countable (f := f)
  rintro ⟨_,_,⟨e⟩⟩
  exact ⟨_, rfl⟩

public instance (X Y) : Countable (Q.Sign X Y) := by
  apply Function.Injective.countable (f := fun t => (⟨X,Y,t⟩ : Σ X Y, Q.Sign X Y))
  simp [Function.Injective]

example [Countable Q.Vertex] (X Y : Q.free) : Countable (Mor X Y) := inferInstance

end OAI.NumberTheory.Langlands.Ac.Quiver
