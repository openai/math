module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
import OAI.NumberTheory.Langlands.Ribbon.Closure

/-! Reach of the exact spectator descent hypotheses. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem EC.within_descent {R : Arith} {Λ} (h : R.EC Λ)
    (many : ∃ v : ℕ → R.Place, Pairwise (fun i j => (v i).Coprime (v j))) :
    R.DescentScope := by
  let := Ribbon.api
  obtain ⟨I,H⟩ := h.ribbon
  exact ⟨⟨_, h⟩, many, fun _ hr => H.exists_rank hr⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
