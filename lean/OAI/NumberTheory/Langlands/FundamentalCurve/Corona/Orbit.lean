module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona
open ArithmeticIntersections Arith
variable {R S : Arith} {P : PrimePlaces R} {u : Set Nat.Primes}


/-- Ambient passes to the limit. -/
def Air : Prop :=
  ∀ {R S : Arith} [Ambient R] [Compatible S] [Complete S],
    ALim UFrame.omega (fun _ => R) (Map.id S) → Ambient S

variable [PlaceBridgeAPI] [LimitSpecAPI]

/-- Over the diagonal, extend the prime places together with specializations. -/
lemma matches_wide (valid : P.ValidOn u)
    {l : ALim UFrame.omega (fun _ => R) (Map.id S)}
    {g : Map R S} (d : Diagonal l.pass g) :
    ∃ Q, g.Matches P Q u := by
  let v (p) := g.place (P.place p)
  let b (p) : PlaceBridge l.pass (fun _ => P.place p) (v p) := d.place rfl
  have spec (p) : ∃ s : Specialization (v p), p ∈ u → s.Good := by
    by_cases h : p ∈ u
    · have := valid.spec h
      obtain ⟨s,hs,_⟩ := LimitSpecAPI.spec (b p) (fun _ => P.spec p)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨(v p).canSpec, fun hp => (h hp).elim⟩
  choose s hs using spec
  refine ⟨⟨v,s⟩, d.strong, valid, ⟨?_,?_,fun h => hs _ h⟩, fun _ => rfl⟩
  · intro p hp
    exact valid.weight hp
  · intro p q hp hq h
    exact PlaceBridgeAPI.coprime (b p) (b q) (.of_forall fun _ => valid.coprime hp hq h)

variable [LimitsAPI] [DiagonalAPI] [FormCompleteAPI]

theorem orbit [Ambient R] (air : Air) (valid : P.ValidOn u) :
    ∃ (S : Arith) (Q : PrimePlaces S) (g : Map R S),
      Ambient S ∧ S.FormComplete ∧ g.Matches P Q u := by
  obtain ⟨S,l,_,_,_⟩ := LimitsAPI.wide UFrame.omega (fun _ => R)
  obtain ⟨g,⟨d⟩⟩ := DiagonalAPI.wide l
  obtain ⟨Q,h⟩ := matches_wide valid d
  exact ⟨S,Q,g,air l,FormCompleteAPI.limit l,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
