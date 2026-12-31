module

public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections

/-! # An integrated-locale test set read from a marking

The evaluated family belongs to the marking (or more generally
is marked). For a jointly Jensen marking, this is an integrated
Jensen set; see `JointAt.OrdinaryOn`.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
open Jensen
variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {B : Base}

def ordinary (m : Marking B) (p : Nat.Primes)
    (S : Study (Tilt p (Cp p))) (U : Set (BLine (Tilt p (Cp p)))) :
    Rack.Gens (B.prime p).system (Tilt p (Cp p)) :=
  fun A => {x |
    let f := fun e z => (B.prime p).sections.rep (x z) e
    UniformTameOn U f ∧
      ∀ e, f e ∈ m p e S U A ∨ MarkOn e.system U (m p e S U) (f e)}

lemma ordinary_mono_at {a b : Marking B} {p} (h : a p ≤ b p) :
    a.ordinary p ≤ b.ordinary p := by
  intro S U A x hx
  refine ⟨hx.1, fun e => ?_⟩
  rcases hx.2 e with h'|h'
  · exact Or.inl (h e S U A h')
  · refine Or.inr ⟨h'.reg, fun hm t => (h'.mark hm t).mono fun _ => ?_⟩
    exact Set.image_mono (h e S U _)

lemma ordinary_mono {a b : Marking B} (h : a ≤ b) :
    a.ordinary ≤ b.ordinary := fun p => ordinary_mono_at (h p)

lemma marked_of_mem {m : Marking B} {p} (h : m.JointAt p) {S U}
    (hU : Study.Domain S U) {A x} (hx : x ∈ m.ordinary p S U A) (e : (B.prime p).Eval) :
    MarkOn e.system U (m p e S U) (fun z => (B.prime p).sections.rep (x z) e) := by
  rcases hx.2 e with h'|h'
  · exact ⟨(h e hU).reg h', fun _ _ _ le _ => le A ⟨_,h',rfl⟩⟩
  · exact h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
