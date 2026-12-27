module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {l : Place ℚ}
variable {I : Type} {k : WKey I} {V U : Set I} {x y : I} {e : Cut Seam}

namespace WKey

def InAway (l : Place ℚ) (V : Set I) (k : WKey I) : Prop :=
  k = glob ∨ ∃ i ∈ V, ∃ s, k = pin i l s

def InAwayEdge (l : Place ℚ) (V : Set I) (x y : I) (e : Cut Seam) (k : WKey I) : Prop :=
  k.InAway l V ∨ k = edge x y e ∨ k = (edge x y e).rev

@[simp] lemma inAway_glob : InAway l V glob := Or.inl rfl

@[simp] lemma inAway_pin (l : Place ℚ) (i : I) (s) :
    InAway l V (pin i l s) ↔ i ∈ V := by simp [InAway]

lemma InAway.mono (h : k.InAway l U) (le : U ⊆ V) : k.InAway l V :=
  h.imp_right fun ⟨i,hi,r⟩ => ⟨i,le hi,r⟩

lemma InAway.rev (h : k.InAway l V) : k.rev.InAway l V := by
  rcases h with rfl|⟨i,hi,s,rfl⟩ <;> simp_all

lemma InAwayEdge.rev (h : k.InAwayEdge l V x y e) : k.rev.InAwayEdge l V x y e := by
  rcases h with h|rfl|rfl
  · exact Or.inl h.rev
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (rev_rev _))

end WKey

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps qs : List (Cut (STw p I))}

def ListensAway (ps : List (Cut (STw p I))) (l : Place ℚ) (V : Set I) : Prop :=
  ∀ i ∈ V, S.Listens ps (.pin i l 0)

lemma listens_inAway (h : S.ListensAway ps l V) (hk : k.InAway l V) : S.Listens ps k := by
  rcases hk with rfl|⟨i,hi,s,rfl⟩
  · exact listens_glob
  · exact h i hi

lemma listens_inAwayEdge (h : S.ListensAway ps l V) (he : S.Listens ps (.edge x y e))
    (hk : k.InAwayEdge l V x y e) : S.Listens ps k := by
  rcases hk with hk|rfl|rfl
  · exact S.listens_inAway h hk
  · exact he
  · exact he.rev

variable {S}

lemma ListensAway.mono (h : S.ListensAway ps l V) (le : U ⊆ V) :
    S.ListensAway ps l U := fun i hi => h i (le hi)

lemma ListensAway.res (h : S.ListensAway ps l V) (hq : S.Restr ps qs) :
    S.ListensAway qs l V := fun i hi => (h i hi).res hq

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
