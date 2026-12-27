module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {I : Type} {k : WKey I} {V U : Set I} {x y : I} {e : Cut Seam}

namespace WKey

def InArch (V : Set I) (k : WKey I) : Prop :=
  k = glob ∨ ∃ i ∈ V, ∃ s, k = pin i (.infinite ratInf) s

def InArchEdge (V : Set I) (x y : I) (e : Cut Seam) (k : WKey I) : Prop :=
  k.InArch V ∨ k = edge x y e ∨ k = (edge x y e).rev

@[simp] lemma inArch_glob : InArch V glob := Or.inl rfl

@[simp] lemma inArch_pin (i : I) (s) :
    InArch V (pin i (.infinite ratInf) s) ↔ i ∈ V := by simp [InArch]

lemma InArch.mono (h : k.InArch U) (le : U ⊆ V) : k.InArch V :=
  h.imp_right fun ⟨i,hi,r⟩ => ⟨i,le hi,r⟩

lemma InArch.rev (h : k.InArch V) : k.rev.InArch V := by
  rcases h with rfl|⟨i,hi,s,rfl⟩ <;> simp_all

lemma InArchEdge.rev (h : k.InArchEdge V x y e) : k.rev.InArchEdge V x y e := by
  rcases h with h|rfl|rfl
  · exact Or.inl h.rev
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (rev_rev _))

end WKey

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps qs : List (Cut (STw p I))}

def ListensArch (ps : List (Cut (STw p I))) (V : Set I) : Prop :=
  ∀ i ∈ V, S.Listens ps (.pin i (.infinite ratInf) 0)

lemma listens_inArch (h : S.ListensArch ps V) (hk : k.InArch V) : S.Listens ps k := by
  rcases hk with rfl|⟨i,hi,s,rfl⟩
  · exact listens_glob
  · exact h i hi

lemma listens_inArchEdge (h : S.ListensArch ps V) (he : S.Listens ps (.edge x y e))
    (hk : k.InArchEdge V x y e) : S.Listens ps k := by
  rcases hk with hk|rfl|rfl
  · exact S.listens_inArch h hk
  · exact he
  · exact he.rev

variable {S}

lemma ListensArch.mono (h : S.ListensArch ps V) (le : U ⊆ V) :
    S.ListensArch ps U := fun i hi => h i (le hi)

lemma ListensArch.res (h : S.ListensArch ps V) (hq : S.Restr ps qs) :
    S.ListensArch qs V := fun i hi => (h i hi).res hq

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
