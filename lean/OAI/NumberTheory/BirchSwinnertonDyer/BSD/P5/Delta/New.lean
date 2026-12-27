module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry

/-! Opening more primes, notation for closure. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open P4 CategoryTheory

@[ext]
structure New (S T : Finset Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ T
  notMem : p ∉ S
  deriving DecidableEq

variable {S T : Finset Nat.Primes}

instance : Finite (New S T) :=
  Finite.of_injective (fun q => (⟨q.p,q.mem⟩ : ↥T))
    (fun _ _ e => New.ext (congrArg Subtype.val e))

instance : Fintype (New S T) := .ofFinite _

def New.insert (p) (hp : p ∉ S) : New S (insert p S) :=
  ⟨p,Finset.mem_insert_self ..,hp⟩

lemma New.eq_insert {p} (hp : p ∉ S) (q : New S (Insert.insert p S)) :
    q = New.insert p hp :=
  New.ext ((Finset.mem_insert.mp q.mem).resolve_right q.notMem)

abbrev enlarging (e : S ⊆ T) (U : Entries S) : Entries T :=
  ⟨U.obj,U.property.subset e⟩

abbrev enlargingHom (e : S ⊆ T) {U V : Entries S} (f : U ⟶ V) :
    enlarging e U ⟶ enlarging e V :=
  ⟨f.hom⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
