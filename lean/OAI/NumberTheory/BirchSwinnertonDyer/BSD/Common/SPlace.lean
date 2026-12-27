module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Places over S
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)

def Splaces : Set (Place K) := { v | match v with
  | .finite w => w.p ∈ S
  | .infinite _ => True }

/-- The indexing type for local terms: all places above primes in S,
together with all archimedean places. -/
abbrev SPlace := ↥(Splaces K S)

variable {K S}

@[simp]
lemma finite_mem_Splaces (v : FPlace K) : .finite v ∈ Splaces K S ↔ v.p ∈ S := Iff.rfl

@[simp]
lemma infinite_mem_Splaces (v : IPlace K) : .infinite v ∈ Splaces K S := trivial

lemma Splaces_mono {T : Finset Nat.Primes} (h : S ⊆ T) : Splaces K S ⊆ Splaces K T
  | .finite _ => fun hx => h hx
  | .infinite _ => id

namespace SPlace

abbrev finite (v : FPlace K) (hv : v.p ∈ S) : SPlace K S := ⟨.finite v, hv⟩

abbrev infinite (v : IPlace K) : SPlace K S := ⟨.infinite v, trivial⟩

@[elab_as_elim]
def cases {motive : SPlace K S → Sort*}
    (v : SPlace K S)
    (finite : ∀ w hw, motive (finite w hw))
    (infinite : ∀ w, motive (infinite w)) :
    motive v :=
  match v with
  | ⟨.finite w, hw⟩ => finite w hw
  | ⟨.infinite w, _⟩ => infinite w

variable (K S) in
def equiv : {v : FPlace K // v.p ∈ S} ⊕ IPlace K ≃ SPlace K S where
  toFun
    | .inl v => finite v.1 v.2
    | .inr v => infinite v
  invFun
    | ⟨.finite w, hw⟩ => .inl ⟨w, hw⟩
    | ⟨.infinite w, _⟩ => .inr w
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

instance : Finite {v : FPlace K // v.p ∈ S} := by
  suffices Set.Finite (FPlace.p ⁻¹' (S : Set Nat.Primes) : Set (FPlace K)) from this
  have hf : (S : Set Nat.Primes)ᶜ ∈ Filter.cofinite :=
    S.finite_toSet.compl_mem_cofinite
  rw [← compl_compl (FPlace.p ⁻¹' _)]
  exact Filter.mem_cofinite.1 (FPlace.tendsto_p hf)

instance : Finite (SPlace K S) := Finite.of_equiv _ (equiv K S)

abbrev inclusion {T : Finset Nat.Primes} (h : S ⊆ T) : SPlace K S ↪ SPlace K T :=
  Set.embeddingOfSubset _ _ (Splaces_mono h)

section Extension
variable (E : Type) [Field E] [NumberField E] [Places E] [Algebra E K]

lemma below_mem (v : Place K) :
    v.below E ∈ Splaces E S ↔ v ∈ Splaces K S := by
  cases v <;> simp [Place.below]

abbrev below (v : SPlace K S) : SPlace E S :=
  ⟨v.val.below E, (below_mem E v.val).mpr v.prop⟩

end Extension

instance : Nonempty (SPlace K S) :=
  ⟨infinite (IPlace.equivInfinite.symm (Classical.ofNonempty))⟩

abbrev rat (p : Nat.Primes) (hp : p ∈ S) : SPlace ℚ S :=
  finite (ratPlace p) hp

abbrev arch (S : Finset Nat.Primes) : SPlace ℚ S := infinite ratInf

def ratEquiv (S : Finset Nat.Primes) : Option ↥S ≃ SPlace ℚ S where
  toFun
    | some p => rat p p.prop
    | none => arch S
  invFun
    | ⟨.finite w, h⟩ => some ⟨w.p, h⟩
    | ⟨.infinite _, _⟩ => none
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

end SPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
