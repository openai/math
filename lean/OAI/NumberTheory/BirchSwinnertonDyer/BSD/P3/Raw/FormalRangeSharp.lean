module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeSurge

/-!
Corollary for sharpness of compact comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

theorem fvastImpl {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj) :
    Vast (Formal.incl C ⋙ Pro.const) (A.alphaC .f D J N J.card) := by
  intro R
  let := Fintype.ofFinite (SPlace K S)
  generalize e : (J.card : ℤ) = i
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i-1, by omega⟩
  obtain ⟨Q,f,l,q,hk,k,_⟩ := p.fsurge D live ne N hN n j e.symm R
  exact ⟨Q,f,l,q,hk,k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
