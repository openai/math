module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Trio

variable {R : Type} [CommRing R] {A B : Trio R} {I : Type}

/-- The cokernel of an injection has concentrated cohomology whose
diagonal presentation is given by `fee`. -/
def Arrow (f : Hom A B) (fee : I → R) : Prop :=
  ∃ (C : Trio R) (g : Hom B C), Ses f g ∧ Subsingleton C.H0 ∧ Subsingleton C.H2 ∧
    Nonempty (C.H1 ≃ₗ[R] Π i, R ⧸ Ideal.span ({fee i} : Set R))

lemma Arrow.quasi {f : Hom A B} {fee : I → R}
    (h : Arrow f fee) (hu : ∀ i, IsUnit (fee i)) : f.Quasi := by
  obtain ⟨C,g,hfg,h0,h2,⟨e⟩⟩ := h
  have aux (i) : Subsingleton (R ⧸ Ideal.span ({fee i} : Set R)) := by
    rw [Ideal.Quotient.subsingleton_iff,Ideal.span_singleton_eq_top]
    exact hu i
  have : Subsingleton C.H1 := Function.Injective.subsingleton e.injective
  refine ⟨⟨hfg.inj_h0, fun x => (hfg.exact_h0 x).mp (Subsingleton.elim ..)⟩,
    ⟨?_,fun x => (hfg.exact_h1 x).mp (Subsingleton.elim ..)⟩,
    ⟨?_,fun x => (hfg.exact_h2 x).mp (Subsingleton.elim ..)⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (hfg.exact_δ01_h1 x).mp hx
    rw [Subsingleton.elim y 0,map_zero]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (hfg.exact_δ12_h2 x).mp hx
    rw [Subsingleton.elim y 0,map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
