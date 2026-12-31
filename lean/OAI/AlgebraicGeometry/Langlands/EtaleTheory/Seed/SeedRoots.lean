module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed.Seed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.HasRoots.Roots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Special

/-! # Sheets have roots -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed

open StrictLocal CategoryTheory NumberTheory.Langlands.AG Space

variable {U : Spc} {K : Type} [Field K] [IsAlgClosed K] {p : spec K ⟶ U}

public lemma roots (h : Seed p) (s : Sheet U) : HasRoots s.A := by
  cases subsingleton_or_nontrivial s.A
  · exact fun _ _ _ => ⟨0,Subsingleton.elim ..⟩
  obtain ⟨a,e⟩ := h.through s
  let := a.toAlgebra
  exact roots_of_aic K (h.inj _ _ e) (h.closed _ _ e)

public lemma residue_roots (h : Seed p) (s : Sheet U)
    {R : Type} [CommRing R] [IsLocalRing R] (f : U ⟶ spec R) :
    HasRoots (s.residueRing f) :=
  (h.roots s).quotient (s.red f) Ideal.Quotient.mk_surjective

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed
