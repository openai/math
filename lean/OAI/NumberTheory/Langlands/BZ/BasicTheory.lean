module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.SmRep.LengthDefs

/-!
# Basic structure theorem: interface

In particular irreducibles are admissible. For cuspidals we give
the compact support property and supercuspidality (no occurrence
in proper inductions). Noncuspidals embed in such inductions.

`[BasicTheory K]` will be proved in a separate block. For global use,
one can take `[AllBasicTheory]` instead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- All smooth matrix coefficients are compactly supported modulo the center. -/
def CompactCoefficients (π : SmRep (MGL n K)) : Prop :=
  ∀ (l : π.dual) (v : π), ∃ C : Set (MGL n K), IsCompact C ∧
    ∀ g : MGL n K, π.eval l (π.ρ g v) ≠ 0 →
      ∃ a : Kˣ, ∃ c ∈ C, g = MGL.scalar (Fin n) a * c

class BasicTheory (K : Type) [NontriviallyNormedField K] : Prop where
  admissible [LocalFld K] [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred) :
    π.Admissible
  cuspidal_compact [LocalFld K] [IsUltrametricDist K]
      {n : ℕ} {π : SmRep (MGL n K)} (hc : Cuspidal π) :
    CompactCoefficients π
  cuspidal_unitary [LocalFld K] [IsUltrametricDist K]
      {n : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred) (hc : Cuspidal π)
      (hω : (central π).IsUnitary) :
    π.Unitarizable
  not_subquotient_ind [LocalFld K] [IsUltrametricDist K]
      {n a b : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred) (hc : Cuspidal π)
      (h : a + b = n) (ha : 0 < a) (hb : 0 < b)
      (σ : SmRep (MGL a K × MGL b K)) :
    ¬ π.IsSubquotient (ind a b h σ)
  embeds_prod [LocalFld K] [IsUltrametricDist K]
      {n : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred) (hc : ¬ Cuspidal π) :
    ∃ (a b : ℕ) (h : a + b = n), 0 < a ∧ 0 < b ∧
      ∃ (σ : SmRep (MGL a K)) (τ : SmRep (MGL b K)),
        σ.Irred ∧ τ.Irred ∧ ∃ f : π.Hom (prodAt h σ τ), Function.Injective f

abbrev AllBasicTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], BasicTheory K

variable [LocalFld K] [IsUltrametricDist K] [BasicTheory K]

lemma Irr.admissible (x : Irr K) : x.rep.Admissible :=
  BasicTheory.admissible x.irred

end OAI.NumberTheory.Langlands.BZ
