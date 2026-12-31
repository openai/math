module

public import OAI.NumberTheory.Langlands.LocalFieldDegree

import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Frobenius lifts

For the characterization on residues see `residueGal_eq_frob` in
`ResidueGalSurjective`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AbsGal

open Multiplicative

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem degree_surjective : Function.Surjective (degree K) := by
  intro z
  obtain ⟨σ, h⟩ := residueGal_surjective K (AlgClosure K) (ZHat.frob _ _ z)
  exact ⟨σ, ZHat.frob_injective _ _ ((residueGal_eq_frob K σ).symm.trans h)⟩

/-- A chosen lift of arithmetic Frobenius. -/
def aFrob : AbsGal K := (degree_surjective K (ofAdd 1)).choose

/-- A chosen lift of geometric Frobenius. -/
@[expose] def gFrob : AbsGal K := (aFrob K)⁻¹

@[simp] lemma degree_aFrob : degree K (aFrob K) = ofAdd 1 :=
  (degree_surjective K (ofAdd 1)).choose_spec

@[simp] lemma degree_gFrob : degree K (gFrob K) = ofAdd (-1) := by
  rw [gFrob, map_inv, degree_aFrob]
  rfl

end OAI.NumberTheory.Langlands.AbsGal
