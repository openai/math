module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBBasis
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The Frobenius of a ring with p-basis is fpqc. -/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
  {t : R} (h : PB p t)

lemma sp_fro_apply (x : Sp R) : Sp.map (fro p h.char) x = x := by
  rw [fro, ← Scheme.iterateFrobenius_Sp']
  rfl

lemma fpqc_fro :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (Sp.map (fro p h.char)) :=
  ⟨⟨⟨fun x => ⟨x,h.sp_fro_apply x⟩⟩, Flat.SpecMap_iff.mpr h.faithfullyFlat.flat⟩, inferInstance⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
