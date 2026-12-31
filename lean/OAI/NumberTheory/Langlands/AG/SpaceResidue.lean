module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue fields as bundled algebras
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

/-- Residue field of a prime. -/
abbrev residueAlg (p : PrimeSpectrum A) : CommAlgCat.{0} k :=
  CommAlgCat.of k p.asIdeal.ResidueField

/-- Canonical map to the residue field. -/
def toResidue (p : PrimeSpectrum A) : A ⟶ residueAlg p :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (residueAlg p))

lemma toResidue_apply (p : PrimeSpectrum A) (a : A) :
    toResidue p a = algebraMap A (residueAlg p) a :=
  rfl

@[simp] lemma primeMap_toResidue (p : PrimeSpectrum A)
    (q : PrimeSpectrum (residueAlg p)) :
    primeMap (toResidue p) q = p := by
  rw [Subsingleton.elim q ⊥]
  exact PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField p.asIdeal)

instance (p : PrimeSpectrum A) : Epi (toResidue p) :=
  ⟨fun _ _ h => CommAlgCat.hom_ext <|
    Ideal.ResidueField.algHom_ext (congrArg (·.hom) h)⟩


lemma exists_liftResidue (p : PrimeSpectrum A) (φ : A ⟶ B) (hB : IsField B)
    (q : PrimeSpectrum B) (h : primeMap φ q = p) :
    ∃ ψ, toResidue p ≫ ψ = φ := by
  let := hB.toField
  rw [Subsingleton.elim q ⊥] at h
  have H : RingHom.ker φ.hom = p.asIdeal := congrArg (·.asIdeal) h
  have hu (x) (hx : x ∈ p.asIdeal.primeCompl) : IsUnit (φ.hom x) :=
    isUnit_iff_ne_zero.mpr (show x ∉ RingHom.ker φ.hom from H.symm ▸ hx)
  refine ⟨CommAlgCat.ofHom (Ideal.ResidueField.liftₐ p.asIdeal φ.hom H.ge
      (fun x hx => hu x hx)), CommAlgCat.hom_ext ?_⟩
  exact Ideal.ResidueField.liftₐ_comp_toAlgHom ..

namespace Space

variable {X : Space k}

lemma point_toResidue (x : X A) (p : PrimeSpectrum A) :
    point (X.map (toResidue p) x) ⊥ = point x p := by
  simp

@[elab_as_elim]
lemma Pt.inductionField {motive : X.Pt → Prop} (p : X.Pt)
    (point : ∀ (K : Type) [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
      motive (Space.point x ⊥)) :
    motive p := by
  cases p with
  | point A x p =>
    rw [← point_toResidue]
    exact point (residueAlg p) _

end Space
end OAI.NumberTheory.Langlands.AG
