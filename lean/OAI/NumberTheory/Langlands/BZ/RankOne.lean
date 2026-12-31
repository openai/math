module

public import OAI.NumberTheory.Langlands.BZ.Central
public import OAI.NumberTheory.Langlands.BZ.Char
import OAI.NumberTheory.Langlands.Decompose

/-!
# Rank one as characters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

lemma HasCentral.rho_one {π : SmRep (MGL 1 K)} {χ : LocalChar K}
    (h : HasCentral π χ) (g : MGL 1 K) (v : π) :
    π.ρ g v = (χ (MGL.det g) : ℂ) • v := by
  simpa only [MGL.scalar_det_fin_one] using h (MGL.det g) v

variable [LocalFld K] [IsUltrametricDist K]

lemma hasCentral_char (χ : LocalChar K) :
    HasCentral (SmRep.char (detChar (n := 1) χ)) χ := by
  simpa only [pow_one, one_mul] using! (hasCentral_trivial (n := 1)).detTwist χ

namespace Irr

@[simp] lemma central_ofChar (χ : LocalChar K) : (ofChar χ).central = χ :=
  (hasCentral_char χ |>.of_iso (rep_ofChar χ).symm).central_eq

lemma ofChar_injective : Function.Injective (ofChar (K := K)) :=
  Function.LeftInverse.injective central_ofChar

@[simp] lemma slope_ofChar (χ : LocalChar K) : (ofChar χ).slope = χ.exponent := by
  simp [slope]

lemma ofChar_central {x : Irr K} (hx : x.rank = 1) : ofChar x.central = x := by
  let σ := x.repAt hx
  have hσ : σ.Irred := x.irred_repAt hx
  have := hσ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : σ)
  let χ := detChar (n := 1) x.central
  let f : (SmRep.char χ).Hom σ :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v, fun g z => by
      change ((χ g : ℂ) * _) • v = _
      rw [mul_smul, (x.hasCentral_repAt hx).rho_one]
      rfl⟩
  have ne : f ≠ 0 := by
    intro h
    apply hv
    calc v = f (1 : ℂ) := (one_smul ℂ v).symm
         _ = 0 := by rw [h]; rfl
  have hi : (SmRep.char χ).Irred := SmRep.irred_of_isoLine (.refl ℂ ℂ)
  exact (ofRep_eq_iff hi hx).mpr (hi.isIso hσ ne)

lemma eq_ofChar_iff (x : Irr K) (χ : LocalChar K) :
    x = ofChar χ ↔ x.rank = 1 ∧ x.central = χ :=
  ⟨by rintro rfl; exact ⟨rfl, central_ofChar _⟩, by rintro ⟨hx, rfl⟩; exact (ofChar_central hx).symm⟩

lemma ext_rank_one {x y : Irr K} (hx : x.rank = 1) (hy : y.rank = 1)
    (h : x.central = y.central) : x = y :=
  (ofChar_central hx).symm.trans ((congrArg ofChar h).trans (ofChar_central hy))

@[simp] lemma ofChar_one : ofChar 1 = triv K 1 :=
  ((eq_ofChar_iff _ _).mpr ⟨rfl, central_triv 1⟩).symm

end Irr

end OAI.NumberTheory.Langlands.BZ
