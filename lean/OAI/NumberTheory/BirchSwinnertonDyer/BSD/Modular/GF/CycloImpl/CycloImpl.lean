module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Aut
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Surjectivity facts used in Cyclo. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.CycloImpl

lemma hit (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ (σ : ℂ ≃+* ℂ) (z : ℂ), IsPrimitiveRoot z N ∧ σ z = z ^ u.val.val := by
  obtain ⟨x,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  have e : IsPrimitiveRoot (x ^ u.val.val) N := h.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have m : IsConjRoot ℚ (x ^ u.val.val) x :=
    (Polynomial.cyclotomic_eq_minpoly_rat e (NeZero.pos _)).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _))
  obtain ⟨s,hs⟩ := m.exists_algEquiv
  obtain ⟨σ,rfl⟩ := Geo.autRat_surjective s
  exact ⟨σ,qbarComplex x,h.map_of_injective qbarComplex.injective,
    by rw [← Geo.qbarComplex_autRat,hs,map_pow]⟩


lemma fixed (x : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ x = x) : ∃ c : ℚ, ↑c = x := by
  obtain ⟨y,rfl⟩ := (Geo.mem_range_qbarComplex x).mpr
    (Geo.isAlgebraic_of_finite_orbit x ((Set.finite_singleton x).subset (by rintro _ ⟨σ,rfl⟩; exact h σ)))
  have k (s : Gal(AlgebraicClosure ℚ/ℚ)) : s y = y := by
    obtain ⟨σ,rfl⟩ := Geo.autRat_surjective s
    exact qbarComplex.injective <| (Geo.qbarComplex_autRat ..).trans (h σ)
  obtain ⟨r,rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed y).mpr k
  exact ⟨r, (qbarComplex.commutes r).symm⟩


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.CycloImpl
