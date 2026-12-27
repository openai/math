module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Group
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

variable {k : Type} [Field k]
    {G : Type} [Group G] (e : G ≃* Γ k)

private def equiv : Multiplicative k ≃* U e :=
  MulEquiv.ofBijective (translation e).rangeRestrict
    ⟨fun _ _ h => by
        replace h := congrArg (fun x : U e => (e x).left) h
        change (e (translation e _)).left = (e (translation e _)).left at h
        simpa [e_translation] using h,
      by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩⟩

variable [Finite k]

theorem exists_ne_one : ∃ χ : U e →* ℂ, χ ≠ 1 := by
  obtain ⟨x, h⟩ := exists_ne (1 : Multiplicative k)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ h
  refine ⟨(Units.coeHom ℂ).comp (φ.comp (equiv e).symm.toMonoidHom), fun hh => hφ (Units.ext ?_)⟩
  have g := DFunLike.congr_fun hh (equiv e x)
  simpa using g

theorem nonreal (o : Odd (Nat.card k)) (χ : U e →* ℂ) (h : χ ≠ 1) :
    ∃ x, (χ x).im ≠ 0 := by
  have : Finite (U e) := Finite.of_equiv _ (equiv e).toEquiv
  by_contra! real
  apply h
  ext x
  have hx : ((χ x).re : ℂ) = χ x := Complex.ext rfl (real x).symm
  change χ x = 1
  rw [← hx, Complex.ofReal_eq_one]
  apply o.pow_injective
  dsimp only
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, hx, one_pow, Complex.ofReal_one, ← map_pow,
    show Nat.card k = Nat.card (U e) from Nat.card_congr (equiv e).toEquiv,
    pow_card_eq_one', map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
