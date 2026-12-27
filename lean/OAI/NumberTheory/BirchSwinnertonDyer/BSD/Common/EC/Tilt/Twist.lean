module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p}

local notation "Ω" => AlgebraicClosure ℚ

private theorem auth {N : ℕ} [NeZero N] (χ : DirichletCharacter ℤ N)
    (i : A.toGS.bc (algebraMap ℚ Ω) ≅ E.toGS.bc (algebraMap ℚ Ω))
    (hi : ∀ (g : GalAbs ℚ) x, g • twistPoints i x = χ.geo g • twistPoints i (g • x))
    (g : GalAbs ℚ) : i.hom.gal g = χ.geo g • i.hom := by
  refine GS.hom_ext_ac (a := RingHom.id Ω) (fun x => ?_)
  change (i.hom.gal g).onBase x = (χ.geo g • i.hom).onBase x
  rw [GS.NatHom.zsmul_onBase,GS.NatHom.gal_onBase]
  change A.pts Ω at x
  refine (hi g (g⁻¹ • x)).trans ?_
  rw [smul_inv_smul]
  rfl

public theorem twist (A : EC ℚ) {d : ℕ}
    (χ : DirichletCharacter ℤ (p.val ^ d))
    (f : Λ p ≃ₐ[ℤ_[p]] Λ p) (cf : Continuous f)
    (w : ∀ g, f (wind τ g) = χ.geo g * wind σ g) :
    ∃ (E : EC ℚ) (T : Tilt A E τ σ), T.n = 1 ∧ T.f = f := by
  obtain ⟨E,he⟩ := A.exists_twist χ
  obtain ⟨i,hi⟩ := he
  refine ⟨E,⟨⟨χ.geo,χ.geo_continuous⟩,i.hom,auth χ i hi,1,one_pos,i.inv,by simp,
    by simp,?_,f,cf,w⟩,rfl,rfl⟩
  intro q hq
  have hn : ¬ q.val ∣ p.val ^ d := fun h => hq (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow h)))
  let g := (ratPlace q).arithFrob
  have eq : χ.geo g = χ q.val := by
    refine Eq.trans ?_ (χ.geo_geomFrob (ratPlace q) hn)
    have : χ.geo g * χ.geo (g⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    change _ = χ.geo (g⁻¹)
    rcases Int.isUnit_iff.mp ((Group.isUnit g).map χ.geo) with h|h <;>
      rw [h] at this ⊢ <;> linarith
  change _ ∧ _ = χ.geo g * _
  rw [eq]
  exact GeometricTwist.away ⟨i,hi⟩ hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt
