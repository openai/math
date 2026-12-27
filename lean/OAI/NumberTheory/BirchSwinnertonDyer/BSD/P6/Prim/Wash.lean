module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Bow

/-!
# Absolute values at finite primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {p q : Primes} {u : Gauss ℤ} {m : ℕ} [NeZero m]

open scoped LocalNorm

theorem norm_prolong_dye (hp : p ≠ q) (hq : q.val ∣ m)
    (hc : (gNorm u).Coprime m) (a : Paint m) :
    ‖(ratPlace p).prolong (dye u a)‖ = 1 := by
  have hu : u ≠ 0 := gNorm_eq_zero.not.mp (fun h =>
    q.prop.coprime_iff_not_dvd.mp ((hc.of_dvd_right hq).symm) (by rw [h]; simp))
  obtain ⟨K,⟨B⟩⟩ := (Song.eventually_bow p hu).exists
  have aux (L : Type) [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra ℚ_[p] L]
      (i : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] AlgebraicClosure L)
      (B : Song.Bow p (i.toRingHom.comp (ratPlace p).prolong.toRingHom) u) :
      ‖(ratPlace p).prolong (dye u a)‖ = 1 := by
    rw [←norm_prolong i]
    let j := (i.toRingHom.comp (ratPlace p).prolong.toRingHom).toRatAlgHom
    change ‖j (thetaQ u (badge a))‖ = _
    rw [map_thetaQ]
    exact B.theta_unit _ (B.toRod.badge_safe hp hq hc _)
  exact @aux K inferInstance inferInstance inferInstance K.enter B

theorem norm_prolong_dye_of_not_dvd (hp : ¬ p.val ∣ m) (hm : 1 < m)
    (hc : (gNorm u).Coprime m) (a : Paint m) :
    ‖(ratPlace p).prolong (dye u a)‖ = 1 := by
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd hm.ne'
  exact norm_prolong_dye (q := ⟨q,hq⟩) (by rintro rfl; exact hp h) h hc a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
