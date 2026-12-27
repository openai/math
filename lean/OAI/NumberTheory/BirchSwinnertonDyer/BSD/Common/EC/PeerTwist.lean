module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import Mathlib.Analysis.Analytic.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Prescribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

public theorem twin_except (E F : EC ℚ) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    ∃ T, E.Twin T ∧ analyticOrderAt T.entireL 1 = j ∧ ¬ T.Isogenous F.toGS := by
  let M := 8 * E.conductor * F.conductor
  have h8 : 8 ∣ M := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hE : E.conductor ∣ M := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hF : F.conductor ∣ M := dvd_mul_left ..
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) E.conductor_pos) F.conductor_pos
  obtain ⟨d, hd, _, h1, _, ⟨T, tw⟩, ok⟩ :=
    (E.prescribed M hM h8 hE j hj).nonempty
  obtain ⟨ord, hc, _⟩ := ok T tw
  obtain ⟨i, _⟩ := tw
  refine ⟨T, ⟨i⟩, ord, fun iso => ?_⟩
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd hd.ne'
  let q : Nat.Primes := ⟨p,pp⟩
  have bad : p ∣ T.conductor := by
    rw [hc, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _
  have good : ¬p ∣ F.conductor := by
    intro h
    let r : ZMod M →+* ZMod p := ZMod.castHom (dvd_trans h hF) _
    have k : (d : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.mpr hp
    have : Fact p.Prime := ⟨pp⟩
    apply zero_ne_one (α := ZMod p)
    simpa [k] using congrArg r h1
  have eq : T.degree q = 2 := (degree_isogenous iso q).trans ((F.degree_two q).mpr good)
  exact (T.degree_two q).mp eq bad

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
