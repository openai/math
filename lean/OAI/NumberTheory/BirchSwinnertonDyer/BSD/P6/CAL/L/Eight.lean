module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Form
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Dyad

/-!
# The positive mod-eight twist

The exceptional local place is 2. There is no local factor, even
for the twist, as the ramified CM action stays available.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Common
open ZMod (χ₈)

private theorem sqrt_eight :
    ∃ u : AlgebraicClosure ℚ, u^2 = 2 ∧ ∀ g : GalAbs ℚ, g u = χ₈.geo g * u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:AlgebraicClosure ℚ)
    (show 0 < (4:ℕ) from by decide)
  have h8 : z^8 = 1 := by rw [show 8 = 4*2 by rfl, pow_mul, hz]; norm_num
  refine ⟨z-z^3, by linear_combination (z^2-2)*hz, fun g ↦ ?_⟩
  rw [map_sub, map_pow, cycMod_spec g h8, MulChar.geo_apply]
  have cases : ∀ a : (ZMod 8)ˣ,
      (a.val.val = 1 ∧ χ₈ ↑(a⁻¹) = 1) ∨
      (a.val.val = 3 ∧ χ₈ ↑(a⁻¹) = -1) ∨
      (a.val.val = 5 ∧ χ₈ ↑(a⁻¹) = -1) ∨
      (a.val.val = 7 ∧ χ₈ ↑(a⁻¹) = 1) := by decide
  rcases cases (cycMod ℚ 8 g) with ⟨e,r⟩|⟨e,r⟩|⟨e,r⟩|⟨e,r⟩ <;>
    rw [e,r] <;> push_cast
  all_goals grind

private theorem geo_eight : (E 1).GeometricTwist (E 2) χ₈ := by
  obtain ⟨u,hu,hg⟩ := sqrt_eight
  exact EC.pointTwist_of_change χ₈ _ (twist_eq 1 2 u (by
      rw [show 4 = 2*2 from rfl, pow_mul, hu]
      norm_num))
    (by simp) (by simp) rfl rfl hg (by simp [twistVC, scale])

private theorem dyad : (E 2).degree ⟨2,Nat.prime_two⟩ = 0 := by
  exact Prim.degree_at_two 2

private theorem twist_eight : (E 1).Twist (E 2) χ₈ := by
  have h (q : Nat.Primes) :
      (E 2).ap q = χ₈ q.val * (E 1).ap q ∧
      (E 2).degree q = if χ₈ q.val = 0 then 0 else (E 1).degree q := by
    have he : χ₈ q.val = 0 ↔ q.val ∣ 8 := by
      rw [MulChar.apply_eq_zero_iff, ZMod.isUnit_iff_coprime, q.property.coprime_iff_not_dvd,
        not_not]
    by_cases hq : q.val ∣ 8
    · rw [_root_.ite_eq_left (he.mpr hq), he.mpr hq, zero_mul]
      have hq' : q = ⟨2,Nat.prime_two⟩ := by
        rw [show 8 = 2^3 from rfl] at hq
        exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).mp
          (q.property.dvd_of_dvd_pow hq))
      rw [hq']
      exact ⟨(E 2).ap_of_zero dyad, dyad⟩
    · rw [_root_.ite_eq_right (he.not.mpr hq)]
      exact (geo_eight.away hq).symm
  exact ⟨fun q => (h q).1, fun q => (h q).2⟩

theorem an_eight (n : ℕ) :
    (E 2).an n = (if n%2=0 then 0 else if n%8=1 ∨ n%8=7 then 1 else -1) * (E 1).an n := by
  rw [twist_eight.an, ZMod.χ₈_nat_eq_if_mod_eight]

private theorem two : (E 2).conductor = 64 ∧ (E 2).rootNumber = 1 := by
  apply decode_twist
  intro n
  rw [an_eight]
  by_cases hn : n%4 = 1
  · simp only [_root_.ite_eq_right (by omega : n%2 ≠ 0), or_iff_left (by omega : n%8 ≠ 7)]
  · rw [an_one_vanish _ hn, mul_zero, mul_zero]

theorem conductor_two : (E 2).conductor = 64 := two.1

theorem root_two : (E 2).rootNumber = 1 := two.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
