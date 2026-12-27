module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Spindle.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Grid.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Source.Source

/-!
# Level-32 cusp form, antiderivative, twisted coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open BSD.Common BSD.Modular BSD.Modular.Auto
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Lift CongruenceSubgroup
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open scoped ModularForm MatrixGroups

private theorem primary : Grid.Primary (E 1) := by
  exact Source.coefficients

theorem an_one_vanish (n : ℕ) (h : n % 4 ≠ 1) : (E 1).an n = 0 :=
  primary.an_vanish n h

theorem an_five : (E 1).an 5 = -2 := primary.an_five

theorem an_thirteen : (E 1).an 13 = 6 := primary.an_thirteen

theorem conductor_one : (E 1).conductor = 32 := primary.level.1

theorem root_one : (E 1).rootNumber = 1 := primary.level.2

theorem degree_one (p : Nat.Primes) (hp : p.val ≠ 2) : (E 1).degree p = 2 := by
  rw [EC.degree_two, conductor_one, show 32 = 2^5 by decide]
  rw [← p.property.coprime_iff_not_dvd]
  exact ((Nat.coprime_primes p.property Nat.prime_two).mpr hp).pow_right _

theorem decode_twist (E' : EC ℚ)
    (h : ∀ n, E'.an n = (if n % 8 = 1 then 1 else -1) * (E 1).an n) :
    E'.conductor = 64 ∧ E'.rootNumber = 1 :=
  primary.level_twist E' h

private theorem geo_twist : (E 1).GeometricTwist (E 7) chi :=
  EC.pointTwist_of_change chi _ (twist_eq 1 7 delta (by
      rw [show 4 = 2*2 from rfl, pow_mul, delta_sq]
      norm_num))
    (by simp) (by simp) rfl rfl delta_gal (by simp [twistVC, scale])

theorem an_twist (n : ℕ) : (E 7).an n = chi n * (E 1).an n :=
  (geo_twist.twist chi_prim (fun p hp ↦ degree_one p (by rintro e; rw [e] at hp; omega))).an n

abbrev f := (E 1).form
abbrev F := (E 1).spool

theorem f_cusp : IsCuspForm (Gamma0 32) 2 f := by
  rw [← conductor_one]
  exact (E 1).cusp_form

theorem f_deck : f ∣[(2:ℤ)] deck = -f :=
  Spindle.deck_sign _ conductor_one (fun n hn ↦ an_one_vanish _ (by obtain ⟨_,rfl⟩ := hn; omega))

theorem F_hecke {p : ℕ} [NeZero p] (hp : p.Prime) (hp' : p ≠ 2) (z : ℍ) :
    ∑ i : Hecke.Idx p, F (nbr i z) = (E 1).an p * F z :=
  Spindle.hecke _ conductor_one hp hp' z

theorem F_cap (γ : SL(2,ℤ)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ ∀ z : ℍ, F (γ • z) = φ (qParam 32 z) :=
  Spindle.cap _ conductor_one γ

theorem F_cap_inf :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧
      (∀ z : ℍ, F z = φ (qParam 1 z)) ∧ φ 0 = 0 ∧ HasDerivAt φ 1 0 :=
  Spindle.cap_inf _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
