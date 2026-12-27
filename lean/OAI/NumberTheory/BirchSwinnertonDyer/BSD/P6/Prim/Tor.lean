module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Torsion labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] {d : ℕ}

/-- A multiplication preimage after extension was already defined before. -/
theorem lift_division [IsAlgClosed K] (hd : d ≠ 0) (f : K →ₐ[ℚ] L) (P : refE.pts K)
    (Q : refE.pts L) (h : d • Q = refE.mapPts f P) :
    ∃ R, refE.mapPts f R = Q := by
  have := Algebra.charZero_of_charZero ℚ K
  have : NeZero d := ⟨hd⟩
  obtain ⟨R, rfl⟩ := refE.surjective_nsmul (algebraMap ℚ K) d P
  have e : d • (Q - refE.mapPts f R) = 0 := by rw [smul_sub, h, map_nsmul, sub_self]
  obtain ⟨T, hT⟩ := (refE.bijective_ntors_map _ f.comp_algebraMap d).2 ⟨_, e⟩
  refine ⟨T.val + R, ?_⟩
  rw [map_add]
  exact eq_sub_iff_add_eq.mp (congrArg Subtype.val hT)

private theorem wave_div_zero (hd : d ≠ 0) (a : Gauss ℤ) :
    wave (gArch a / d) = 0 ↔ gCast (ZMod d) a = 0 := by
  have hz : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  rw [wave_eq_zero, gCast_mod_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, gArch_injective (by rw [map_mul, map_natCast, hb, mul_div_cancel₀ _ hz])⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b, by rw [map_mul, map_natCast, mul_div_cancel_left₀ _ hz]⟩

theorem exists_tor (d : ℕ) : ∃ t : Gd d →+ refE.pts Qa,
    ∀ a, refE.mapPts qbarComplex (t (gCast _ a)) = wave (gArch a / d) := by
  rcases eq_or_ne d 0 with rfl|hd
  · exact ⟨0, by simp⟩
  have lift (u : Gd d) : ∃ P, ∀ a, gCast _ a = u →
      refE.mapPts qbarComplex P = wave (gArch a / d) := by
    obtain ⟨b,rfl⟩ := gCast_mod_surjective d u
    obtain ⟨P,hP⟩ := lift_division hd qbarComplex 0 (wave (gArch b / d)) (by
      rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hd), wave_gArch,
        map_zero])
    exact ⟨P, fun a h => by rw [hP, ← sub_eq_zero, ← map_sub, ← sub_div, ← map_sub,
      wave_div_zero hd, map_sub, h, sub_self]⟩
  choose t ht using lift
  refine ⟨⟨⟨t, ?_⟩, ?_⟩, fun a => ht _ _ rfl⟩
  · exact refE.mapPts_injective qbarComplex (by rw [ht _ 0 (map_zero _), map_zero, zero_div,
      map_zero, map_zero])
  intro u v
  obtain ⟨a,rfl⟩ := gCast_mod_surjective d u
  obtain ⟨b,rfl⟩ := gCast_mod_surjective d v
  exact refE.mapPts_injective qbarComplex (by
    change refE.mapPts _ (t _) = refE.mapPts _ (t _ + t _)
    rw [ht _ _ (map_add _ _ _), map_add, add_div, map_add, map_add, ht _ _ rfl, ht _ _ rfl])

def tor (d : ℕ) : Gd d →+ refE.pts Qa := (exists_tor d).choose

theorem tor_wave (d : ℕ) (a : Gauss ℤ) :
    refE.mapPts qbarComplex (tor d (gCast _ a)) = wave (gArch a / d) :=
  (exists_tor d).choose_spec a

theorem tor_injective (hd : d ≠ 0) : Function.Injective (tor d) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  obtain ⟨a,rfl⟩ := gCast_mod_surjective d u
  rw [← wave_div_zero hd, ← tor_wave, hu, map_zero]

theorem cm_tor (a : Gauss ℤ) (u : Gd d) :
    cm a (tor d u) = tor d (gCast _ a * u) := by
  obtain ⟨b,rfl⟩ := gCast_mod_surjective d u
  apply refE.mapPts_injective qbarComplex
  rw [map_cm, tor_wave, cmC_wave, ← map_mul, tor_wave, map_mul gArch, mul_div_assoc]

@[simp] theorem smul_tor (u : Gd d) : d • tor d u = 0 := by
  rw [← map_nsmul]
  have : (d:Gd d) = 0 := by ext <;> simp
  rw [nsmul_eq_mul, this, zero_mul, map_zero]

theorem tor_range (hd : d ≠ 0) (P : refE.pts Qa) :
    (∃ u, tor d u = P) ↔ d • P = 0 := by
  constructor
  · rintro ⟨u,rfl⟩; exact smul_tor u
  intro h
  obtain ⟨z,hz⟩ := wave_surjective (refE.mapPts qbarComplex P)
  obtain ⟨a,ha⟩ := (wave_eq_zero (d • z)).mp (by
    rw [map_nsmul, hz, ← map_nsmul, h, map_zero])
  refine ⟨gCast _ a, refE.mapPts_injective qbarComplex ?_⟩
  rw [tor_wave, ha, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hd), hz]

theorem tor_drop {k N : ℕ} (h : N = k * d) (hne : N ≠ 0) (u : Gd N) :
    k • tor N u = tor d (gMod (show d ∣ N from h ▸ dvd_mul_left ..) u) := by
  subst N
  obtain ⟨a,rfl⟩ := gCast_mod_surjective _ u
  apply refE.mapPts_injective qbarComplex
  rw [map_nsmul, tor_wave, ← map_nsmul wave, nsmul_eq_mul, gMod_cast, tor_wave]
  congr 1
  rw [Nat.cast_mul, ← div_div, ← mul_div_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast left_ne_zero_of_mul hne)]

theorem map_qbarConj (P : refE.pts Qa) :
    refE.mapPts qbarComplex (qbarConj • P) = refE.mapPts waveConj (refE.mapPts qbarComplex P) := by
  have e : qbarComplex.comp qbarConj.toAlgHom = waveConj.comp qbarComplex :=
    AlgHom.ext qbarComplex_qbarConj
  rw [GS.smul_pts, GS.mapPts_mapPts, e, GS.mapPts_mapPts]

theorem conj_tor (u : Gd d) : qbarConj • tor d u = tor d (star u) := by
  obtain ⟨a,rfl⟩ := gCast_mod_surjective _ u
  apply refE.mapPts_injective qbarComplex
  rw [map_qbarConj, tor_wave, map_wave_conj, ← gCast_star, tor_wave]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
