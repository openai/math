module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate

/-!
# Betti coordinates
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open Nat (Primes)

variable [Palette]

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open _root_.Matrix Matrix

private theorem betti_range (a : Gauss ℤ) :
    ∃ v : refE.cofShape → ℤ, dtOver eqn ℂ (refE.perZ v) = Omega * gArch a := by
  let x : refE.betti := ⟨(dtOver eqn ℂ).symm (Omega * gArch a), wave_gArch a⟩
  exact ⟨refE.ofBetti x, by rw [GS.perZ_ofBetti]; exact LinearEquiv.apply_symm_apply ..⟩

private theorem existsLinear : ∃ e : (refE.cofShape → ℤ) ≃ₗ[ℤ] Gauss ℤ,
    ∀ v, dtOver eqn ℂ (refE.perZ v) = Omega * gArch (e v) := by
  have ex (v : refE.cofShape → ℤ) :
      ∃ a, dtOver eqn ℂ (refE.perZ v) = Omega * gArch a := by
    have h : wave (dtOver eqn ℂ (refE.perZ v) / Omega) = 0 := by
      rw [wave_def, flatExp_def, mul_div_cancel₀ _ Omega_ne, LinearEquiv.symm_apply_apply]
      exact (refE.toBetti v).prop
    obtain ⟨a, ha⟩ := (wave_eq_zero _).mp h
    exact ⟨a, by rw [ha, mul_div_cancel₀ _ Omega_ne]⟩
  choose e he using ex
  have add (x y) : e (x+y) = e x + e y := gArch_injective (mul_left_cancel₀ Omega_ne
    (by rw [map_add, mul_add, ← he, ← he, ← he, map_add, map_add]))

  have inj : Function.Injective e := fun v w h => refE.perZ_injective
    ((dtOver eqn ℂ).injective (by rw [he, he, h]))
  have surj : Function.Surjective e := fun a => by
    obtain ⟨v, hv⟩ := betti_range a
    rw [he] at hv
    exact ⟨v, gArch_injective (mul_left_cancel₀ Omega_ne hv)⟩
  let e' : _ ≃+ _ := { Equiv.ofBijective e ⟨inj, surj⟩ with map_add' := add }
  exact ⟨e'.toIntLinearEquiv, he⟩

def alpha (R : Type*) [CommRing R] : (refE.cofShape → R) ≃ₗ[R] Gauss R :=
  extendGauss R existsLinear.choose

theorem dt_perZ (v : refE.cofShape → ℤ) :
    dtOver eqn ℂ (refE.perZ v) = Omega * gArch (alpha ℤ v) := by
  rw [alpha, extendGauss_int]; exact existsLinear.choose_spec v

variable {R S : Type*} [CommRing R] [CommRing S]

theorem alpha_map (f : R →+* S) (v : refE.cofShape → R) :
    alpha S (f ∘ v) = gMap f (alpha R v) := extendGauss_map ..

theorem alpha_int (v : refE.cofShape → ℤ) :
    alpha R (fun i => v i) = gCast R (alpha ℤ v) := alpha_map (Int.castRingHom R) v

theorem alpha_symm_map (f : R →+* S) (z : Gauss R) :
    (alpha S).symm (gMap f z) = f ∘ (alpha R).symm z :=
  (alpha S).injective (by rw [LinearEquiv.apply_symm_apply, alpha_map,
    LinearEquiv.apply_symm_apply])

theorem alpha_conj_int (v : refE.cofShape → ℤ) :
    alpha ℤ (refE.cof.conj *ᵥ v) = star (alpha ℤ v) := by
  have h : dtOver eqn ℂ (refE.perZ (refE.cof.conj *ᵥ v)) =
      conj (dtOver eqn ℂ (refE.perZ v)) := by
    have e : refE.perZ (refE.cof.conj *ᵥ v) = _ := refE.emptyMotive.perZ_conj v
    rw [e]
    exact dtOver_map _ _ waveConj.comp_algebraMap _
  rw [dt_perZ, dt_perZ, map_mul, Complex.conj_ofReal, ← gArch_star] at h
  exact gArch_injective (mul_left_cancel₀ Omega_ne h)

theorem alpha_conj (v : refE.cofShape → R) :
    alpha R (refE.cof.conj.castInt R *ᵥ v) = star (alpha R v) := by
  induction v using pi_int_induction with
  | cast v =>
      have e : refE.cof.conj.castInt R *ᵥ (fun i => (v i : R)) =
          fun i => ((refE.cof.conj *ᵥ v) i : R) :=
        funext fun i => ((Int.castRingHom R).map_mulVec _ _ _).symm
      erw [e, alpha_int, alpha_int v, alpha_conj_int, gCast_star]
  | add x y h k => rw [mulVec_add, map_add, h, k, map_add, star_add]
  | smul r x h =>
      rw [mulVec_smul, map_smul, h, map_smul]
      ext <;> simp
      ring

theorem endpoint_tor (d : ℕ) (v : refE.cofShape → ℤ) :
    refE.emptyMotive.endpoint d v = tor d (gCast _ (alpha ℤ v)) := by
  apply refE.mapPts_injective qbarComplex
  rw [tor_wave, wave_def, flatExp_def, OneMotive.map_endpoint]
  congr 1
  apply (dtOver eqn ℂ).injective
  change dtOver _ _ (_ • refE.perZ v) = _
  rw [LinearEquiv.apply_symm_apply, map_smul, dt_perZ, smul_eq_mul, div_eq_mul_inv]
  ring

theorem tate_eval (p : Primes) (v : refE.cofShape → ℤ_[p]) (n : ℕ) :
    refE.tateCofEquiv p v n = tor _ (gRed p n (alpha ℤ_[p] v)) := by
  let f := PadicInt.toZModPow (p := p.val) n
  choose w hw using fun i => ZMod.intCast_surjective (f (v i))
  have h : f ∘ v = fun i => (w i : ZMod _) := funext fun i => (hw i).symm
  rw [refE.tateCofEquiv_eval p (fun i => (hw i).symm), endpoint_tor, ← alpha_int, ← h, alpha_map]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
