module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Read

/-!
# A key at augmentation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


variable (hp : p.val ≠ 2) (τ : Branch p)
local notation "s" => sign τ

def knot : O p := band s (gCast Z (mouth s))

include hp in

theorem knot_unit : IsUnit (knot τ) := by
  have e := band_gUnit (sign_cases τ) (gCast Z (mouth s))
  rw [mouth_spec, one_smul] at e
  exact isUnit_of_mul_isUnit_left (by rw [knot,e]; exact (free_ref hp).delta)

def keyUnit := (plus_unit hp).unit / (knot_unit hp τ).unit

theorem key_knot : (keyUnit hp τ).val * knot τ = 1 + gI := by
  exact congrArg Units.val (div_mul_cancel (plus_unit hp).unit (knot_unit hp τ).unit)

theorem key_swap :
    (keyUnit hp τ).val * (s : O p) = -gI * star (keyUnit hp τ).val := by
  have e := congrArg star (key_knot hp τ)
  rw [star_mul',star_add,star_one,star_gI_ref] at e
  apply (knot_unit hp τ).mul_left_inj.mp
  -- multiply RHS by knot = -s star knot.
  conv_lhs => rw [mul_right_comm, key_knot]
  have hz : knot τ = -((s : O p) * star (knot τ)) := by rw [knot,minus_band (sign_cases τ),neg_neg]
  conv_rhs => rw [hz]
  linear_combination -(s : O p) * gI * e + (s : O p) * gI_sq_ref (R := Z)

variable (R S : Type) [CommRing R] [CommRing S] [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
local notation "ι" => algebraMap Z R

def byUnit (u : (Gauss R)ˣ) : Gauss R ≃ₗ[R] Gauss R where
  toFun z := u.val * z
  invFun z := (u⁻¹).val * z
  left_inv z := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' := mul_add _
  map_smul' _ _ := mul_smul_comm ..

def pitchKey : (refE.cofShape → R) ≃ₗ[R] Gauss R :=
  (cross R).symm.trans (byUnit R (gUnits ι (keyUnit hp τ)))

theorem pitch_cross (x) :
    pitchKey hp τ R (cross R x) = gMap ι (keyUnit hp τ).val * x := by
  rw [pitchKey, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

variable {R S}

theorem pitch_map (f : R →ₐ[Z] S) (x) :
    pitchKey hp τ S (f.toRingHom ∘ x) = gMap f.toRingHom (pitchKey hp τ R x) := by
  obtain ⟨x,rfl⟩ := (cross R).surjective x
  rw [← cross_map f.toRingHom, pitch_cross, pitch_cross, map_mul]
  congr 1
  ext <;> simp

variable (χ : Ch p)
local notation "ρ" => rep p (close hp τ χ)

theorem pitch_pos {g} (hg : g ∈ gSub) (x) :
    pitchKey hp τ R (act (pushM ι ρ g) x) =
      gMap ι (κ p g • (χ.val (betaMod p g)).val) * pitchKey hp τ R x := by
  obtain ⟨x,rfl⟩ := (cross R).surjective x
  rw [rep_map_at, close_pos hp τ χ hg, Algebra.algebraMap_self_apply, smul_act,
    mat_act, skew_pos hg,map_smul,pitch_cross,pitch_cross,gMap_smul,
    smul_mul_assoc]
  rw [mul_left_comm]

theorem pitch_arch (x) :
    pitchKey hp τ R (act (pushM ι ρ c) x) = -gI * star (pitchKey hp τ R x) := by
  obtain ⟨x,rfl⟩ := (cross R).surjective x
  rw [rep_map_at, close_real, κ_conj,map_neg,map_one,map_neg,map_one,smul_act,
    neg_one_smul,mat_act,skew_conj,map_neg,pitch_cross,pitch_cross,
    ← mul_assoc, ← map_mul, mul_neg, key_swap]
  simp [mul_assoc,star_mul']

theorem pitch_Z (x) :
    pitchKey hp τ Z (cross Z x) = (keyUnit hp τ).val * x := by
  rw [pitch_cross]
  congr 1

theorem pitch_rod : IsUnit (pitchKey hp τ Z (rod τ)).re := by
  obtain ⟨x,hx⟩ := (cross Z).surjective (rod τ)
  have e : (orientation : O p) * x = star (gUnit s) := by
    have d := alpha_cross x
    rw [hx] at d
    unfold rod at d
    rw [alpha_int,alpha_vane,gCast_gUnit] at d
    rw [d,star_mul',star_intCast,star_star]
  have d : (orientation : O p) * x * gUnit s = 1 := by
    rw [e]
    rcases sign_cases τ with h|h <;> simp [h,gJ, ← sq]
  have b : knot τ * gUnit s = gDelta := by
    rw [knot,band_gUnit (sign_cases τ),mouth_spec,one_smul]
  have m : gDelta * ((orientation : O p) * pitchKey hp τ Z (rod τ)) = 1 + gI := by
    rw [← hx,pitch_Z, ← b, ← key_knot hp τ]
    linear_combination knot τ * (keyUnit hp τ).val * d
  have g := congrArg QuadraticAlgebra.im m
  rw [im_gDelta_mul, gTrace_apply] at g
  simp at g
  rw [← mul_assoc] at g
  exact isUnit_of_mul_isUnit_right (g.symm ▸ isUnit_one)

variable {hp τ χ} {o : Gauge} {N : Γ → Gauss ℤ_[p]}

theorem pitch_echo (h : Record p o (close hp τ χ) 1 N) (g) :
    pitchKey hp τ Z (sound τ (mouth s) N g) = (1 + gI) * N g := by
  rw [sound,h.mirror.echo_eq,pitch_Z, ← mul_assoc, ← knot, key_knot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
