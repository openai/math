module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayTheta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker

/-!
# The augmentation data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant

open Common Patch Duplex Function
open scoped West
open Nat (Primes)

variable {p : Primes}
local notation "J" => refE.cofShape
local notation "Z" => ℤ_[p]
local notation "S₂" => ({(Subtype.mk 2 Nat.prime_two),p} : Finset Primes)

/-- Augmentation data used to prove primitivity. -/
structure Aria (hp : p.val ≠ 2) (χ : Ch p) where
  o : Gauge
  rot : betaMod p o.σ = gIU
  ρ : RepMat Γ J Z
  D : Screen Z (Γ × J)
  model : Model S₂ ρ D
  v : J → Z
  z : Γ → J → Z
  postRel : Relative S₂ ρ (post ρ v)
  zRel : Relative S₂ ρ z
  h : Z
  credit : D.Credit ![uncurry (post ρ v), uncurry z] h
  Y (R : Type) [CommRing R] [Algebra Z R] : (J → R) ≃ₗ[R] Gauss R
  move {R S : Type} [CommRing R] [CommRing S] [Algebra Z R] [Algebra Z S]
    (f : R →ₐ[Z] S) (x) :
    Y S (f ∘ x) = gMap f.toRingHom (Y R x)
  play {R : Type} [CommRing R] [Algebra Z R] {g} (hg : g ∈ gSub) (x) :
    Y R (act (pushM (algebraMap Z R) ρ g) x) =
      gMap (algebraMap Z R) (κ p g • (χ.1 (betaMod p g)).val) * Y R x
  conj {R : Type} [CommRing R] [Algebra Z R] (x) :
    Y R (act (pushM (algebraMap Z R) ρ qbarConj) x) = -gI * star (Y R x)
  unit : IsUnit (Y Z v).re
  pitch {u} (hu : Quarter p u) :
    ∃ r : Z, IsUnit r ∧
      algebraMap Z (O p) r =
        (2 - (χ.1 gIU).val - (χ.1 (gIU⁻¹)).val) *
        (2 * gNorm u - (χ.1 gIU).val - (χ.1 (gIU⁻¹)).val) ∧
      ∀ g, r • Y Z (z g) =
        (1 + gI) * ∑ d, o.k p g ((spin hp).symm d (rayTheta hu)) • (χ.1 d).val

/-- The finite, simultaneous test. -/
def Pressure (hp : p.val ≠ 2) : Prop :=
  ∀ b, Anchors p b →
    ∀ A : (χ : {χ // On b χ}) → Aria hp χ.1,
      ∀ χ, (A χ).D.volume ≠ ⊥ ∧ IsUnit (A χ).h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
