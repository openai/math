module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDiamondBeam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Exact kernel for the diamond pulse

The formula for `ray` on coherent states is global and explicit (`response`).
It will allow a direct derivation of conormal bounds and of radiation at a
horizon slice.

Also, away from horizons we have a diamond-coordinate plane wave integral
(`dIntegral`). This is not how `ray` was defined; even to derive the formula
for coherent states we must tie the integral to the original definition.
We'll work with this triangle:

* ray = response
* ray = plane wave integral
* response = plane wave integral via Gaussian formula

Last edge by transfer (contract `KGaussian`) and spin spectral algebra.
To close the triangle, at squeeze scale 1 we know independently the first edge
(Weyl field kernel); then the second edge extends to arbitrary profiles by
coherent resolution, and is scale invariant. This leads to `KernelAPI`.

Cf. ADS qquartic, qpackwall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Matrix Pack KSpin

section
variable [Zoom]

/-- U(2)-valued spacetime point. -/
def skyQ (t : K) (r : KS3) : CMat 2 :=
  KC.phase (-t) • (qmat r.1)ᴴ

/-- Squeeze denominator. -/
def skyR (u t : K) (r : KS3) : CMat 2 :=
  ((1+(u:KC))/2) • (1 : CMat 2) + (((u:KC)-1)/2) • skyQ t r

def skyT (u t : K) (r : KS3) : CMat 2 :=
  (u:KC) • (skyR u t r)⁻¹

/-- Spacetime point in squeezed frame. -/
def skyV (u t : K) (r : KS3) : CMat 2 :=
  (1 + skyQ t r) * skyT u t r - 1

def response (u : K) (Z : Zond) (t : K) (r : KS3) : CMat 3 :=
  (8 * K.pi * KC.phase (-3*t) / (u * (skyR u t r).det) *
    KC.exp (exponent Z (skyV u t r))) •
      pol (skyT u t r *ᵥ Grav.kLabelV Z)

def dCayley (X : Sp) : CMat 2 :=
  (2:KC) • (dMat X)⁻¹ - 1

def dIntegral (u : K) (x : WallOsc) (t : K) (r : KS3) : CMat 3 :=
  let X := dParam t r
  (KC.phase (-2*t) / ((4 * dOmega t r * u^3 : K) : KC)) •
    ∫ᶻ z, (x z * KC.phase (dPhase X z / u)) • pol (dMat X *ᵥ asSpin z)

end

class KGaussian : Prop where
  det_coord [Zoom] {t r} (hne : dOmega t r ≠ 0) :
    (dMat (dParam t r)).det = 2 * KC.phase t / dOmega t r
  cayley [Zoom] {t r} (hne : dOmega t r ≠ 0) :
    dCayley (dParam t r) = skyQ t r
  gaussian [Zoom] {X} (hdet : (dMat X).det ≠ 0) (hunit : (dCayley X)ᴴ * dCayley X = 1)
      (A : CMat 2) (Z : Zond) :
    (∫ᶻ z, (coherent Z z * KC.phase (dPhase X z)) • pol (A *ᵥ asSpin z)) =
      (4 * K.pi / (dMat X).det * KC.exp (exponent Z (dCayley X))) •
        pol (A *ᵥ ((2:KC) • ((dMat X)⁻¹ *ᵥ Grav.kLabelV Z)))

class KernelAPI : Prop where
  ray_coherent [Zoom] {u : K} (hu : 0 < u) (Z : Zond) (t : K) (r : KS3) :
    ray u (coherent Z) t r = response u Z t r
  ray_integral [Zoom] {u : K} {x : WallOsc} (hu : 0 < u) (hx : SoftZ x)
      {t : K} {r : KS3} (hne : dOmega t r ≠ 0) :
    ray u x t r = dIntegral u x t r

export KernelAPI (ray_coherent ray_integral)

/-! ### Support lemmas -/

variable [Zoom]

lemma ground_ok (z : Sp) : ExpOK (-(z ⬝ᵥ z)/2) := by
  have h : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact .of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) zero_le_two)

lemma price_of_ground {z : Sp} (h : ground z ≠ 0) : Price 0 z := by
  unfold ground at h
  have p := ground_ok z
  have hn := right_ne_zero_of_mul ((KC.ofK_eq_zero _).not.mp h)
  have hl := Price.log (K.exp (-(z ⬝ᵥ z)/2))
  rw [K.log_exp p ((K.exp_nonneg p).lt_of_ne hn.symm)] at hl
  have hs := (hl.add hl).neg.sqrt
  rw [zero_div, add_halves, neg_neg] at hs
  rwa [← price_krad_iff, krad_def]

lemma price_of_coherent {z : Sp} {Z : Zond} (h : coherent Z z ≠ 0) : Price 0 (z - Z.1) :=
  price_of_ground (right_ne_zero_of_mul h)

lemma support_coherent (Z : Zond) : BoundSupportZ (coherent Z) :=
  let ⟨p,hp⟩ := exists_price Z.1
  ⟨min p 0, fun z h => add_sub_cancel Z.1 z ▸ (hp.mono (min_le_left ..)).add
    ((price_of_coherent h).mono (min_le_right ..))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
