module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTKMode

/-!
# Spinor plane waves and conormal estimates in the quotient field

Contract: `Diamond.ZoomAPI`.

This file concerns the Weyl field of an installed packet in cell variables.
`ray` is the primary pulse: full reflective installation adds its image centered
at the antipode. We give the diamond formula (`ZoomAPI.plane`) and estimates including:

* exact support in a thin neighborhood of the null cone;
* price, interpolating between focus and wave zone;
* arc regularity (encoding smoothness with symbol estimates), in ordinary coordinates
  and with scale-adapted increments parallel to either characteristic.

Cf. ADS:

* momentum-spinor representation of a free field;
  here writing the answer in the compact frame (hence `dMat` on spinors
  and overall factors). Only spin 2. With the squeeze, phase scale is the reciprocal cell size.
* direct plus reflected, here giving just the positive chiral
  Weyl component as the sum of the two pulses (and normalizing on that component,
  no doubled-space factor).
* `qpackwall`, "Radiation coordinates and the wall", for relations of
  retarded coordinates to diamonds, and use of Gaussian resolution. We need
  estimates on the full cylinder including horizons; we exploit the exact
  Gaussian response kernel. Its bounds + coherent resolution give a shortcut
  bypassing general FIO results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Matrix ZoomCalc Pack KSpin

section
variable [Zoom]

/-- Direct pulse in the positive chiral Weyl field, centered at time zero. -/
def ray (u : K) (x : WallOsc) (t : K) (r : KS3) : CMat 3 :=
  kGraviton (winst 0 u x) (t,r)

def dOmega (t : K) (r : KS3) : K :=
  K.cos t + KS3.z r

/-- Diamond coordinates away from the horizons. -/
def dParam (t : K) (r : KS3) : Sp :=
  (dOmega t r)⁻¹ • vecT (K.sin t) (KS3.xyz r)

def dPhase (X z : Sp) : K :=
  let p := nullVec (asSpin z)
  (-X 0) * p 0 + space X ⬝ᵥ space p

def dMat (X : Sp) : CMat 2 := 1 - KC.I • dual X

/-- Cell scale `u`, depth `U`; small bandwidth/annulus parameter `p`.
No helicity law or amplitude bound here. -/
structure Fan (p U : ℝ) (u : K) (x : WallOsc) : Prop where
  pos : 0 < p
  width : 100*p ≤ U
  u_pos : 0 < u
  u_price : ExactPrice U u
  band : Band p x
  annular : ∀ z, x z ≠ 0 → Low p z

/-- Variation of the packet along an arc. -/
structure FanPath (p U : ℝ) (u : K → K) (x : K → WallOsc) : Prop where
  fan : ∀ s ∈ delta, Fan p U (u s) (x s)
  du : ∀ s ∈ delta, High (U+10*p) (u s - u 0)
  arc_u : Arc u
  arc_x : Arc x

end

class ZoomAPI : Prop where
  kGraviton_winst [Zoom] {u : K} {x : WallOsc} (hu : 0 < u) (hx : SoftZ x)
      (q t : K) (r : KS3) :
    kGraviton (winst q u x) (t,r) = ray u x (t-q) r

  kGraviton_inst [Zoom] {u : K} {x : Rad} (hu : 0 < u) (hx : ess x)
      (q t : K) (r : KS3) :
    kGraviton (inst q u x) (t,r) =
      ray u (fun z => x z 0) (t-q) r + ray u (fun z => x (antip z) 1) (t-q) (-r)

  plane [Zoom] {u : K} {x : WallOsc} (hu : 0 < u) (hx : SoftZ x)
      {t : K} {r : KS3} (hne : dOmega t r ≠ 0) :
    let X := dParam t r
    ray u x t r =
      (KC.phase (-2*t) / ((4 * dOmega t r * u^3 : K) : KC)) •
        ∫ᶻ z, (x z * KC.phase (dPhase X z / u)) • pol (dMat X *ᵥ asSpin z)

  lifts_ray [Zoom] {α β : Type} [Reps α β] {s : Set α} {p U : ℝ}
      {u : α → K} {x : α → WallOsc} {t : α → K} {r : α → KS3} (hp : 0 ≤ p)
      (hu : ∀ a ∈ s, 0 < u a ∧ Price (-U) (u a) ∧ Price (-U) (u a)⁻¹)
      (hx : ∀ a ∈ s, Band p (x a))
      (lu : LiftsOn u s)
      (lx : LiftsOn (Function.uncurry x) (s ×ˢ univ))
      (lt : LiftsOn t s) (lr : LiftsOn r s) :
    LiftsOn (fun a => ray (u a) (x a) (t a) (r a)) s

  support [Zoom] {p U : ℝ} {u : K} {x : WallOsc} (h : Fan p U u x)
      {t χ : K} {n : KS2} (hne : ray u x t (KS3.polar χ n) ≠ 0) :
    Price (U-4*p) (K.sin ((t-χ)/2)) ∨ Price (U-4*p) (K.sin ((t+χ)/2))

  price [Zoom] {p U : ℝ} {u : K} {x : WallOsc} (h : Fan p U u x)
      {a : ℝ} (hx : Price a x) (t χ : K) (n : KS2) :
    Price (a-100*p) ((u^2 * (u+|K.sin χ|)) • ray u x t (KS3.polar χ n))

  arc [Zoom] {p U : ℝ} {u : K → K} {x : K → WallOsc} (h : FanPath p U u x)
      {t : K → K} {r : K → KS3} (ht : Arc t) (hr : Arc r)
      (dt : ∀ s ∈ delta, High (U+20*p) (t s - t 0))
      (dr : ∀ s ∈ delta, High (U+20*p) ((r s).1 - (r 0).1)) :
    Arc (fun s => ray (u s) (x s) (t s) (r s))

  polar [Zoom] {p U : ℝ} {u : K → K} {x : K → WallOsc} (h : FanPath p U u x)
      {t χ : K → K} {n : K → KS2} (ht : Arc t) (hc : Arc χ) (hn : Arc n)
      (dm : ∀ s ∈ delta, High (10*p)
        ((t s - χ s - (t 0 - χ 0)) / (u 0 + |K.sin ((t 0 - χ 0)/2)|)))
      (dp : ∀ s ∈ delta, High (10*p)
        ((t s + χ s - (t 0 + χ 0)) / (u 0 + |K.sin ((t 0 + χ 0)/2)|)))
      (dn : ∀ s ∈ delta, High (10*p) ((n s).1 - (n 0).1)) :
    Arc (fun s => ray (u s) (x s) (t s) (KS3.polar (χ s) (n s)))

export ZoomAPI (kGraviton_winst kGraviton_inst lifts_ray)
namespace Fan
export ZoomAPI (support price)
end Fan
namespace FanPath
export ZoomAPI (arc polar)
end FanPath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
