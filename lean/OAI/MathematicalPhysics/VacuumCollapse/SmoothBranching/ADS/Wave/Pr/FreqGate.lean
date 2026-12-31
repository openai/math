module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKNormal

/-!
# Pulse analysis

More details on the tidal probe (ADS isynth). Interfaces for the two steps:

1. Frequency bounds in a localized gauge, furnishing also two profiles:
   the flat model near the packet tip; and the null plane profile away
   from the tips and the wall.
2. Exact quadratic response (pole and cone laws), and packet estimates.

For (2), important are cancellations along the front away from the
tip. In the null plane approximation the polarized gravitational stress
is pure null; there will be no leading contribution to the electric
curvature kernel. This is why one can damp and reduce to the flat model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped Matrix
open Collar (put tail V4 M4 z)
open FG (Disk)

section
variable [Zoom]

/-- Cost covering analytic width for a pulse. -/
def pulseCost (U p : ℝ) : ℝ := U + 10^6 * p

/-- Probing scale for a pulse. -/
def pulseScale (U p : ℝ) : K := mon (U + 10^8 * p)

def polarTip (t r : K) (n : KS2) : V4 K :=
  KESU.stereo (t, KS3.polar r n)

/-- Spatial factor converting blowup to disk coordinates. -/
def cellFrame : M4 K :=
  Collar.border ((1/2 : K) • 1)

def cellPt (q u : K) (X : V4 K) : V4 K :=
  put q 0 + u • (cellFrame *ᵥ X)

def cellMetric (h : Disk K KC) (q u : K) : Disk K KC :=
  let A := cellFrame.map (algebraMap K KC)
  fun X => K.sqrt u • (Aᵀ * h (cellPt q u X) * A)

/-- Approximation by a plane transverse profile along a null covector,
on probing scale around a point `y`. -/
def NullPlane (h : Disk K KC) (y : V4 K) (U p A : ℝ) : Prop :=
  ∃ k : V4 K, Price 0 k ∧ k 0 = 1 ∧
  let v := (kBg y)⁻¹ *ᵥ k
  k ⬝ᵥ v = 0 ∧
  ∃ f : K → M4 KC,
    RegularZ 0 f {s | Price 0 s} ∧
    (∀ s, Price 0 s → (f s).IsSymm ∧ (f s) *ᵥ (algebraMap K KC ∘ v) = 0) ∧
    ∀ X : V4 K, Price 0 X →
      Price (A + 0.00001 * U) (h (y + pulseScale U p • X) - f (k ⬝ᵥ X))

/-- Regularity and differential compatibility for an Einstein source
vanishing at least quadratically at the wall. -/
structure PulseSource (H : Disk K K) : Prop where
  smooth : SmoothZ H kTube
  symm (y) (hy : y ∈ kTube) : (H y).IsSymm
  divC (y) (hy : y ∈ kTube) : WAction.divC z (FG.base K) H y = 0
  wall (t) (w : KS2) : FG.VanishM 2 H t w.val

/-- Localization of a wave packet and of its stress, and profile
approximations. `E` is price of radius and `Z` of defining function. -/
structure Plume (U p : ℝ) (q u : K) (x : Rad) : Prop where
  regular : RegularZ (pulseCost U p) (wavePacket q u x) kTube
  symm (y) (hy : y ∈ kThick (pulseCost U p) kTube) : (wavePacket q u x y).IsSymm
  rough (y) (hy : y ∈ kThick (pulseCost U p) kTube) :
    Price (0.5*U - 10^6*p)
      (((krad (tail y) + u)/(z y + u)) • wavePacket q u x y)
  inner {X : V4 K} (hX : Price (-0.01*U) X) :
    Price (0.25*U) (cellMetric (wavePacket q u x) q u X - waveFlat x X)
  outer {E Z : ℝ} (hE : E ≤ 0.99996*U) (hZ : Z ≤ 0.001*U)
      {y} (hy : y ∈ kTube) (rad : ExactPrice E (krad (tail y))) (boundary : ExactPrice Z (z y)) :
    NullPlane (wavePacket q u x) y U p (0.5*U + Z - E)

  source : PulseSource (stressH q u x)
  source_regular : RegularZ (pulseCost U p) (stressH q u x) kTube
  source_rev (y) (hy : y ∈ kTube) :
    (z y)^4 • EE.rev (kBg y) (kBg y)⁻¹ (stressH q u x y) =
      let h := wavePacket q u x;
      -((WAction.d2N z (FG.base KC) h (waveBar h) y).map KC.re)
  support {t r} (hr : r ∈ Set.Icc 0 (K.pi/2)) (n : KS2)
      (h₁ : ¬ Price (U - 10^6*p) (K.sin (t-q+r)))
      (h₂ : ¬ Price (U - 10^6*p) (K.sin (t-q-r))) :
    stressH q u x =ᶠ[hood (polarTip t r n)] 0

  period (y) (hy : y ∈ kTube) (j : K) (hj : IntK j) :
    stressH q u x (y + put (K.pi*j) 0) = stressH q u x y
  shift (y) (hy : y ∈ kTube) : stressH q u x (y + put q 0) = stressH 0 u x y
  rotate (r : KS3) (θ : K) (y) (hy : y ∈ kTube) :
    let R := Collar.border (KS3.rotate r)
    stressH q u (KC.phase θ • rspin r x) (R *ᵥ y) = R * stressH q u x y * Rᵀ

  -- Conormality away from the opposite front. Used in off-time integrations.
  conormal {t r : K → K} {n : K → KS2} {s : K} (hs : s = 1 ∨ s = -1)
      (ht : Arc t) (hr : Arc r) (hn : Arc (fun a => (n a).val))
      (range : ∀ a ∈ delta, r a ∈ Set.Icc 0 (K.pi/2))
      (angle : ∀ a ∈ delta, High (10^6*p) ((n a).val - (n 0).val))
      (slow : ∀ a ∈ delta, High (10^6*p) (r a - r 0))
      (normal : ∀ a ∈ delta, High (pulseCost U p) ((t a+s*r a) - (t 0+s*r 0)))
      (radius : Low (100*p) (K.sin (r 0)))
      (wall : Low (100*p) (K.cos (r 0)))
      (other : Low (100*p) (K.sin (t 0-q-s*r 0))) :
    Arc (fun a => stressH q u x (polarTip (t a) (r a) (n a)))

end

class PlumeTheory : Prop where
  pp_zero : ∀ [Zoom] (u : K), pp u 0 = 0
  pp_smul : ∀ [Zoom] {U p u x}, PulseGood U p u x →
    ∀ a : K, pp u (a • x) = a^2 • pp u x
  plume : ∀ [Zoom] {U p u x}, PulseGood U p u x →
    ∀ q, Plume U p q u x
  flat : ∀ [Zoom] {U p u x}, PulseGood U p u x →
    RegularZ (10^6*p) (waveFlat x) Set.univ ∧ Price (-(10^6*p)) (waveFlat x)
  source_lifts : ∀ [Zoom] {X R : Type} [Reps X R]
    {S : Set X} {q u : X → K} {x : X → Rad}
    {p cap : ℝ},
    (∀ a ∈ S, ∃ U ≤ cap, PulseGood U p (u a) (x a)) →
    LiftsOn q S → LiftsOn u S →
    LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ S} →
      LiftsOn (fun v : X × V4 K => stressH (q v.1) (u v.1) (x v.1) v.2)
        (S ×ˢ kThick (pulseCost cap p) kTube)
  source_arc : ∀ [Zoom] {U p : ℝ} {u : K → K} {x : K → Rad},
    (∀ a ∈ delta, PulseGood U p (u a) (x a)) →
    Arc u →
    (∀ a ∈ delta, High (10^20*p) (u a / u 0 - 1)) →
    (∀ v, Arc (fun a => x a v)) →
      ∀ y ∈ kTube, Arc (fun a => stressH 0 (u a) (x a) y)

section
variable [Zoom]

/-- Cosmological curvature linearized on compact metric variation `j`. -/
def linCurv (j : Disk K K) (y : V4 K) :=
  let g := WAction.phys z kBg
  let h := WAction.phys z j
  EE.Spot.linRiemann g h y + EE.kul (g y) (h y)

def linPole (j : Disk K K) : V3 K :=
  (2 * K.pi)⁻¹ • ∫ᶻ t in -K.pi..K.pi,
    let Γ := EE.Spot.linChrist (WAction.phys z kBg) (WAction.phys z j) (put t 0)
    ![Γ 3 0 2, Γ 1 0 3, Γ 2 0 1]

def linTide (j : Disk K K) (t : K) : Spectrum :=
  let W := linCurv j
  let y := put t 0
  let B := EE.Spot.secondFour (WAction.phys z kBg) W y
  (Matrix.of fun a b => W y a.succ 0 b.succ 0 / 4,
   fun i k => Matrix.of fun a b => B i.succ k.succ a.succ 0 b.succ 0 / 16)

/-- Linearized solution with a pulse-type source. Note that
this is in the even sector, befitting a quadratic response. -/
structure FedBy (j H : Disk K K) : Prop where
  normal : Ward.KNormal j
  inv : Ward.InvK j
  even : Ward.EvenK j
  source : PulseSource H
  eqn (y) (hy : y ∈ kTube) :
    WAction.dB z kBg j y = z y ^ 4 • H y

/-- Electric cone response and its evaluation on packets. -/
structure Wash (w : Waterline) (cone : Disk K K → K → Spectrum) : Prop where
  at_zero (t : K) : cone 0 t = 0
  at_solution {j H} (h : FedBy j H) (t : K) : cone H t = linTide j t
  at_packet (q u x t) : cone (stressH q u x) t = w.tide q u x t
  lifts {X R : Type} [Reps X R] {S : Set X}
    {F : X → Disk K K} {p : ℝ}
    (hr : ∀ a ∈ S, RegularZ p (F a) kTube)
    (hl : LiftsOn (Function.uncurry F) (S ×ˢ kThick p kTube)) :
      LiftsOn (fun v : X × K => cone (F v.1) v.2) {v | v.1 ∈ S}
  integral {X R : Type} [Reps X R]
    {μ : MeasureZ X} [μ.Finite]
    {F : X → Disk K K} {p : ℝ}
    (hr : ∀ a ∈ μ.set, RegularZ p (F a) kTube)
    (hl : LiftsOn (Function.uncurry F) (μ.set ×ˢ kThick p kTube))
    {H : Disk K K}
    (eq : ∀ y ∈ kTube, H =ᶠ[hood y] fun x => ∫ᶻ a, F a x ∂μ) (t : K) :
      cone H t = ∫ᶻ a, cone (F a) t ∂μ

end

class ResponseTheory : Prop where
  pole : ∀ [Zoom] {j H}, FedBy j H → linPole j = poleH H
  cone : ∀ [Zoom], ∃ w cone, Wash w cone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
