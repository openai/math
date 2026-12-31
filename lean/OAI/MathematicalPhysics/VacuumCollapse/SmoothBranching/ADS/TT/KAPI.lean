module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge

/-!
# Interface to the graviton in zoom calculus

ADS qres, qecho. Two aspects:

* Pure PDE: mirror-matched free waves on the half-cylinder are
  periodic (with projective symmetry) and are determined by the
  tracefree part of their angular wall data.
* Oscillator: on any soft oscillator packet (hence admitting
  representatives in the sense of `RapLift`), build a global
  smooth free wave. It is the transfer of the real graviton. Read
  estimates and coherent states, and prove uniqueness of the
  positive chiral oscillator datum given the real angular response.

Contract: `[TT.KTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Pack KSpin ZoomCalc Ultra Set

section
variable [Zoom]

def kWallQuarter : CMat 2 :=
  qmat ((K.sqrt 2)⁻¹ • arr4 0 0 (-1) 1)

def beamV (Z : Zond) : CVec 2 :=
  kWallQuarter *ᵥ ((2 : KC)⁻¹ • (asSpin Z.1 + KC.I • asSpin Z.2))

def beamW (Z : Zond) : CVec 2 :=
  kWallQuarterᴴ *ᵥ ((2 : KC)⁻¹ • (asSpin Z.1 - KC.I • asSpin Z.2))

/-- Field on a coherent state. The second exponential has exponent
with nonpositive real part: no overflow. -/
def coherentField (Z : Zond) (x : KESU) : CMat 3 :=
  let b := star (beamW Z) ⬝ᵥ ((qmat x.2.val)ᴴ *ᵥ beamV Z)
  (8 * K.pi * KC.phase (-3*x.1) *
    KC.exp (KC.phase (-x.1) * b - twEnergy Z)) • pol (beamV Z)

def kBar {α : Type*} (f : α → CMat 3) : α → CMat 3 :=
  fun x => (f x).map (starRingEnd KC)

end

local notation "WaveF" => KESU → CMat 3

set_option genSizeOf false in
set_option genInjectivity false in
class KTheory : Prop where
  -- Reflection
  flip_flip [Zoom] (f : WaveF) : kFlip (kFlip f) = f
  flipO_equator [Zoom] (p : KS2) : kFlipO (KS3.equator p) = WCart.refM (KC.ofK ∘ p.val)
  trace_flip [Zoom] (f : WaveF) : kTrace (kFlip f) = kTrace f
  trace_bar [Zoom] (f : WaveF) : kTrace (kBar f) = kBar (kTrace f)
  regular_flip [Zoom] {p f s} :
    0 ≤ p → RegularZ p f s → RegularZ p (kFlip f) (KESU.mirror ⁻¹' s)
  smooth_flip [Zoom] {f s} : SmoothZ f s → SmoothZ (kFlip f) (KESU.mirror ⁻¹' s)
  jet_flip [Zoom] {f x} : SmoothZ f {KESU.mirror x} →
    kJet (kFlip f) x = WCart.pullDC (kFlipO x.2) (f (KESU.mirror x)) (kJet f (KESU.mirror x))
  jet_flipB [Zoom] {b x} : SmoothZ b {KESU.mirror x} →
    kJet (kFlipB b) x = WCart.pullDB (kFlipO x.2) (b (KESU.mirror x)) (kJet b (KESU.mirror x))
  d_flip [Zoom] {f x} : SmoothZ f {KESU.mirror x} → IsSTF (f (KESU.mirror x)) →
    ∀ χ, kD χ (kFlip f) x = kFlipB (kD (-χ) f) x
  q_flip [Zoom] {b x} : SmoothZ b {KESU.mirror x} → IsSTF (b (KESU.mirror x)).1 →
    ∀ χ, kQ χ (kFlipB b) x = (kFlipO x.2)ᵀ *ᵥ kQ (-χ) b (KESU.mirror x)
  -- Half-cylinder
  weak_pack [Zoom] {f} : KFree f → KWeakFree (kPack f)
  weak_chiral [Zoom] {w} : KWeakFree w →
    KHalfFree (WCart.chiral KC.I ∘ w) (WCart.chiral (-KC.I) ∘ w)
  periodic_half [Zoom] {p m} : KHalfFree p m →
    ∀ j, IntK j → ∀ x ∈ KESU.half,
      p (KESU.shift (2*K.pi*j) x) = p x ∧ m (KESU.shift (2*K.pi*j) x) = m x
  projective_half [Zoom] {p m} : KHalfFree p m → ∀ x ∈ KESU.half,
    kFlip m (KESU.shift K.pi (KESU.opposite x)) = -p x ∧
    kFlip p (KESU.shift K.pi (KESU.opposite x)) = -m x
  trace_projective [Zoom] {p m} : KHalfFree p m →
    ∀ x, kTrace p (x.1 + K.pi, -x.2) = -kTrace p x
  trace_inj_half [Zoom] {p m p' m'} : KHalfFree p m → KHalfFree p' m' →
    kTrace p = kTrace p' → EqOn p p' KESU.half ∧ EqOn m m' KESU.half
  periodic_weak [Zoom] {w} : KWeakFree w →
    ∀ j, IntK j → ∀ x ∈ KESU.half, w (KESU.shift (2*K.pi*j) x) = w x
  trace_inj_weak [Zoom] {w v} : KWeakFree w → KWeakFree v →
    kTrace (WCart.chiral KC.I ∘ w) = kTrace (WCart.chiral KC.I ∘ v) → EqOn w v KESU.half
  -- Global
  half [Zoom] {f} : KFree f → KHalfFree f (kFlip f)
  periodic [Zoom] {f} : KFree f → ∀ j, IntK j → ∀ x, f (KESU.shift (2*K.pi*j) x) = f x
  projective [Zoom] {f} : KFree f → ∀ x, f (KESU.shift K.pi (KESU.opposite x)) = -f x
  trace_inj [Zoom] {f g} : KFree f → KFree g → kTrace f = kTrace g → f = g
  -- Transfer
  models [Zoom] {a : WallOsc} {g : Hy GravOsc} :
    RapLift a g → ModelsOn (kGraviton a) (graviton g) univ
  models_wall [Zoom] {a : WallOsc} {g : Hy GravOsc} :
    RapLift a g → ModelsOn (Grav.kWall a) (Grav.wall g) univ
  models_wallReal [Zoom] {a : WallOsc} {g : Hy GravOsc} :
    RapLift a g → ModelsOn (Grav.kWallReal a) (Grav.wallReal g) univ
  -- Graviton
  graviton_zero [Zoom] : kGraviton 0 = 0
  graviton_add [Zoom] {a b} : SoftZ a → SoftZ b → kGraviton (a+b) = kGraviton a + kGraviton b
  graviton_smul [Zoom] (z : KC) {a} : SoftZ a → kGraviton (z • a) = z • kGraviton a
  graviton_coherent [Zoom] (Z) : kGraviton (coherent Z) = coherentField Z
  graviton_energy [Zoom] {a} : SoftZ a →
    kGraviton (wEnergy a) = KC.I • kEderiv 0 (kGraviton a)
  free_graviton [Zoom] {a} : SoftZ a → KFree (kGraviton a)
  free_polar [Zoom] {a b} : SoftZ a → SoftZ b → KFree (Grav.kPolar a b)
  regular [Zoom] {p a} : 0 ≤ p → Band p a → RegularZ (20*p) (kGraviton a) univ
  price [Zoom] {p a q} : 0 ≤ p → Band p a → Price q a → Price (q-2000*p) (kGraviton a)
  liftsOn [Zoom] {α β : Type} [Reps α β] {s : Set α} {a : α → WallOsc} {p} :
    (∀ t ∈ s, Band p (a t)) → LiftsOn (Function.uncurry a) (s ×ˢ univ) →
      LiftsOn (fun x : α × KESU => kGraviton (a x.1) x.2) (s ×ˢ univ)
  tester [Zoom] (p x i j) : ∃ y : WallOsc, SoftZ y ∧
    ∀ a, Band p a → kGraviton a x i j = kip2 y a
  arc [Zoom] {a : K → WallOsc} {p} : Arc a → (∀ t ∈ delta, Band p (a t)) →
    Arc (fun t => kGraviton (a t))
  -- Wall
  wall_zero [Zoom] : Grav.kWall 0 = 0
  wall_add [Zoom] {a b} : SoftZ a → SoftZ b → Grav.kWall (a+b) = Grav.kWall a + Grav.kWall b
  wall_smul [Zoom] (z : KC) {a} : SoftZ a → Grav.kWall (z • a) = z • Grav.kWall a
  regular_wall [Zoom] {p a} : 0 ≤ p → Band p a → RegularZ (20*p) (Grav.kWall a) univ
  price_wall [Zoom] {p a q} : 0 ≤ p → Band p a → Price q a → Price (q-2000*p) (Grav.kWall a)
  periodic_wall [Zoom] {a} : SoftZ a → ∀ j, IntK j →
    ∀ x, Grav.kWall a (x.1 + 2*K.pi*j, x.2) = Grav.kWall a x
  projective_wall [Zoom] {a} : SoftZ a →
    ∀ x, Grav.kWall a (x.1 + K.pi, -x.2) = -Grav.kWall a x
  trace_polar [Zoom] (a b) : kTrace (Grav.kPolar a b) = Grav.kWall a + kBar (Grav.kWall b)
  trace_polar_diagonal [Zoom] (a x) :
    kTrace (Grav.kPolar a a) x = (Grav.kWallReal a x).map KC.ofK
  wallReal_inj [Zoom] {a b} : Pos a → Pos b → Grav.kWallReal a = Grav.kWallReal b → a = b
  wall_inj [Zoom] {a b} : Pos a → Pos b → Grav.kWall a = Grav.kWall b → a = b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
