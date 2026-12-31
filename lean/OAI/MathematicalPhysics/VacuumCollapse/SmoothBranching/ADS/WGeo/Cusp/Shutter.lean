module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFAffine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs

/-! # Shutter for axial sources

ADS hgeo. One equatorial packet (ket and bra) with fixed primary
frequency and axially constant profiles. Probe the AF optical potential
off the phase-space graph of this packet. We can then *exactly* replace
its Wigner density (testing against the axial average of the kernel) by
a shuttered density concentrated at one central twistor.

We specify this density via properties, including its leading linear
marginals transverse to the roll/longitude fibers.

Also specify a bound on cross terms between packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pack Wave.Mem ZoomCalc

section

variable [Zoom]

structure Beacon where
  τ : K
  β : K
  f : K

abbrev Screen := Y → Hel

structure Soft (m : ℝ) (U : Screen) : Prop where
  band : Band m U
  price : Price (-m) U

namespace Beacon

variable (p : Beacon)

def line : Line := ⟨1, p.τ, p.β⟩
def post : Post := ⟨p.line, 0, p.f⟩

structure Valid (ℓ : K) : Prop where
  time : Price 0 p.τ
  radius : ExactPrice 0 p.β
  freq : ExactPrice 0 p.f
  pos : 0 < p.f
  int : IntK (p.β * p.f / ℓ^2)

def wave (ℓ : K) (U : Screen) : Rad :=
  p.line.pack ℓ (fun _ => p.β * p.f) (fun _ => U)

def apart (α : K) (Z : Zond) : Prop :=
  Low 0 (Z.2 - p.line.graph (α • Z.1))

def gap (q : Beacon) : Prop :=
  Low 0 (p.τ - q.τ, p.β - q.β)

end Beacon

structure Sight (α : K) (Z : Zond) : Prop where
  pos : 0 < α
  scale : Price 0 α
  price : Price 0 Z
  first : Low 0 Z.1

def probe (α : K) (Z : Zond) : Zond :=
  (Z.1, α⁻¹ • Z.2)

def axis (θ : K) (W : Zond) : Zond :=
  twSpin (KS3.az θ) W

def weight (ε L α : K) (Z W : Zond) : K :=
  let d := detSq (Z.1, W.1)
  let b := twX (α • Z.1, Z.2) W
  d / 2 * (K.log (ε^2 + d) / 2 + L + K.log α - K.log (ε^2 + b.normSq) / 2 - 1)

/-- A family moving little at scale `s`. -/
structure Waver (s : ℝ) (Z : K → Zond) : Prop where
  arc : Arc Z
  high (t : K) : t ∈ delta → High s (Z t - Z 0)

structure Shutter (r m n : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) (μ : Zond → KC) : Prop where
  lifts : Lifts μ
  supp (W : Zond) : μ W ≠ 0 → Price (-n) W
  price : Price (-n) μ
  norm : Price (-n) (∫ᶻ W, (μ W).abs)
  mass : Price (r-n) ((∫ᶻ W, μ W) - kip2 V U)

  optics {α L : K} {Z : Zond} : Sight α Z → p.apart α Z → Price 0 L →
    ∀ a : ℝ, ∃ b : ℝ, ∀ ε : K, 0 < ε → Price b ε →
    Price a (afOpt L (p.wave ℓ U) (p.wave ℓ V) (probe α Z) -
      ∫ᶻ W, (∫ᶻ θ, weight ε L α Z (axis θ (p.post.center + ℓ • W)) ∂circleZ) • μ W)

  position {P : Sp → KC} : Lifts P → (∀ t x, P (KSpin.phase t x) = P x) →
    (∫ᶻ x, P x * kip (p.wave ℓ V x) (p.wave ℓ U x)) =
      ℓ^2 • ∫ᶻ W, (∫ᶻ θ, P (ℓ⁻¹ • (axis θ (p.post.center + ℓ • W)).1) ∂circleZ) * μ W

  marginal : m = 0 → ∀ {Q : Y × Y} {c h : K} {F : Zond → K},
    (∀ s t y ν k ξ, F (p.post.launch ((s,t,y),(ν,k,ξ))) = pairZ Q (y,ξ) + c*ν) →
    ExactPrice 0 Q → Price 0 c → Price 0 h →
    Price (r-n) ((∫ᶻ W, |h + F W| • μ W) - ∫ᶻ z, |h + pairZ Q z| • kwig U V z)

end

class ShutterTheory : Prop where
  shutter [Zoom] {r m n : ℝ} {ℓ : K} {p : Beacon} {U V : Screen} :
    Pitch r m ℓ → 10^50*m < n → 10^50*n < r →
    p.Valid ℓ → Soft m U → Soft m V →
    ∃ μ, Shutter r m n ℓ p U V μ

  arc [Zoom] {r : ℝ} {ℓ : K} {p : Beacon} {U V : Screen} :
    Pitch r 0 ℓ → p.Valid ℓ → Soft 0 U → Soft 0 V →
    ∀ {α L : K} {Z : K → Zond}, Price 0 L → Waver r Z →
    Sight α (Z 0) → p.apart α (Z 0) →
    Arc (fun t => afOpt L (p.wave ℓ U) (p.wave ℓ V) (probe α (Z t)))

  pose [Zoom] {r : ℝ} {ℓ : K} {p : K → Beacon} {U V : K → Screen} :
    Pitch r 0 ℓ → Arc U → Arc V → Arc (fun t => (p t).τ) →
    (∀ t ∈ delta, (p t).Valid ℓ ∧ Soft 0 (U t) ∧ Soft 0 (V t) ∧
      High (r/10000) ((p t).τ - (p 0).τ) ∧ (p t).β = (p 0).β ∧ (p t).f = (p 0).f) →
    ∀ {L : K} {Z : K → Zond}, Price 0 L → Waver r Z →
    Sight 1 (Z 0) → (p 0).apart 1 (Z 0) → High r (Z 0).2 →
    Arc (fun t => afOpt L ((p t).wave ℓ (U t)) ((p t).wave ℓ (V t)) (Z t))

  cross [Zoom] {r : ℝ} {ℓ : K} {p q : Beacon} {U V : Screen} :
    Pitch r 0 ℓ → p.Valid ℓ → q.Valid ℓ → Soft 0 U → Soft 0 V → p.gap q →
    ∀ {α L : K} {Z : K → Zond}, Price 0 L → Waver (2*r) Z →
    Sight α (Z 0) → Low 0 (α • (Z 0).1, (Z 0).2) →
    let f := fun t => afOpt L (p.wave ℓ U) (q.wave ℓ V) (probe α (Z t))
    Arc f ∧ Price (5*r/2) (f 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
