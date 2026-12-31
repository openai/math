module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-!
# Angular moments and their actions

First moments disintegrated by direction and energy are local differential
expressions. Their duals are generators (up to a factor of `i`). This file
presents:

* Exact covariance under rotation, inversion, cell dilation and cell time shift.
* Angular regularity and tube action.
* Holomorphy and prices.
* Formulas directly in radiation coordinates.
* For use with through kernels: an angular valuation rule, including an
  infinitesimal boost formula.

See ADS qpack, imech (Moments of a cell). Contract `MomentTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Matrix
open scoped ComplexConjugate

section

variable [Zoom]

/-- Common structure: angular density (or vector-valued current) `M` and its action `T`.
Duality for an angular weight, linearity in the wave (and antilinearity in the second
wave for `M`). Also the important bandwidth correspondence:

* On a tube, `M` has sharp angular regularity, despite the often faster angular
  oscillations of the individual waves.
* Conversely a weight with that regularity gives an action preserving the tube.

We use a bilinear pairing `P` between weight and density (multiplication or dot product,
explicit as a parameter to simplify reading the formula).
-/
structure MomentLaws {A R : Type} [Reps A R] [Prices A] [Arcs A]
    [AddCommGroup A] [Module KC A] [Star A]
    (M : Rad → Rad → KS2 → A) (T : (KS2 → A) → Rad → Rad)
    (P : A → A → KC) : Prop where
  dual {w : KS2 → A} (hw : SmoothZ w Set.univ)
      {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    kip2 y (T w x) = ∫ᶻ n, P (w n) (M x y n) ∂kProb2
  adj {w : KS2 → A} (hw : SmoothZ w Set.univ)
      {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    kip2 y (T w x) = kip2 (T (star w) y) x

  lin_left {y : Rad} (hy : RadNice y) :
    CLinOn RadNice (M · y)
  anti_right {x : Rad} (hx : RadNice x) :
    CAntiOn RadNice (M x)
  star_eq {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    star (M x y) = M y x

  act_lin {w : KS2 → A} (hw : SmoothZ w Set.univ) :
    CLinOn RadNice (T w)
  weight_lin {x : Rad} (hx : RadNice x) :
    CLinOn (fun w => SmoothZ w Set.univ) (T · x)

  tube {p : ℝ} {s : RayRow} (hs : RowGood p s)
      {x y : Rad} (hx : Tube p s x) (hy : Tube p s y) :
    RegularZ p (M x y) Set.univ
  blend {p : ℝ} {s s' : RayRow} (hs : RowPair p s s')
      {x y : Rad} (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    RegularZ p (M x y) Set.univ
  regular {p : ℝ} (hp : 0 ≤ p)
      {x y : Rad} (hx : RadBand p x) (hy : RadBand p y) :
    RegularZ (2*p) (M x y) Set.univ
  act_tube {p : ℝ} {s : RayRow} (hs : RowGood p s)
      {w : KS2 → A} (hw : RegularZ p w Set.univ)
      {x : Rad} (hx : Tube p s x) :
    Tube p s (T w x)
  act_rad {p : ℝ} (hp : 0 ≤ p) {w : KS2 → A} (hw : RegularZ p w Set.univ)
      {x : Rad} (hx : RadBand p x) :
    RadBand (2*p) (T w x)

  price {p : ℝ} (hp : 0 ≤ p)
      {x y : Rad} (hx : RadBand p x) (hy : RadBand p y)
      {a b : ℝ} (px : Price a x) (py : Price b y) :
    Price (a+b-100*p) (M x y)
  act_price {p : ℝ} (hp : 0 ≤ p) {w : KS2 → A} (hw : RegularZ p w Set.univ)
      {x : Rad} (hx : RadBand p x)
      {a b : ℝ} (pw : Price a w) (px : Price b x) :
    Price (a+b-100*p) (T w x)

  lifts {X S : Type} [Reps X S] {s : Set X} {x y : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ s, RadBand p (x t)) (hy : ∀ t ∈ s, RadBand p (y t))
      (ax : LiftPacket x s) (ay : LiftPacket y s) :
    LiftPacket (fun t => M (x t) (y t)) s
  act_lifts {X S : Type} [Reps X S] {s : Set X} {w : X → KS2 → A} {x : X → Rad} {p : ℝ}
      (hw : ∀ t ∈ s, RegularZ p (w t) Set.univ) (hx : ∀ t ∈ s, RadBand p (x t))
      (aw : LiftPacket w s) (ax : LiftPacket x s) :
    LiftPacket (fun t => T (w t) (x t)) s

  arc {x y : K → Rad} {p : ℝ}
      (hx : ∀ t ∈ delta, RadBand p (x t)) (hy : ∀ t ∈ delta, RadBand p (y t))
      (ax : Arc x) (ay : Arc y) :
    Arc (fun t => M (x t) (y t))
  act_arc {w : K → KS2 → A} {x : K → Rad} {p : ℝ}
      (hw : ∀ t ∈ delta, RegularZ p (w t) Set.univ) (hx : ∀ t ∈ delta, RadBand p (x t))
      (aw : Arc w) (ax : Arc x) :
    Arc (fun t => T (w t) (x t))

/-- Properties of angular momentum. -/
structure AngLaws : Prop where
  lin (b : Fin 3 → K) : CLinOn SoftZ (rang b)
  param {x : Rad} (hx : SoftZ x) (b c : Fin 3 → K) (s t : K) :
    rang (s • b + t • c) x = s • rang b x + t • rang c x
  adj {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (b : Fin 3 → K) :
    kip2 y (rang b x) = kip2 (rang b y) x

  rshift {x : Rad} (hx : SoftZ x) (b : Fin 3 → K) (t : K) :
    rang b (rshift t x) = rshift t (rang b x)
  rspin {x : Rad} (hx : SoftZ x) (b : Fin 3 → K) (r : KS3) :
    rang (r.rotate *ᵥ b) (rspin r x) = rspin r (rang b x)
  rflip {x : Rad} (hx : SoftZ x) (b : Fin 3 → K) :
    rang b (rflip x) = rflip (rang b x)
  rdil {x : Rad} (hx : SoftZ x) (b : Fin 3 → K) {a : K} (ha : 0 < a) :
    rang b (rdil a x) = rdil a (rang b x)

  tube {p : ℝ} {s : RayRow} (hs : RowGood p s)
      {x : Rad} (hx : Tube p s x) (b : Fin 3 → K) :
    Tube p s (rang b x)
  band {p : ℝ} {x : Rad} (hx : Band p x) (b : Fin 3 → K) :
    Band p (rang b x)
  ess {x : Rad} (hx : ess x) (b : Fin 3 → K) :
    ess (rang b x)
  rad {p : ℝ} {x : Rad} (hx : RadBand p x) (b : Fin 3 → K) :
    RadBand p (rang b x)

  price {p : ℝ} {x : Rad} (hx : Band p x) {b : Fin 3 → K}
      {c d : ℝ} (pb : Price c b) (px : Price d x) :
    Price (c+d-2*p) (rang b x)

  lifts {X S : Type} [Reps X S] {s : Set X} {b : X → Fin 3 → K} {x : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ s, Band p (x t)) (ab : LiftsOn b s) (ax : LiftPacket x s) :
    LiftPacket (fun t => rang (b t) (x t)) s
  arc {b : K → Fin 3 → K} {x : K → Rad} {p : ℝ}
      (hx : ∀ t ∈ delta, Band p (x t)) (ab : Arc b) (ax : Arc x) :
    Arc (fun t => rang (b t) (x t))

/-- Rotate a complex spatial vector. -/
def rotVec (r : KS3) (v : Fin 3 → KC) (i : Fin 3) : KC :=
  ∑ j, r.rotate i j • v j

/-- Rotate a vector field. -/
def rotField (r : KS3) (w : KS2 → Fin 3 → KC) : KS2 → Fin 3 → KC :=
  fun n => rotVec r (w (KS2.rotate r⁻¹ n))

/-- Covariance of angular moments. -/
structure MomentTransport (x y : Rad) : Prop where
  ρ_rshift (t : K) : mρ (rshift t x) (rshift t y) = mρ x y
  time_rshift (t : K) : mTime (rshift t x) (rshift t y) = mTime x y + t • mρ x y
  impact_rshift (t : K) : mImpact (rshift t x) (rshift t y) = mImpact x y

  ρ_rflip (n : KS2) : mρ (rflip x) (rflip y) n = mρ x y (-n)
  time_rflip (n : KS2) : mTime (rflip x) (rflip y) n = mTime x y (-n)
  impact_rflip (n : KS2) : mImpact (rflip x) (rflip y) n = -mImpact x y (-n)

  ρ_rspin (r : KS3) (n : KS2) :
    mρ (rspin r x) (rspin r y) (KS2.rotate r n) = mρ x y n
  time_rspin (r : KS3) (n : KS2) :
    mTime (rspin r x) (rspin r y) (KS2.rotate r n) = mTime x y n
  impact_rspin (r : KS3) (n : KS2) :
    mImpact (rspin r x) (rspin r y) (KS2.rotate r n) = rotVec r (mImpact x y n)

  ρ_rdil {a : K} (ha : 0 < a) : mρ (rdil a x) (rdil a y) = a⁻¹ • mρ x y
  time_rdil {a : K} (ha : 0 < a) : mTime (rdil a x) (rdil a y) = mTime x y
  impact_rdil {a : K} (ha : 0 < a) : mImpact (rdil a x) (rdil a y) = mImpact x y

/-- Covariance of actions. -/
structure MomentActTransport (x : Rad) : Prop where
  dens_rshift {w : KS2 → KC} (hw : SmoothZ w Set.univ) (t : K) :
    mADens w (rshift t x) = rshift t (mADens w x)
  time_rshift {w : KS2 → KC} (hw : SmoothZ w Set.univ) (t : K) :
    mATime w (rshift t x) = rshift t (mATime w x + t • mADens w x)
  impact_rshift {w : KS2 → Fin 3 → KC} (hw : SmoothZ w Set.univ) (t : K) :
    mAImpact w (rshift t x) = rshift t (mAImpact w x)

  dens_rflip {w : KS2 → KC} (hw : SmoothZ w Set.univ) :
    mADens (fun n => w (-n)) (rflip x) = rflip (mADens w x)
  time_rflip {w : KS2 → KC} (hw : SmoothZ w Set.univ) :
    mATime (fun n => w (-n)) (rflip x) = rflip (mATime w x)
  impact_rflip {w : KS2 → Fin 3 → KC} (hw : SmoothZ w Set.univ) :
    mAImpact (fun n => -w (-n)) (rflip x) = rflip (mAImpact w x)

  dens_rspin {w : KS2 → KC} (hw : SmoothZ w Set.univ) (r : KS3) :
    mADens (w ∘ KS2.rotate r⁻¹) (rspin r x) = rspin r (mADens w x)
  time_rspin {w : KS2 → KC} (hw : SmoothZ w Set.univ) (r : KS3) :
    mATime (w ∘ KS2.rotate r⁻¹) (rspin r x) = rspin r (mATime w x)
  impact_rspin {w : KS2 → Fin 3 → KC} (hw : SmoothZ w Set.univ) (r : KS3) :
    mAImpact (rotField r w) (rspin r x) = rspin r (mAImpact w x)

  dens_rdil {w : KS2 → KC} (hw : SmoothZ w Set.univ) {a : K} (ha : 0 < a) :
    mADens w (rdil a x) = a⁻¹ • rdil a (mADens w x)
  time_rdil {w : KS2 → KC} (hw : SmoothZ w Set.univ) {a : K} (ha : 0 < a) :
    mATime w (rdil a x) = rdil a (mATime w x)
  impact_rdil {w : KS2 → Fin 3 → KC} (hw : SmoothZ w Set.univ) {a : K} (ha : 0 < a) :
    mAImpact w (rdil a x) = rdil a (mAImpact w x)

/-- Actions in the radiation representation of a tube packet. -/
structure RadiationAct (r : KS3) (x : Rad) : Prop where
  dens (w : KS2 → KC) (q φ z : K) :
    radiation r (mADens w x) (q,φ,z) =
      w (lon r φ z) • KC.I • difZ (radiation r x) (q,φ,z) (1,0,0)
  time {w : KS2 → KC} (hw : SmoothZ w Set.univ) (q φ z : K) :
    radiation r (mATime w x) (q,φ,z) =
      w (lon r φ z) • KC.I •
      (q • difZ (radiation r x) (q,φ,z) (1,0,0) + (1/2 : K) • radiation r x (q,φ,z))

  /-- From the orbital longitude and sine-latitude rates, and the phase
  rate of `lonSp`. The rates are only needed near the support (away from the poles). -/
  ang (u : Fin 3 → K) (q φ z : K) (j : Fin 2) :
    radiation r (rang (r.rotate *ᵥ u) x) (q,φ,z) j =
      let h := K.sqrt (1-z^2)
      let b := u 0*K.cos φ + u 1*K.sin φ
      let d := u 1*K.cos φ - u 0*K.sin φ
      (-KC.I) * difZ (radiation r x) (q,φ,z) (0, u 2 - z*b/h, -(h*d)) j
        + (winding j * (-b/(2*h))) • radiation r x (q,φ,z) j

/-- An angular density before radial integration: a phase-invariant
function with annular bandwidth. -/
structure AngBand (p : ℝ) (f : Sp → KC) : Prop where
  band : Band p f
  phase (θ : K) (z : Sp) : f (KSpin.phase θ z) = f z
  annular (z : Sp) : f z ≠ 0 → Low p z

/-- Energy weighting. -/
def energyWt (f : Sp → KC) (z : Sp) : KC := erg z • f z

/-- The infinitesimal action on position densities of an active boost. -/
def densityBoost (b : Fin 3 → K) (f : Sp → KC) : Sp → KC :=
  fun z => -difZ f z ((1/2 : K) • spSigma b z)

def dirDif (b : Fin 3 → K) (w : KS2 → KC) (n : KS2) : KC :=
  KC.mk (b ⬝ᵥ KS2.grad (fun x => (w x).re) n)
        (b ⬝ᵥ KS2.grad (fun x => (w x).im) n)

/-- Multiplication by an angular weight. -/
def skyMul (w : KS2 → KC) (x : Rad) : Rad :=
  fun z => w (dir z) • x z

/-- Weight for angular momentum in the impact action. -/
def impactWt (w : KS2 → Fin 3 → KC) (i : Fin 3) (n : KS2) : KC :=
  cross3 (fun j => (n.1 j : KC)) (w n) i

end

class MomentTheory : Prop where
  dens_laws [Zoom] : MomentLaws mρ mADens (· * ·)
  time_laws [Zoom] : MomentLaws mTime mATime (· * ·)
  impact_laws [Zoom] : MomentLaws mImpact mAImpact (· ⬝ᵥ ·)
  ang_laws [Zoom] : AngLaws

  m_transport [Zoom] {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    MomentTransport x y
  act_transport [Zoom] {x : Rad} (hx : RadNice x) :
    MomentActTransport x

  radiation_act [Zoom] {p : ℝ} {s : RayRow} (hs : RowGood p s)
      {x : Rad} (hx : Tube p s x) :
    RadiationAct s.r x

  /- Infinitesimal motions -/

  hasDifZ_rshift [Zoom] {x : Rad} (hx : SoftZ x) :
    HasDifZ (fun t => rshift t x) 0 1 (KC.I • mADens 1 x)

  hasDifZ_rdil [Zoom] {x : Rad} (hx : SoftZ x) :
    HasDifZ (fun t => rdil t x) 1 1 (KC.I • mATime 1 x)

  hasDifZ_rspin [Zoom] {x : Rad} (hx : SoftZ x) (u : Fin 3 → K) :
    HasDifZ (fun t : K => rspin (KS3.exp ((t/2) • u)) x) 0 1 (-KC.I • rang u x)

  /- Action formulas -/

  mATime_one [Zoom] {x : Rad} (hx : SoftZ x) (z : Sp) :
    mATime 1 x z = -KC.I • (difZ x z (tdir z) + x z)

  mATime_eq [Zoom] {x : Rad} (hx : RadNice x) {w : KS2 → KC} (hw : SmoothZ w Set.univ) :
    mATime w x = skyMul w (mATime 1 x)

  impact_tangent [Zoom] {x y : Rad} (hx : RadNice x) (hy : RadNice y) (n : KS2) :
    ∑ i, n.1 i • mImpact x y n i = 0

  impact_eq [Zoom] {x : Rad} (hx : RadNice x) {w : KS2 → Fin 3 → KC} (hw : SmoothZ w Set.univ) :
    mAImpact w x =
      (1/2 : K) • ∑ i : Fin 3, (skyMul (impactWt w i) (rang (Pi.single i 1) x) +
        rang (Pi.single i 1) (skyMul (impactWt w i) x))

  /- Angular disintegration -/

  angVal_regular [Zoom] {p : ℝ} (hp : 0 ≤ p) {f : Sp → KC} (hf : AngBand p f) :
    RegularZ (2*p) (angVal f) Set.univ

  angVal_int [Zoom] {p : ℝ} {f : Sp → KC} (hf : AngBand p f)
      {w : KS2 → KC} (hw : Lifts w) :
    ∫ᶻ z, w (dir z) * f z = ∫ᶻ n, w n * angVal f n ∂kProb2

  energyWt_angBand [Zoom] {p : ℝ} {f : Sp → KC} (hf : AngBand p f) :
    AngBand p (energyWt f)

  boost_angBand [Zoom] {p : ℝ} {f : Sp → KC} (hf : AngBand p f) (b : Fin 3 → K) :
    AngBand p (densityBoost b f)

  angVal_boost [Zoom] {p : ℝ} {f : Sp → KC} (hf : AngBand p f) (b : Fin 3 → K) (n : KS2) :
    angVal (energyWt (densityBoost b f)) n =
      (3 * (b ⬝ᵥ n.1)) • angVal (energyWt f) n - dirDif b (angVal (energyWt f)) n

  kip_angBand [Zoom] {p : ℝ} {x y : Rad} (hx : RadBand p x) (hy : RadBand p y) :
    AngBand p (fun z => kip (y z) (x z))

  time_angBand [Zoom] {p : ℝ} {x y : Rad} (hx : RadBand p x) (hy : RadBand p y) :
    AngBand p (fun z => momCurr x y z (tdir z))

  impact_angBand [Zoom] {p : ℝ} {x y : Rad} (hx : RadBand p x) (hy : RadBand p y) (i : Fin 3) :
    AngBand p (fun z => momCurr x y z (bdir i z))

export MomentTheory (dens_laws time_laws impact_laws ang_laws m_transport act_transport
  radiation_act hasDifZ_rshift hasDifZ_rdil hasDifZ_rspin mATime_one impact_tangent impact_eq
  angVal_regular angVal_int energyWt_angBand boost_angBand angVal_boost kip_angBand
  time_angBand impact_angBand mATime_eq)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
