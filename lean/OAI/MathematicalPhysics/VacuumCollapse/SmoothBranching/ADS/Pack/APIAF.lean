module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs

/-!
# Flat self-interaction identities and regularity

In addition to (anti-)linearity:

* The kernel is Hermitian.
* It respects translations, rotations, Lorentz transformations and spatial inversion.
* The ordered kernel (with smooth cut of the mixing angle) gives the stated interaction
  after symmetrizing the inputs.
* Dependence on the log-scale argument L is affine. Its slope simplifies
  for packets with spatial inversion symmetry.
* Bandwidth control of the output of `af` uses annular support of the first
  **two** arguments. We use `RadBand`, also imposing helicity. No annular
  support is asserted for the result.
* The operation preserves arcs, given a common bandwidth. It also preserves
  joint liftability on families.

These results are collected as `AFTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

/-- Laws in common between the symmetrized and ordered interactions. -/
structure AFLaws [Zoom] (F : K → Rad → Rad → Rad → Rad) : Prop where
  helic {x y : Rad} (hx : ess x) (hy : ess y) (L : K) (z : Rad) :
    helic (F L x y z)
  band {p : ℝ} (hp : 0 ≤ p) {x y z : Rad}
      (hx : RadBand p x) (hy : RadBand p y) (hz : Band p z) (L : K) :
    Band (100*p) (F L x y z)
  price {p : ℝ} (hp : 0 ≤ p) {x y z : Rad}
      (hx : Band p x) (hy : Band p y) (hz : Band p z)
      {a b c : ℝ} (px : Price a x) (py : Price b y) (pz : Price c z)
      {L : K} (hL : Price 0 L) :
    Price (a+b+c - 100*p) (F L x y z)
  arc {x y z : K → Rad} {L : K → K} {p : ℝ}
      (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
      (hz : ∀ t ∈ delta, Band p (z t))
      (hL : Arc L) (ax : Arc x) (ay : Arc y) (az : Arc z) :
    Arc (fun t => F (L t) (x t) (y t) (z t))
  lifts {X R : Type} [Reps X R] {s : Set X} {x y z : X → Rad} {L : X → K} {p : ℝ}
      (hx : ∀ t ∈ s, Band p (x t)) (hy : ∀ t ∈ s, Band p (y t))
      (hz : ∀ t ∈ s, Band p (z t))
      (hL : LiftsOn L s) (ax : LiftPacket x s) (ay : LiftPacket y s) (az : LiftPacket z s) :
    LiftPacket (fun t => F (L t) (x t) (y t) (z t)) s
  rflip {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) :
    F L (rflip x) (rflip y) (rflip z) = rflip (F L x y z)
  rspin {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) (r : KS3) :
    F L (rspin r x) (rspin r y) (rspin r z) = rspin r (F L x y z)
  rshift {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) (t : K) :
    F L (rshift t x) (rshift t y) (rshift t z) = rshift t (F L x y z)
  rlor {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) {m : CMat 2} (hm : m.det.abs = 1) :
    F L (rlor m x) (rlor m y) (rlor m z) = rlor m (F L x y z)
  rchirp {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) (t : K) (b : Fin 3 → K) :
    F L (rchirp t b x) (rchirp t b y) (rchirp t b z) = rchirp t b (F L x y z)
  rdil {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (L : K) {a : K} (ha : 0 < a) :
    F L (rdil a x) (rdil a y) (rdil a z) =
      (a^2)⁻¹ • rdil a (F (L-K.log a) x y z)

class AFTheory : Prop where
  /-- Regularity needed for manipulating the smooth-cut form of the kernel.
  Liftability of the integrand in θ, including at zero where the subtraction
  vanishes to second order. -/
  lifts_mixFM_integrand [Zoom] {X R : Type} [Reps X R] {s : Set X} {a : X → Twin}
      {p : ℝ} (ha : ∀ r ∈ s, Band p (a r)) (h : LiftPacket a s) :
      LiftsOn (fun u : X × K × Duo =>
        (mixCut u.2.1 / K.sin u.2.1) • (mixAvg (a u.1) u.2.1 u.2.2 - a u.1 u.2.2))
        {u | u.1 ∈ s ∧ u.2.1 ∈ Set.uIcc 0 K.pi}

  band_mixFM [Zoom] {a : Twin} {p : ℝ} (hp : 0 ≤ p) (ha : Band p a) :
    Band p (mixFM a)
  mixAvg_reflect [Zoom] {a : Twin} (ha : SoftZ a) (he : twinHelic a) (θ : K) :
    mixAvg a (K.pi - θ) = mixAvg (twSwap a) θ
  mixFM_eq [Zoom] {a : Twin} (ha : SoftZ a) (he : twinHelic a) (hs : twSwap a = a) :
    mixFM a = mixFP a
  lifts_afWeight [Zoom] :
    Lifts (Function.uncurry afWeight)

  kip2_contract [Zoom] {a : Twin} {w z : Rad}
      (ha : Lifts a) (hw : SoftZ w) (hz : SoftZ z) :
    kip2 w (contract a z) = kip2 (pair w z) a

  /- Symmetries of matrix elements -/

  afO_swap [Zoom] {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    afO L x y w z = afO L y x z w
  afO_conj [Zoom] {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    conj (afO L x y w z) = afO L w z x y
  kip2_af_swap [Zoom] {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    kip2 w (af L x y z) = kip2 z (af L x y w)
  kip2_af_conj [Zoom] {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    conj (kip2 w (af L x y z)) = kip2 x (af L w z y)

  /- Relation to the ordered kernel -/

  af_eq_order [Zoom] {x y : Rad} (hx : ess x) (hy : ess y) (L : K) (z : Rad) :
    af L x y z = (2 : KC)⁻¹ • (afOrder L x y z + afOrder L y x z)

  /- Dependence on L -/

  af_affine [Zoom] (x y z : Rad) (L : K) :
    af L x y z = af 0 x y z + L • (af 1 x y z - af 0 x y z)

  af_addL_even [Zoom] {x y z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (ex : rflip x = x) (ey : rflip y = y) (ez : rflip z = z)
      (L L' : K) :
    af (L+L') x y z =
      af L x y z + (L'/2) • (kip2 z (mADens 1 y) • mADens 1 x + kip2 z (mADens 1 x) • mADens 1 y)

  af_laws [Zoom] : AFLaws af
  afOrder_laws [Zoom] : AFLaws afOrder

export AFTheory (lifts_mixFM_integrand band_mixFM mixAvg_reflect mixFM_eq lifts_afWeight
  kip2_contract afO_swap afO_conj kip2_af_swap kip2_af_conj af_eq_order af_affine
  af_addL_even af_laws afOrder_laws)

variable [Zoom]

theorem AFLaws.ess {F : K → Rad → Rad → Rad → Rad} (h : AFLaws F)
    {x y z : Rad} (hx : RadNice x) (hy : RadNice y) (hz : SoftZ z) (L : K) :
    ess (F L x y z) := by
  refine ⟨?_, h.helic hx.ess hy.ess _ _⟩
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hy⟩ := hy
  obtain ⟨c, hz⟩ := hz
  let p := max (max a b) (max c 0)
  have hc : c ≤ p := le_max_of_le_right (le_max_left ..)
  exact (h.band (le_max_of_le_right (le_max_right ..))
    (hx.mono (le_max_of_le_left (le_max_left ..)))
    (hy.mono (le_max_of_le_left (le_max_right ..)))
    (hz.mono hc hc) L).softZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
