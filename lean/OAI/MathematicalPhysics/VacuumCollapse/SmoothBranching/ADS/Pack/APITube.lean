module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.RadiationBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITubeDefs

/-!
# Packet tubes in radiation coordinates

Exact correspondence between polar, radiation and amplitude variables for
tubes. Stability under changes of row and under motions (at the same
bandwidth, given parameter conditions). Liftability and holomorphy for
families. See ADS qpackwall. Collected as `TubeTheory`.

Finite motions:
- `rshift`, `rspin`, `rdil`, `rflip`. We also include their properties on
  general packets.

For infinitesimal generators and angular moments, see also `MomentTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section

variable [Zoom]

/-- Change only the longitude origin in the row parameters. -/
def RayRow.reframe (s : RayRow) (θ : K) : RayRow :=
  { s with
    r := s.r * KS3.az θ
    F := fun φ => s.F (φ + θ)
    G := fun φ => s.G (φ + θ) }

/--
The laws of tube packets on a fixed row with fixed bandwidth.

* Correspondence between amplitude, polar film and radiation film.
* Closedness.
* Stability under motions.
* Sharp bandwidth of amplitudes.
* Amplitude estimates.
-/
structure TubeRules (p : ℝ) (s : RayRow) : Prop where
  polar_tube {x : Rad} (hx : Tube p s x) :
    PolarTube p s (polar s.r x)
  unpolar_polar {x : Rad} (hx : Tube p s x) :
    unpolar s.r (polar s.r x) = x
  unpolar_tube {g : Film} (hg : PolarTube p s g) :
    Tube p s (unpolar s.r g)
  polar_unpolar {g : Film} (hg : PolarTube p s g) :
    polar s.r (unpolar s.r g) = g

  radiation_tube {x : Rad} (hx : Tube p s x) :
    ScreenTube p s (radiation s.r x)
  unradiation_radiation {x : Rad} (hx : Tube p s x) :
    unradiation s.r (radiation s.r x) = x
  unradiation_tube {g : Film} (hg : ScreenTube p s g) :
    Tube p s (unradiation s.r g)
  radiation_unradiation {g : Film} (hg : ScreenTube p s g) :
    radiation s.r (unradiation s.r g) = g

  closed : ClosedPack (Tube p s)
  rflip_tube {x : Rad} (hx : Tube p s x) :
    Tube p s (rflip x)
  rshift_tube {x : Rad} (hx : Tube p s x) (t : K) :
    Tube p (s.shift t) (rshift t x)
  rspin_tube {x : Rad} (hx : Tube p s x) (r : KS3) :
    Tube p (s.rotate r) (rspin r x)
  rdil_tube {x : Rad} (hx : Tube p s x) {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    Tube p (s.dilate a) (rdil a x)

  rad {x : Rad} (hx : Tube p s x) :
    RadBand p x
  hol_polar {g : Film} (hg : PolarTube p s g) :
    ∀ z, Hol g (disc (2*p) z)
  hol_screen {g : Film} (hg : ScreenTube p s g) :
    ∀ z, Hol g (disc (2*p) z)

  price_radiation {x : Rad} (hx : Tube p s x) {a : ℝ} (px : Price a x) :
    Price (a-10*p) (radiation s.r x)
  price_unradiation {g : Film} (hg : ScreenTube p s g) {a : ℝ} (pg : Price a g) :
    Price (a-10*p) (unradiation s.r g)

  /--
  At each point in the support one can specify a nearby point on
  the central family of rays, whose momentum gives a working local
  carrier. Indeed at longitude φ the carrier in polar variables is
  `τ E + G(φ) φ'`. We freeze its phase gradient at the central
  spinor. Here if F has price `-2*b`, we work locally with spinor
  increments of price `p-b`.
  -/
  local_momentum {b : ℝ} (hf : ExactPrice (-2*b) (s.F 0))
      {x : Rad} (hx : Tube p s x) {y : Sp} (hy : x y ≠ 0) :
    ∃ φ ψ : K,
      let v := fun a => KSpin.phase ψ (spin s.r (lonSp a 0))
      let r := K.sqrt (s.F φ)
      let z := (2*r) • v φ
      let ζ := (s.τ/2) • z + (s.G φ / s.F φ * r) • v (φ + K.pi)
      Price (b-p) (y-z) ∧
        ∀ y', Price (p-b) (y'-y) →
          Hol (fun w => KC.phase (-(ζ ⬝ᵥ w)) • x w) (disc (p-b) y')

  /-- Stability under momentum-coordinate Laplacian. -/
  lap {x : Rad} (hx : Tube p s x) :
    Tube p s (fun z => ∑ i : Fin 4, difZ (fun w =>
      difZ x w (Pi.single i 1)) z (Pi.single i 1))
  inv_energy {x : Rad} (hx : Tube p s x) :
    Tube p s (fun z => (erg z)⁻¹ • x z)

/--
Motions: preserve smoothness, helicity, norm.
-/
structure MotionLaws (f : Rad → Rad) : Prop where
  soft {x : Rad} : SoftZ x → SoftZ (f x)
  helic {x : Rad} : helic x → helic (f x)
  kip {x y : Rad} : SoftZ x → SoftZ y → kip2 (f x) (f y) = kip2 x y

/--
Also preserve bandwidth and amplitude.
-/
structure TightMotion (f : Rad → Rad) : Prop extends MotionLaws f where
  band {x : Rad} {p : ℝ} : 0 ≤ p → Band p x → Band p (f x)
  rad {x : Rad} {p : ℝ} : 0 ≤ p → RadBand p x → RadBand p (f x)
  price {x : Rad} {a : ℝ} : Price a x → Price a (f x)

end

class TubeTheory : Prop where
  tubeRules [Zoom] {p : ℝ} {s : RayRow} (h : RowGood p s) :
    TubeRules p s

  /- Row changes -/

  tube_eq_of_near [Zoom] {p : ℝ} {s s' : RayRow}
      (h : RowGood p s) (h' : RowGood p s') (hn : RowNear p s s') :
    Tube p s = Tube p s'

  tube_reframe [Zoom] {p : ℝ} {s : RayRow} (h : RowGood p s) (θ : K) :
    Tube p (s.reframe θ) = Tube p s

  closed_blendTube [Zoom] {p : ℝ} {s s' : RayRow} (h : RowPair p s s') :
    ClosedPack (BlendTube p s s')

  kip2_zero_of_nofreq [Zoom] {p : ℝ} {s s' : RayRow}
      (h : RowGood p s) (h' : RowGood p s') (hf : s.r = s'.r)
      (hF : ∀ φ, ¬ Price (-p) (s.F φ - s'.F φ))
      {x y : Rad} (hx : Tube p s x) (hy : Tube p s' y) :
    kip2 x y = 0
  kip2_zero_of_rowPair [Zoom] {p : ℝ} {s s' : RayRow} (h : RowPair p s s') (hne : s ≠ s')
      {x y : Rad} (hx : Tube p s x) (hy : Tube p s' y) :
    kip2 x y = 0

  /- Unitarity -/

  filmIP_polar [Zoom] (r : KS3) {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    filmIP (polar r x) (polar r y) = kip2 x y
  filmIP_radiation [Zoom] (r : KS3) {x y : Rad} (hx : RadNice x) (hy : RadNice y) :
    filmIP (radiation r x) (radiation r y) = kip2 x y

  /- Motion laws -/

  rflip_laws [Zoom] : TightMotion rflip
  rspin_laws [Zoom] (r : KS3) : TightMotion (rspin r)
  rshift_laws [Zoom] (t : K) : MotionLaws (rshift t)
  rdil_laws [Zoom] {a : K} (ha : 0 < a) : MotionLaws (rdil a)
  tight_rshift [Zoom] {t : K} (ht : Price 0 t) : TightMotion (rshift t)
  tight_rdil [Zoom] {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) : TightMotion (rdil a)

  rspin_one [Zoom] (x : Rad) : rspin 1 x = x
  rspin_mul [Zoom] (r b : KS3) (x : Rad) :
    rspin (r * b) x = rspin r (rspin b x)
  rflip_rspin [Zoom] (r : KS3) (x : Rad) :
    rflip (rspin r x) = rspin r (rflip x)
  rflip_rshift [Zoom] (t : K) (x : Rad) :
    rflip (rshift t x) = rshift t (rflip x)
  rflip_rdil [Zoom] (a : K) (x : Rad) :
    rflip (rdil a x) = rdil a (rflip x)
  rspin_rshift [Zoom] (r : KS3) (t : K) (x : Rad) :
    rspin r (rshift t x) = rshift t (rspin r x)
  rspin_rdil [Zoom] (r : KS3) (a : K) (x : Rad) :
    rspin r (rdil a x) = rdil a (rspin r x)

  price_sub_rspin [Zoom] {p a b : ℝ} {x : Rad} (hx : Band p x) (px : Price a x)
      {r r' : KS3} (pr : Price b (r.1 - r'.1)) :
    Price (a+b-2*p) (rspin r x - rspin r' x)

  radiation_rflip [Zoom] (r : KS3) {x : Rad} (hx : helic x)
      (t φ z : K) (j : Fin 2) :
    radiation r (rflip x) (t,φ,z) j =
      radiation r x (t,φ + K.pi,-z) j.rev
  radiation_rshift [Zoom] (r : KS3) (x : Rad)
      (t₀ t φ z : K) :
    radiation r (rshift t₀ x) (t,φ,z) =
      radiation r x (t-t₀,φ,z)
  radiation_rspin [Zoom] (r b : KS3) (x : Rad) :
    radiation r (rspin b x) = radiation (b⁻¹ * r) x
  radiation_az [Zoom] (r : KS3) (x : Rad) (θ t φ z : K) :
    radiation (r * KS3.az θ) x (t,φ,z) =
      radiation r x (t,φ+θ,z)
  radiation_rdil [Zoom] (r : KS3) {x : Rad} (hx : RadNice x)
      {a : K} (ha : 0 < a) (t φ z : K) :
    radiation r (rdil a x) (t,φ,z) =
      (K.sqrt a)⁻¹ • radiation r x (t/a,φ,z)

  /- Liftability and holomorphy -/

  lifts_radiation_iff [Zoom] {A R : Type} [Reps A R] {B : Set A} {p : A → ℝ}
      {s : A → RayRow}
      (hs : ∀ a ∈ B, RowGood (p a) (s a))
      (hp : ∃ b, ∀ a ∈ B, p a ≤ b)
      (lr : LiftsOn (fun a => (s a).r) B)
      {x : A → Rad} (hx : ∀ a ∈ B, Tube (p a) (s a) (x a)) :
    LiftPacket (fun a => radiation (s a).r (x a)) B ↔ LiftPacket x B

  arc_radiation_iff [Zoom] {p : ℝ} {s : K → RayRow}
      (hs : ∀ t ∈ delta, RowGood p (s t))
      (hr : Arc (fun t => (s t).r))
      (dr : ∀ t ∈ delta, High (2*p) ((s t).r.1 - (s 0).r.1))
      {x : K → Rad} (hx : ∀ t ∈ delta, Tube p (s t) (x t)) :
    Arc (fun t => radiation (s t).r (x t)) ↔ Arc x

  arc_rspin [Zoom] {p : ℝ} {r : K → KS3} {x : K → Rad}
      (hx : ∀ t ∈ delta, Band p (x t))
      (dr : ∀ t ∈ delta, High (2*p) ((r t).1 - (r 0).1))
      (ar : Arc r) (ax : Arc x) :
    Arc (fun t => rspin (r t) (x t))
  arc_rshift [Zoom] {p : ℝ} {q : K → K} {x : K → Rad}
      (hx : ∀ t ∈ delta, Band p (x t))
      (dq : ∀ t ∈ delta, High (2*p) (q t - q 0))
      (aq : Arc q) (ax : Arc x) :
    Arc (fun t => rshift (q t) (x t))
  arc_rdil [Zoom] {p : ℝ} (hp : 0 ≤ p) {a : K → K} {x : K → Rad}
      (hx : ∀ t ∈ delta, Band p (x t)) (ha : 0 < a 0)
      (da : ∀ t ∈ delta, High (2*p) (a t / a 0 - 1))
      (aa : Arc a) (ax : Arc x) :
    Arc (fun t => rdil (a t) (x t))

namespace RowGood
export TubeTheory (tubeRules)
end RowGood
export TubeTheory (tube_eq_of_near tube_reframe closed_blendTube kip2_zero_of_nofreq
  kip2_zero_of_rowPair filmIP_polar filmIP_radiation rflip_laws rspin_laws rshift_laws
  rspin_one rspin_mul rflip_rspin rflip_rshift rflip_rdil rspin_rshift rspin_rdil
  rdil_laws tight_rshift tight_rdil radiation_rflip radiation_rshift radiation_rspin
  radiation_az radiation_rdil lifts_radiation_iff arc_radiation_iff arc_rspin arc_rshift
  arc_rdil price_sub_rspin)

/-! ## Convenience lemmas -/

variable [Zoom]

theorem MotionLaws.ess {f : Rad → Rad} (h : MotionLaws f) {x : Rad}
    (hx : ess x) : ess (f x) :=
  ⟨h.soft hx.1, h.helic hx.2⟩

variable [TubeTheory] {p : ℝ} {s : RayRow} {x : Rad} {g : Film}

theorem Tube.rad (hx : Tube p s x) (hs : RowGood p s) :
    RadBand p x :=
  hs.tubeRules.rad hx

theorem Tube.polar (hx : Tube p s x) (hs : RowGood p s) :
    PolarTube p s (polar s.r x) :=
  hs.tubeRules.polar_tube hx

theorem PolarTube.unpolar (hg : PolarTube p s g) (hs : RowGood p s) :
    Tube p s (unpolar s.r g) :=
  hs.tubeRules.unpolar_tube hg

theorem Tube.radiation (hx : Tube p s x) (hs : RowGood p s) :
    ScreenTube p s (radiation s.r x) :=
  hs.tubeRules.radiation_tube hx

theorem ScreenTube.unradiation (hg : ScreenTube p s g) (hs : RowGood p s) :
    Tube p s (unradiation s.r g) :=
  hs.tubeRules.unradiation_tube hg

theorem Tube.rflip (hx : Tube p s x) (hs : RowGood p s) :
    Tube p s (rflip x) :=
  hs.tubeRules.rflip_tube hx

theorem Tube.rspin (hx : Tube p s x) (hs : RowGood p s) (r : KS3) :
    Tube p (s.rotate r) (rspin r x) :=
  hs.tubeRules.rspin_tube hx r

theorem Tube.rshift (hx : Tube p s x) (hs : RowGood p s) (t : K) :
    Tube p (s.shift t) (rshift t x) :=
  hs.tubeRules.rshift_tube hx t

theorem Tube.rdil (hx : Tube p s x) (hs : RowGood p s) {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    Tube p (s.dilate a) (rdil a x) :=
  hs.tubeRules.rdil_tube hx ha pa

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
